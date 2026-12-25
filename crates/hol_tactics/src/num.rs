//! Arithmetic on numerals, proved.
//!
//! Every function returns a kernel theorem `|- a op b = c` whose numerals
//! are in binary (see [`hol_elab::num`]). The answer is computed first and
//! then justified by the prelude's `Nat.num_` lemmas, one or two per
//! binary digit, so `26 ^ 5` costs a few hundred kernel steps rather than
//! twelve million.

use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

use hol_elab::num::{is_digit, numeral_value, Digits, MAX_TOWER};
use hol_elab::Env;
use hol_kernel::{
    eq_mp, forall_elim, iff_left, imp_elim, inst, mk_comb, refl, sym, trans, KernelError, Name,
    Result, Term, TermView, Thm,
};
use num_bigint::BigUint;

use crate::conv::rhs;

fn stuck(what: &str) -> KernelError {
    KernelError::new("numeral", what.to_string())
}

/// `|- f a = f b` from `|- a = b`.
pub fn under(f: &Term, thm: &Thm) -> Result<Thm> {
    mk_comb(&refl(f)?, thm)
}

/// The function part `op a` of `op a b`, twice over: from `|- a = a'` and
/// `|- b = b'`, `|- op a b = op a' b'`.
pub fn both(op: &Term, a: &Thm, b: &Thm) -> Result<Thm> {
    mk_comb(&under(op, a)?, b)
}

/// The theorems of one family, `Nat.num_` for instance, instantiated by
/// position.
pub struct Lemmas {
    table: HashMap<String, (Thm, Vec<Term>)>,
}

impl Lemmas {
    /// Every theorem of `env` whose name starts with `prefix`, under the
    /// rest of its name.
    pub fn collect(env: &Env, prefix: &str) -> Lemmas {
        let table = env
            .theorems()
            .filter_map(|info| {
                let short = info.name.as_str().strip_prefix(prefix)?;
                let params = info
                    .term_params()
                    .into_iter()
                    .map(|(name, ty)| Term::free(name, ty))
                    .collect();
                Some((short.to_string(), (info.thm.clone(), params)))
            })
            .collect();
        Lemmas { table }
    }

    pub fn has(&self, name: &str) -> bool {
        self.table.contains_key(name)
    }

    /// The theorem `name` with its parameters replaced by `args`, in the
    /// order they were declared. Arguments beyond the parameters go to
    /// the quantifiers the conclusion starts with.
    pub fn get(&self, name: &str, args: &[&Term]) -> Result<Thm> {
        let (thm, params) = self
            .table
            .get(name)
            .ok_or_else(|| stuck(&format!("`{name}` is missing from the library")))?;
        let map: Vec<(Term, Term)> = params
            .iter()
            .cloned()
            .zip(args.iter().map(|a| (*a).clone()))
            .collect();
        args.iter()
            .skip(params.len())
            .try_fold(inst(thm, &map)?, |thm, arg| forall_elim(&thm, arg))
    }

    /// `get`, then modus ponens with each of `premises`.
    pub fn apply(&self, name: &str, args: &[&Term], premises: &[&Thm]) -> Result<Thm> {
        let mut thm = self.get(name, args)?;
        for premise in premises {
            thm = imp_elim(&thm, premise)?;
        }
        Ok(thm)
    }
}

pub struct Num {
    lemmas: Lemmas,
    pub digits: Digits,
    pub add: Term,
    pub mul: Term,
    pub le: Term,
    /// `|- a < b <-> a + 1 <= b`.
    lt_iff_le: (Thm, Vec<Term>),
    /// `towers[n]` is `|- (n as a tower) = (n in binary)`.
    towers: RefCell<Vec<Thm>>,
}

impl std::fmt::Debug for Num {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Num")
    }
}

thread_local! {
    static SHARED: RefCell<Option<Rc<Num>>> = const { RefCell::new(None) };
}

impl Num {
    /// The numeral calculator. The Nat prelude is the same in every
    /// environment, so one per thread serves them all. `None` while that
    /// prelude is itself being checked.
    pub fn shared(env: &Env) -> Option<Rc<Num>> {
        let last = env.theorem_exact(&Name::new("Nat.arith_lt_iff_le"))?;
        SHARED.with(|cell| {
            if let Some(num) = cell.borrow().as_ref() {
                return Some(num.clone());
            }
            let theory = env.theory();
            let num = Rc::new(Num {
                lemmas: Lemmas::collect(env, "Nat.num_"),
                digits: Digits::new(theory).ok()?,
                add: theory.generic_constant("add").ok()?,
                mul: theory.generic_constant("mul").ok()?,
                le: theory.generic_constant("le").ok()?,
                lt_iff_le: (
                    last.thm.clone(),
                    last.term_params()
                        .into_iter()
                        .map(|(name, ty)| Term::free(name, ty))
                        .collect(),
                ),
                towers: RefCell::default(),
            });
            *cell.borrow_mut() = Some(num.clone());
            Some(num)
        })
    }

    /// `n` in binary.
    pub fn lit(&self, n: &BigUint) -> Result<Term> {
        self.digits.binary(n)
    }

    pub fn small(&self, n: u32) -> Result<Term> {
        self.lit(&BigUint::from(n))
    }

    fn get(&self, name: &str, args: &[&Term]) -> Result<Thm> {
        self.lemmas.get(name, args)
    }

    /// `|- t = n` with `n` in binary, for any numeral `t`.
    pub fn to_binary(&self, t: &Term) -> Result<Thm> {
        let value = numeral_value(t).ok_or_else(|| stuck("not a numeral"))?;
        if *t == self.lit(&value)? {
            return refl(t);
        }
        // A whole tower: use the table.
        let mut layers = 0usize;
        let mut core = t;
        while let Some((f, x)) = core.as_app().filter(|(f, _)| f.is_const_named("succ")) {
            let _ = f;
            layers += 1;
            core = x;
        }
        if core.as_app().is_none() && layers <= MAX_TOWER as usize {
            return self.tower_to_binary(layers);
        }
        // Digits over something, or successors over digits.
        let (f, x) = t.as_app().ok_or_else(|| stuck("not a numeral"))?;
        let inner = self.to_binary(x)?;
        let step = under(f, &inner)?;
        if f.is_const_named("succ") {
            return trans(&step, &self.succ(&rhs(&inner))?);
        }
        if rhs(&step) == self.lit(&value)? {
            return Ok(step);
        }
        Err(stuck("a binary numeral with a leading zero"))
    }

    fn tower_to_binary(&self, n: usize) -> Result<Thm> {
        let mut towers = self.towers.borrow_mut();
        if towers.is_empty() {
            towers.push(refl(&self.digits.zero)?);
        }
        let succ = &self.digits.succ;
        while towers.len() <= n {
            let last = towers.last().expect("not empty");
            let step = under(succ, last)?;
            let next = trans(&step, &self.succ(&rhs(last))?)?;
            towers.push(next);
        }
        Ok(towers[n].clone())
    }

    /// `|- n = n'` from binary to the form numbers are shown in.
    pub fn to_shown(&self, n: &Term) -> Result<Thm> {
        let value = numeral_value(n).ok_or_else(|| stuck("not a numeral"))?;
        match usize::try_from(&value) {
            Ok(small) if small <= MAX_TOWER as usize => sym(&self.tower_to_binary(small)?),
            _ => refl(n),
        }
    }

    /// `|- succ(a) = a + 1`.
    pub fn succ(&self, a: &Term) -> Result<Thm> {
        match a.view() {
            TermView::Const(..) => refl(&Term::app(&self.digits.succ, a)?),
            TermView::App(f, x) if f.is_const_named("succ") => {
                debug_assert!(x.as_app().is_none());
                self.get("succ_one", &[])
            }
            TermView::App(f, x) if f.is_const_named(hol_elab::num::BIT0) => {
                self.get("succ_bit0", &[x])
            }
            TermView::App(f, x) if f.is_const_named(hol_elab::num::BIT1) => {
                let step = self.get("succ_bit1", &[x])?;
                trans(&step, &under(self.digits.bit(false)?, &self.succ(x)?)?)
            }
            _ => Err(stuck("not a binary numeral")),
        }
    }

    pub fn add(&self, a: &Term, b: &Term) -> Result<Thm> {
        let (sa, sb) = (Shape::of(a)?, Shape::of(b)?);
        match (sa, sb) {
            (Shape::Zero, _) => self.get("zero_add", &[b]),
            (_, Shape::Zero) => self.get("add_zero", &[a]),
            (Shape::One, _) => trans(&self.get("one_add", &[b])?, &self.succ(b)?),
            (_, Shape::One) => trans(&self.get("add_one", &[a])?, &self.succ(a)?),
            (Shape::Digit(da, x), Shape::Digit(db, y)) => {
                let (name, digit) = match (da, db) {
                    (false, false) => ("add_00", false),
                    (false, true) => ("add_01", true),
                    (true, false) => ("add_10", true),
                    (true, true) => ("add_11", false),
                };
                let mut rest = self.add(x, y)?;
                if da && db {
                    let carried = under(&self.digits.succ, &rest)?;
                    rest = trans(&carried, &self.succ(&rhs(&rest))?)?;
                }
                let digit = self.digits.bit(digit)?;
                trans(&self.get(name, &[x, y])?, &under(digit, &rest)?)
            }
        }
    }

    pub fn mul(&self, a: &Term, b: &Term) -> Result<Thm> {
        match (Shape::of(a)?, Shape::of(b)?) {
            (Shape::Zero, _) => self.get("zero_mul", &[b]),
            (_, Shape::Zero) => self.get("mul_zero", &[a]),
            (Shape::One, _) => self.get("one_mul", &[b]),
            (_, Shape::One) => self.get("mul_one", &[a]),
            (Shape::Digit(odd, x), _) => {
                let inner = self.mul(x, b)?;
                let doubled = under(self.digits.bit(false)?, &inner)?;
                if !odd {
                    return trans(&self.get("mul_bit0", &[x, b])?, &doubled);
                }
                let step = trans(
                    &self.get("mul_bit1", &[x, b])?,
                    &both(&self.add, &doubled, &refl(b)?)?,
                )?;
                trans(&step, &self.add(&rhs(&doubled), b)?)
            }
        }
    }

    /// `|- low + succ(c) = high`, where `high > low`.
    fn gap_above(&self, low: &Term, high: &Term, gap: &BigUint) -> Result<(Thm, Term)> {
        let c = self.lit(&(gap - 1u32))?;
        let succ = self.succ(&c)?;
        let whole = both(&self.add, &refl(low)?, &succ)?;
        let thm = trans(&whole, &self.add(low, &rhs(&succ))?)?;
        if rhs(&thm) != *high {
            return Err(stuck("the difference is wrong"));
        }
        Ok((thm, c))
    }

    /// `|- (a <= b) = True` or `|- (a <= b) = False`.
    pub fn le(&self, a: &Term, b: &Term) -> Result<Thm> {
        let (va, vb) = (value(a)?, value(b)?);
        if va <= vb {
            let c = self.lit(&(vb - va))?;
            return self
                .lemmas
                .apply("le_true", &[a, b, &c], &[&self.add(a, &c)?]);
        }
        let (gap, c) = self.gap_above(b, a, &(va - vb))?;
        self.lemmas.apply("le_false", &[a, b, &c], &[&gap])
    }

    /// `|- (a = b) = False`, for different numerals.
    pub fn ne(&self, a: &Term, b: &Term) -> Result<Thm> {
        let (va, vb) = (value(a)?, value(b)?);
        if va < vb {
            let (gap, c) = self.gap_above(a, b, &(vb - va))?;
            return self.lemmas.apply("eq_false_below", &[a, b, &c], &[&gap]);
        }
        if va == vb {
            return Err(stuck("the numerals are equal"));
        }
        let (gap, c) = self.gap_above(b, a, &(va - vb))?;
        self.lemmas.apply("eq_false_above", &[a, b, &c], &[&gap])
    }

    pub fn sub(&self, a: &Term, b: &Term) -> Result<Thm> {
        let (va, vb) = (value(a)?, value(b)?);
        if va >= vb {
            let c = self.lit(&(va - vb))?;
            return self
                .lemmas
                .apply("sub_of", &[a, b, &c], &[&self.add(b, &c)?]);
        }
        let c = self.lit(&(vb - va))?;
        self.lemmas
            .apply("sub_zero_of", &[a, b, &c], &[&self.add(a, &c)?])
    }

    pub fn pred(&self, a: &Term) -> Result<Thm> {
        let v = value(a)?;
        if v == BigUint::from(0u32) {
            return self.lemmas.get("pred_zero", &[]);
        }
        let c = self.lit(&(v - 1u32))?;
        self.lemmas.apply("pred_of", &[a, &c], &[&self.succ(&c)?])
    }

    /// `|- n = succ(n - 1)` for a binary `n > 0`.
    pub fn as_succ(&self, n: &Term) -> Result<Thm> {
        let v = value(n)?;
        if v == BigUint::from(0u32) {
            return Err(stuck("zero has no predecessor"));
        }
        sym(&self.succ(&self.lit(&(v - 1u32))?)?)
    }

    /// Computes a built-in operation applied to numerals written in any
    /// form, giving `|- t = value` with the value as it is shown. `None`
    /// when `t` is something else.
    pub fn compute(&self, t: &Term) -> Option<Thm> {
        let (head, args) = t.strip_app();
        let (name, _) = head.as_const()?;
        let name = name.as_str();
        match (name, args.as_slice()) {
            ("succ", [a]) if is_digit(a) => {
                let whole = self.to_binary(t).ok()?;
                trans(&whole, &self.to_shown(&rhs(&whole)).ok()?).ok()
            }
            ("pred", [a]) if is_digit(a) => {
                let step = self.pred(a).ok()?;
                trans(&step, &self.to_shown(&rhs(&step)).ok()?).ok()
            }
            ("add" | "mul" | "sub" | "le" | "lt" | "eq", [a, b]) => {
                let (va, vb) = (numeral_value(a)?, numeral_value(b)?);
                let (ta, tb) = (self.to_binary(a).ok()?, self.to_binary(b).ok()?);
                let inputs = both(head, &ta, &tb).ok()?;
                let (a, b) = (rhs(&ta), rhs(&tb));
                let result = match name {
                    "add" => self.add(&a, &b),
                    "mul" => self.mul(&a, &b),
                    "sub" => self.sub(&a, &b),
                    "le" => self.le(&a, &b),
                    "lt" => self.lt(&a, &b),
                    _ if va == vb => return None,
                    _ => self.ne(&a, &b),
                }
                .ok()?;
                let whole = trans(&inputs, &result).ok()?;
                if matches!(name, "add" | "mul" | "sub") {
                    return trans(&whole, &self.to_shown(&rhs(&whole)).ok()?).ok();
                }
                Some(whole)
            }
            _ => None,
        }
    }

    /// Whether `t` is an operation the successor equations cannot carry
    /// out, because a number in it or its value is past the towers.
    pub fn needs_binary(t: &Term) -> bool {
        let (head, args) = t.strip_app();
        let Some((name, _)) = head.as_const() else {
            return false;
        };
        match (name.as_str(), args.as_slice()) {
            ("succ" | "pred", [a]) => is_digit(a),
            ("add" | "mul" | "sub" | "le" | "lt" | "eq", [a, b]) => {
                // Cheap test first: most terms are not about numerals.
                let starts = |t: &Term| match t.view() {
                    TermView::Const(n, _) => n.as_str() == "zero",
                    TermView::App(f, _) => f.is_const_named("succ") || is_digit(t),
                    _ => false,
                };
                if !starts(a) || !starts(b) {
                    return false;
                }
                let (Some(va), Some(vb)) = (numeral_value(a), numeral_value(b)) else {
                    return false;
                };
                let limit = BigUint::from(MAX_TOWER);
                va > limit
                    || vb > limit
                    || match name.as_str() {
                        "add" => va + vb > limit,
                        "mul" => va * vb > limit,
                        _ => false,
                    }
            }
            _ => false,
        }
    }

    /// `|- (a < b) = True` or `False`.
    pub fn lt(&self, a: &Term, b: &Term) -> Result<Thm> {
        let (thm, params) = &self.lt_iff_le;
        let map: Vec<(Term, Term)> = params.iter().cloned().zip([a.clone(), b.clone()]).collect();
        let step = inst(thm, &map)?;
        let next = self.add(a, &self.small(1)?)?;
        let le = both(&self.le, &next, &refl(b)?)?;
        trans(&trans(&step, &le)?, &self.le(&rhs(&next), b)?)
    }

    /// From `|- p = True`, `|- p`.
    pub fn is_true(thm: &Thm) -> Result<Thm> {
        eq_mp(&sym(thm)?, &hol_kernel::true_intro())
    }

    /// From `|- p = False` and `|- p`, `|- False`.
    pub fn refute(thm: &Thm, p: &Thm) -> Result<Thm> {
        imp_elim(&iff_left(thm)?, p)
    }
}

pub fn value(t: &Term) -> Result<BigUint> {
    numeral_value(t).ok_or_else(|| stuck("not a numeral"))
}

/// The outer layer of a binary numeral.
enum Shape<'t> {
    Zero,
    One,
    Digit(bool, &'t Term),
}

impl Shape<'_> {
    fn of(t: &Term) -> Result<Shape<'_>> {
        match t.view() {
            TermView::Const(n, _) if n.as_str() == "zero" => Ok(Shape::Zero),
            TermView::App(f, x) => {
                if f.is_const_named("succ") && x.is_const_named("zero") {
                    Ok(Shape::One)
                } else if f.is_const_named(hol_elab::num::BIT0) {
                    Ok(Shape::Digit(false, x))
                } else if f.is_const_named(hol_elab::num::BIT1) {
                    Ok(Shape::Digit(true, x))
                } else {
                    Err(stuck("not a binary numeral"))
                }
            }
            _ => Err(stuck("not a binary numeral")),
        }
    }
}
