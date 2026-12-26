//! Statements about numbers, computed directly.
//!
//! A formula over `Nat`, `Int` and `Real` is compiled once and then
//! evaluated at many small values. Integers are computed exactly and real
//! numbers are tried at rational values. The answer to a formula is `true`,
//! `false` or unknown, and only `false` is ever reported, so anything that
//! is not understood (a function variable, a set, a quantifier that cannot
//! be settled) makes the search quieter rather than wrong.

use std::cell::Cell;
use std::collections::BTreeSet;

use hol_elab::num::numeral_value;
use hol_elab::Env;
use hol_kernel::{Name, Term, Type, TypeSubst};

/// Evaluated nodes per search, and the points tried.
const MAX_STEPS: usize = 2_000_000;
const MAX_POINTS: usize = 20_000;
/// More variables than this and too few values of each could be tried.
const MAX_VARS: usize = 8;
const MAX_DEPTH: usize = 200;
/// Values of a quantified variable that are tried when no equation
/// says what it has to be.
const QUANTIFIER_VALUES: usize = 13;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Nat,
    Int,
    Real,
}

fn kind(ty: &Type) -> Option<Kind> {
    [("Nat", Kind::Nat), ("Int", Kind::Int), ("Real", Kind::Real)]
        .into_iter()
        .find(|(name, _)| ty == &Type::con(*name, vec![]))
        .map(|(_, kind)| kind)
}

impl Kind {
    /// The values to try, in the order they are tried.
    fn value(self, index: usize) -> Ratio {
        let i = index as i128;
        // 0, 1, -1, 2, -2, ...
        let signed = |i: i128| if i % 2 == 1 { i / 2 + 1 } else { -(i / 2) };
        match self {
            Kind::Nat => Ratio::whole(i),
            Kind::Int => Ratio::whole(signed(i)),
            Kind::Real => match index {
                0..=4 => Ratio::whole(signed(i)),
                5 => Ratio { over: 1, under: 2 },
                6 => Ratio { over: -1, under: 2 },
                _ => Ratio::whole(signed(i - 2)),
            },
        }
    }

    fn contains(self, value: Ratio) -> bool {
        match self {
            Kind::Nat => value.under == 1 && value.over >= 0,
            Kind::Int => value.under == 1,
            Kind::Real => true,
        }
    }
}

/// A fraction in lowest terms with `under > 0`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Ratio {
    over: i128,
    under: i128,
}

impl Ratio {
    const ZERO: Ratio = Ratio::whole(0);
    const ONE: Ratio = Ratio::whole(1);

    const fn whole(n: i128) -> Ratio {
        Ratio { over: n, under: 1 }
    }

    fn new(over: i128, under: i128) -> Option<Ratio> {
        if under == 0 || over == i128::MIN || under == i128::MIN {
            return None;
        }
        let (mut a, mut b) = (over.unsigned_abs(), under.unsigned_abs());
        while b != 0 {
            (a, b) = (b, a % b);
        }
        let divisor = a as i128 * under.signum();
        Some(Ratio {
            over: over / divisor,
            under: under / divisor,
        })
    }

    fn add(self, other: Ratio) -> Option<Ratio> {
        Ratio::new(
            self.over
                .checked_mul(other.under)?
                .checked_add(other.over.checked_mul(self.under)?)?,
            self.under.checked_mul(other.under)?,
        )
    }

    fn neg(self) -> Ratio {
        Ratio {
            over: -self.over,
            under: self.under,
        }
    }

    fn sub(self, other: Ratio) -> Option<Ratio> {
        self.add(other.neg())
    }

    fn mul(self, other: Ratio) -> Option<Ratio> {
        Ratio::new(
            self.over.checked_mul(other.over)?,
            self.under.checked_mul(other.under)?,
        )
    }

    fn div(self, other: Ratio) -> Option<Ratio> {
        self.mul(Ratio::new(other.under, other.over)?)
    }

    fn pow(self, n: Ratio) -> Option<Ratio> {
        let n = u32::try_from(n.over).ok()?;
        Ratio::new(self.over.checked_pow(n)?, self.under.checked_pow(n)?)
    }

    fn le(self, other: Ratio) -> Option<bool> {
        Some(self.sub(other)?.over <= 0)
    }

    fn floor(self) -> Ratio {
        Ratio::whole(self.over.div_euclid(self.under))
    }
}

impl std::fmt::Display for Ratio {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.over)?;
        if self.under != 1 {
            write!(f, "/{}", self.under)?;
        }
        Ok(())
    }
}

#[derive(Clone, Debug)]
enum Num {
    Var(usize),
    Value(Ratio),
    Add(Box<Num>, Box<Num>),
    Neg(Box<Num>),
    Mul(Box<Num>, Box<Num>),
    Pow(Box<Num>, Box<Num>),
    Div(Box<Num>, Box<Num>),
    /// `a - b` on `Nat`, which stops at 0.
    Monus(Box<Num>, Box<Num>),
    Floor(Box<Num>),
    /// Quotient and remainder, for a positive divisor.
    Quotient(Box<Num>, Box<Num>),
    Remainder(Box<Num>, Box<Num>),
    Unknown,
}

#[derive(Clone, Debug)]
enum Truth {
    Value(bool),
    Not(Box<Truth>),
    And(Box<Truth>, Box<Truth>),
    Or(Box<Truth>, Box<Truth>),
    Imp(Box<Truth>, Box<Truth>),
    Iff(Box<Truth>, Box<Truth>),
    Eq(Num, Num),
    Le(Num, Num),
    Lt(Num, Num),
    Prime(Num),
    All(usize, Kind, Box<Truth>),
    Some(usize, Kind, Box<Truth>),
    Unknown,
}

struct Compiler<'a> {
    env: &'a Env,
    /// Free and opened variables; the position is the variable's number.
    vars: Vec<(Name, Type)>,
    pow: bool,
    steps: usize,
    /// Whether something in the formula is not a standard operation.
    strange: bool,
}

impl Compiler<'_> {
    fn unknown_num(&mut self) -> Num {
        self.strange = true;
        Num::Unknown
    }

    fn unknown(&mut self) -> Truth {
        self.strange = true;
        Truth::Unknown
    }

    fn variable(&mut self, name: &Name, ty: &Type) -> usize {
        if let Some(i) = self.vars.iter().position(|(n, t)| n == name && t == ty) {
            return i;
        }
        self.vars.push((name.clone(), ty.clone()));
        self.vars.len() - 1
    }

    /// Opens a quantifier's body with a variable that is not in use.
    fn open(&mut self, lam: &Term) -> Option<(usize, Term)> {
        let used: BTreeSet<Name> = self.vars.iter().map(|(n, _)| n.clone()).collect();
        let (var, body) = lam.open_fresh(&used)?;
        let (name, ty) = var.as_free()?;
        Some((self.variable(name, ty), body))
    }

    /// `t` with the definition at its head replaced by its meaning.
    fn unfold(&self, t: &Term) -> Option<Term> {
        let (head, args) = t.strip_app();
        let (name, ty) = head.as_const()?;
        let theorem = self.env.theory().definition(name.as_str())?;
        let (_, body) = theorem.concl().dest_eq()?;
        let mut types = TypeSubst::new();
        if !Type::match_against(body.ty(), ty, &mut types) {
            return None;
        }
        let mut result = body.subst_type(&types);
        for arg in args {
            result = match result.is_lam() {
                true => result.beta_apply(arg).ok()?,
                false => Term::app(&result, arg).ok()?,
            };
        }
        Some(result)
    }

    fn enough(&mut self, depth: usize) -> bool {
        self.steps += 1;
        depth > MAX_DEPTH || self.steps > 20_000
    }

    fn num(&mut self, t: &Term, depth: usize) -> Num {
        if self.enough(depth) {
            return self.unknown_num();
        }
        if let Some((name, ty)) = t.as_free() {
            return match kind(ty) {
                Some(_) => Num::Var(self.variable(name, ty)),
                None => self.unknown_num(),
            };
        }
        let Some(result) = kind(t.ty()) else {
            return self.unknown_num();
        };
        if let Some(n) = numeral_value(t) {
            return match i128::try_from(n) {
                Ok(n) => Num::Value(Ratio::whole(n)),
                Err(_) => self.unknown_num(),
            };
        }
        let (head, args) = t.strip_app();
        let Some((name, _)) = head.as_const() else {
            return match t.beta_head() {
                Some(next) => self.num(&next, depth + 1),
                None => self.unknown_num(),
            };
        };
        // The library's words, by a theorem only the library proves.
        let library = |theorem: &str| self.env.theorem_exact(&Name::new(theorem)).is_some();
        let one = || Box::new(Num::Value(Ratio::ONE));
        match (result, name.as_str(), args.as_slice()) {
            (Kind::Nat, "succ", [a]) => Num::Add(self.boxed(a, depth), one()),
            (Kind::Nat, "pred", [a]) => Num::Monus(self.boxed(a, depth), one()),
            (Kind::Nat, "sub", [a, b]) => Num::Monus(self.boxed(a, depth), self.boxed(b, depth)),
            (Kind::Nat, "add", [a, b])
            | (Kind::Int, "Int.add", [a, b])
            | (Kind::Real, "Real.add", [a, b]) => {
                Num::Add(self.boxed(a, depth), self.boxed(b, depth))
            }
            (Kind::Nat, "mul", [a, b])
            | (Kind::Int, "Int.mul", [a, b])
            | (Kind::Real, "Real.mul", [a, b]) => {
                Num::Mul(self.boxed(a, depth), self.boxed(b, depth))
            }
            (Kind::Int, "Int.sub", [a, b]) | (Kind::Real, "Real.sub", [a, b]) => Num::Add(
                self.boxed(a, depth),
                Box::new(Num::Neg(self.boxed(b, depth))),
            ),
            (Kind::Int, "Int.neg", [a]) | (Kind::Real, "Real.neg", [a]) => {
                Num::Neg(self.boxed(a, depth))
            }
            (Kind::Int, "Int.of", [a]) | (Kind::Real, "Real.of" | "Real.ofInt", [a]) => {
                self.num(a, depth + 1)
            }
            (Kind::Int, "Int.negSucc", [a]) => {
                Num::Neg(Box::new(Num::Add(self.boxed(a, depth), one())))
            }
            (Kind::Nat, "pow", [a, n]) if self.pow => {
                Num::Pow(self.boxed(a, depth), self.boxed(n, depth))
            }
            (Kind::Int, "Int.pow", [a, n]) | (Kind::Real, "Real.pow", [a, n]) => {
                Num::Pow(self.boxed(a, depth), self.boxed(n, depth))
            }
            (Kind::Real, "Real.div", [a, b]) => {
                Num::Div(self.boxed(a, depth), self.boxed(b, depth))
            }
            (Kind::Real, "Real.inv", [a]) => Num::Div(one(), self.boxed(a, depth)),
            (Kind::Int, "floor", [a]) if library("Real.floor_spec") => {
                Num::Floor(self.boxed(a, depth))
            }
            (Kind::Int, "div", [a, b]) if library("div_mod_unique") => {
                Num::Quotient(self.boxed(a, depth), self.boxed(b, depth))
            }
            (Kind::Int, "mod", [a, b]) if library("div_mod_unique") => {
                Num::Remainder(self.boxed(a, depth), self.boxed(b, depth))
            }
            _ => match self.unfold(t) {
                Some(next) => self.num(&next, depth + 1),
                None => self.unknown_num(),
            },
        }
    }

    fn boxed(&mut self, t: &Term, depth: usize) -> Box<Num> {
        Box::new(self.num(t, depth + 1))
    }

    fn truth(&mut self, t: &Term, depth: usize) -> Truth {
        if self.enough(depth) {
            return self.unknown();
        }
        let next = depth + 1;
        if t.is_true() || t.is_false() {
            return Truth::Value(t.is_true());
        }
        if let Some(a) = t.dest_not() {
            return Truth::Not(Box::new(self.truth(a, next)));
        }
        let connectives: [(_, fn(Box<Truth>, Box<Truth>) -> Truth); 4] = [
            (t.dest_and(), Truth::And),
            (t.dest_or(), Truth::Or),
            (t.dest_imp(), Truth::Imp),
            (t.dest_iff(), Truth::Iff),
        ];
        for (parts, connective) in connectives {
            if let Some((a, b)) = parts {
                return connective(Box::new(self.truth(a, next)), Box::new(self.truth(b, next)));
            }
        }
        if let Some((a, b)) = t.dest_eq() {
            return match kind(a.ty()) {
                Some(_) => Truth::Eq(self.num(a, next), self.num(b, next)),
                None => self.unknown(),
            };
        }
        for (lam, all) in [(t.dest_forall(), true), (t.dest_exists(), false)] {
            let Some(lam) = lam else { continue };
            let Some((var, body)) = self.open(lam) else {
                return self.unknown();
            };
            let Some(kind) = kind(&self.vars[var].1) else {
                return self.unknown();
            };
            let body = Box::new(self.truth(&body, next));
            return match all {
                true => Truth::All(var, kind, body),
                false => Truth::Some(var, kind, body),
            };
        }
        let (head, args) = t.strip_app();
        let library = |theorem: &str| self.env.theorem_exact(&Name::new(theorem)).is_some();
        if let (Some((name, _)), [a, b]) = (head.as_const(), args.as_slice()) {
            match name.as_str() {
                "le" | "Int.le" | "Real.le" if kind(a.ty()).is_some() => {
                    return Truth::Le(self.num(a, next), self.num(b, next));
                }
                "lt" | "Int.lt" | "Real.lt" if kind(a.ty()).is_some() => {
                    return Truth::Lt(self.num(a, next), self.num(b, next));
                }
                _ => {}
            }
        }
        if let (Some((name, _)), [a]) = (head.as_const(), args.as_slice()) {
            match name.as_str() {
                "Prime" if kind(a.ty()) == Some(Kind::Int) && library("prime_check") => {
                    return Truth::Prime(self.num(a, next));
                }
                // Every value that is tried is a fraction.
                "Rational" if kind(a.ty()) == Some(Kind::Real) && library("rational_iff") => {
                    return match self.num(a, next) {
                        Num::Unknown => Truth::Unknown,
                        a => Truth::Eq(a.clone(), a),
                    };
                }
                _ => {}
            }
        }
        match t.beta_head().or_else(|| self.unfold(t)) {
            Some(meaning) => self.truth(&meaning, next),
            None => self.unknown(),
        }
    }
}

/// Values of the variables, `None` for one that has none yet.
struct Point<'a> {
    values: Vec<Option<Ratio>>,
    steps: &'a Cell<usize>,
}

impl Point<'_> {
    fn num(&self, e: &Num) -> Option<Ratio> {
        self.steps.set(self.steps.get() + 1);
        match e {
            Num::Var(i) => self.values[*i],
            Num::Value(r) => Some(*r),
            Num::Add(a, b) => self.num(a)?.add(self.num(b)?),
            Num::Neg(a) => Some(self.num(a)?.neg()),
            Num::Mul(a, b) => self.num(a)?.mul(self.num(b)?),
            Num::Pow(a, n) => self.num(a)?.pow(self.num(n)?),
            // Nothing is assumed about division by zero.
            Num::Div(a, b) => self.num(a)?.div(self.num(b)?),
            Num::Monus(a, b) => {
                let difference = self.num(a)?.sub(self.num(b)?)?;
                Some(if difference.over < 0 {
                    Ratio::ZERO
                } else {
                    difference
                })
            }
            Num::Floor(a) => Some(self.num(a)?.floor()),
            Num::Quotient(a, b) | Num::Remainder(a, b) => {
                let (a, b) = (self.num(a)?.over, self.num(b)?.over);
                if b <= 0 {
                    return None;
                }
                Some(Ratio::whole(match e {
                    Num::Quotient(..) => a.div_euclid(b),
                    _ => a.rem_euclid(b),
                }))
            }
            Num::Unknown => None,
        }
    }

    fn truth(&mut self, t: &Truth) -> Option<bool> {
        if self.steps.get() > MAX_STEPS {
            return None;
        }
        self.steps.set(self.steps.get() + 1);
        match t {
            Truth::Value(b) => Some(*b),
            Truth::Not(a) => Some(!self.truth(a)?),
            Truth::And(a, b) => match self.truth(a) {
                Some(false) => Some(false),
                Some(true) => self.truth(b),
                None => (self.truth(b) == Some(false)).then_some(false),
            },
            Truth::Or(a, b) => match self.truth(a) {
                Some(true) => Some(true),
                Some(false) => self.truth(b),
                None => (self.truth(b) == Some(true)).then_some(true),
            },
            Truth::Imp(a, b) => match self.truth(a) {
                Some(false) => Some(true),
                Some(true) => self.truth(b),
                None => (self.truth(b) == Some(true)).then_some(true),
            },
            Truth::Iff(a, b) => Some(self.truth(a)? == self.truth(b)?),
            Truth::Eq(a, b) => Some(self.num(a)? == self.num(b)?),
            Truth::Le(a, b) => self.num(a)?.le(self.num(b)?),
            Truth::Lt(a, b) => Some(!self.num(b)?.le(self.num(a)?)?),
            Truth::Prime(a) => {
                let p = self.num(a)?.over;
                if p > 10_000 {
                    return None;
                }
                Some(p > 1 && (2..p).take_while(|d| d * d <= p).all(|d| p % d != 0))
            }
            Truth::All(var, kind, body) => self.search(*var, *kind, body, false).then_some(false),
            Truth::Some(var, kind, body) => self.exists(*var, *kind, body),
            Truth::Unknown => None,
        }
    }

    /// Whether some small value gives `body` the wanted truth value.
    fn search(&mut self, var: usize, kind: Kind, body: &Truth, wanted: bool) -> bool {
        let found = (0..QUANTIFIER_VALUES).any(|i| {
            self.values[var] = Some(kind.value(i));
            self.truth(body) == Some(wanted)
        });
        self.values[var] = None;
        found
    }

    /// `n = d * k` has at most one solution `k` when `d` is not 0, so
    /// an equation like it settles whether there is one at all.
    fn exists(&mut self, var: usize, kind: Kind, body: &Truth) -> Option<bool> {
        let mut parts = Vec::new();
        conjuncts(body, &mut parts);
        for part in &parts {
            let Truth::Eq(a, b) = part else { continue };
            if !(linear(a, var) && linear(b, var)) {
                continue;
            }
            let mut gap = |value: Ratio| {
                self.values[var] = Some(value);
                let gap = self.num(a).zip(self.num(b)).and_then(|(a, b)| a.sub(b));
                self.values[var] = None;
                gap
            };
            let (Some(at_zero), Some(at_one)) = (gap(Ratio::ZERO), gap(Ratio::ONE)) else {
                continue;
            };
            let slope = at_one.sub(at_zero)?;
            if slope == Ratio::ZERO {
                if at_zero != Ratio::ZERO {
                    return Some(false);
                }
                continue;
            }
            let solution = at_zero.neg().div(slope)?;
            if !kind.contains(solution) {
                return Some(false);
            }
            self.values[var] = Some(solution);
            let result = self.truth(body);
            self.values[var] = None;
            return result;
        }
        self.search(var, kind, body, true).then_some(true)
    }
}

fn conjuncts<'a>(t: &'a Truth, out: &mut Vec<&'a Truth>) {
    match t {
        Truth::And(a, b) => {
            conjuncts(a, out);
            conjuncts(b, out);
        }
        _ => out.push(t),
    }
}

fn mentions(e: &Num, var: usize) -> bool {
    match e {
        Num::Var(i) => *i == var,
        Num::Value(_) | Num::Unknown => false,
        Num::Neg(a) | Num::Floor(a) => mentions(a, var),
        Num::Add(a, b)
        | Num::Mul(a, b)
        | Num::Pow(a, b)
        | Num::Div(a, b)
        | Num::Monus(a, b)
        | Num::Quotient(a, b)
        | Num::Remainder(a, b) => mentions(a, var) || mentions(b, var),
    }
}

/// Whether `e` is `p * var + q` for some `p` and `q` without `var`.
fn linear(e: &Num, var: usize) -> bool {
    match e {
        Num::Add(a, b) => linear(a, var) && linear(b, var),
        Num::Neg(a) => linear(a, var),
        Num::Mul(a, b) => {
            (linear(a, var) && !mentions(b, var)) || (!mentions(a, var) && linear(b, var))
        }
        Num::Div(a, b) => linear(a, var) && !mentions(b, var),
        Num::Var(_) => true,
        _ => !mentions(e, var),
    }
}

/// What a search over numbers found.
pub enum Search {
    /// Values that make the statement false, as `n = 2, m = 0`.
    Refuted(String),
    /// Nothing, though every symbol was understood.
    Nothing,
    /// Nothing, and part of the statement was not understood.
    NotUnderstood,
}

/// Whether `pow`, which a file defines for itself, is exponentiation:
/// its recursion equations determine it, so it is when the usual one
/// satisfies all of them.
fn pow_is_standard(env: &Env) -> bool {
    let mut equations = env
        .all_equations()
        .filter(|(name, _)| name.as_str() == "pow")
        .peekable();
    equations.peek().is_some()
        && equations.all(|(_, thm)| {
            let mut compiler = Compiler::new(env, true);
            let (statement, vars) = compiler.statement(thm.concl());
            let steps = Cell::new(0);
            vars.len() <= 2
                && vars.iter().all(|(_, kind)| *kind == Kind::Nat)
                && (0..16).all(|i| {
                    let mut point = Point {
                        values: vec![None; compiler.vars.len()],
                        steps: &steps,
                    };
                    for ((var, _), value) in vars.iter().zip([i % 4, i / 4]) {
                        point.values[*var] = Some(Ratio::whole(value));
                    }
                    point.truth(&statement) == Some(true)
                })
        })
}

impl Compiler<'_> {
    fn new(env: &Env, pow: bool) -> Compiler<'_> {
        Compiler {
            env,
            vars: Vec::new(),
            pow,
            steps: 0,
            strange: false,
        }
    }

    /// The formula, with the quantifiers in front of it opened, and the
    /// numeric variables whose values are to be chosen.
    fn statement(&mut self, statement: &Term) -> (Truth, Vec<(usize, Kind)>) {
        let mut opened = statement.clone();
        // Name the theorem's own variables before any that is opened.
        for (name, ty) in super::arith::free_vars_in_order(statement) {
            self.variable(&name, &ty);
        }
        while let Some(lam) = opened.dest_forall() {
            match self.open(&lam.clone()) {
                Some((_, body)) => opened = body,
                None => break,
            }
        }
        let count = self.vars.len();
        let formula = self.truth(&opened, 0);
        let vars = self.vars[..count]
            .iter()
            .enumerate()
            .filter_map(|(i, (_, ty))| Some((i, kind(ty)?)))
            .collect();
        (formula, vars)
    }
}

/// Variables that a hypothesis `v = e` gives the value of, in an order in
/// which they can be computed. `a = 2 * x` leaves only `x` to choose.
fn determined<'a>(formula: &'a Truth, vars: &[(usize, Kind)]) -> Vec<(usize, Kind, &'a Num)> {
    let mut equations = Vec::new();
    let mut rest = formula;
    while let Truth::Imp(hypothesis, conclusion) = rest {
        let mut parts = Vec::new();
        conjuncts(hypothesis, &mut parts);
        for part in parts {
            if let Truth::Eq(a, b) = part {
                equations.push((a, b));
                equations.push((b, a));
            }
        }
        rest = conclusion;
    }
    let mut found: Vec<(usize, Kind, &Num)> = Vec::new();
    for (left, right) in equations {
        let Num::Var(var) = left else { continue };
        let Some((_, kind)) = vars.iter().find(|(v, _)| v == var) else {
            continue;
        };
        // Neither already determined, nor needed to compute `right`.
        let mut needs: Vec<usize> = vars
            .iter()
            .map(|(v, _)| *v)
            .filter(|v| mentions(right, *v))
            .collect();
        let mut next = 0;
        while next < needs.len() {
            if let Some((_, _, e)) = found.iter().find(|(v, ..)| *v == needs[next]) {
                for (v, _) in vars {
                    if mentions(e, *v) && !needs.contains(v) {
                        needs.push(*v);
                    }
                }
            }
            next += 1;
        }
        if found.iter().any(|(v, ..)| v == var) || needs.contains(var) {
            continue;
        }
        // Those that use this one are computed after it.
        let place = found
            .iter()
            .position(|(_, _, e)| mentions(e, *var))
            .unwrap_or(found.len());
        // ... and this one after those it uses.
        let after = found
            .iter()
            .rposition(|(v, ..)| needs.contains(v))
            .map_or(0, |i| i + 1);
        if after <= place {
            found.insert(place, (*var, *kind, right));
        }
    }
    found
}

/// Looks for small values that make `statement` false.
pub fn search(env: &Env, statement: &Term) -> Search {
    let mut compiler = Compiler::new(env, pow_is_standard(env));
    let (formula, vars) = compiler.statement(statement);
    let nothing = match compiler.strange {
        true => Search::NotUnderstood,
        false => Search::Nothing,
    };
    if vars.is_empty() {
        return nothing;
    }
    let computed = determined(&formula, &vars);
    let chosen: Vec<(usize, Kind)> = vars
        .iter()
        .copied()
        .filter(|(v, _)| !computed.iter().any(|(c, ..)| c == v))
        .collect();
    if chosen.len() > MAX_VARS {
        return nothing;
    }
    // As many values of each variable as the number of points allows.
    let mut each = 13usize;
    while each.pow(chosen.len() as u32) > MAX_POINTS {
        each -= 1;
    }
    let steps = Cell::new(0);
    let mut point = Point {
        values: vec![None; compiler.vars.len()],
        steps: &steps,
    };
    for index in 0..each.pow(chosen.len() as u32) {
        if steps.get() > MAX_STEPS {
            break;
        }
        let mut rest = index;
        for (var, kind) in &chosen {
            point.values[*var] = Some(kind.value(rest % each));
            rest /= each;
        }
        for (var, ..) in &computed {
            point.values[*var] = None;
        }
        let fits = computed.iter().all(|(var, kind, e)| {
            point.values[*var] = point.num(e).filter(|value| kind.contains(*value));
            point.values[*var].is_some()
        });
        if fits && point.truth(&formula) == Some(false) {
            let assignment: Vec<String> = vars
                .iter()
                .filter_map(|(v, _)| {
                    Some(format!("{} = {}", compiler.vars[*v].0, point.values[*v]?))
                })
                .collect();
            return Search::Refuted(assignment.join(", "));
        }
    }
    nothing
}
