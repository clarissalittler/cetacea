//! Evaluating closed terms.
//!
//! `decide` and the simplifier both meet terms with nothing unknown in
//! them: `choose(13, 7)`, or "no two of these 52 cards are the same".
//! Rewriting such a term pass by pass visits all of it once per step.
//! The evaluator here works the way a programming language does instead:
//! arguments first, then the one equation that applies, remembering the
//! value of every recursive call. `/\`, `\/` and `->` stop as soon as one
//! side settles the answer.
//!
//! Every answer is a kernel theorem `|- t = value`, so a mistake here can
//! lose an answer but never give a wrong one. A term the evaluator cannot
//! finish gives `None` and is left to the ordinary simplifier.

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;

use hol_elab::num::numeral_value;
use hol_elab::Env;
use hol_kernel::{
    assume, beta, beta_norm_conv, eq_mp, forall_elim, forall_intro, funext, iff_intro, imp_elim,
    imp_intro, inst, inst_type, mk_comb, refl, trans, DatatypeInfo, Name, Result, Term, TermView,
    Thm, Type, TypeSubst, MEM, SET, SET_OF,
};

use crate::conv::rhs;
use crate::num::{both, under, Lemmas, Num};
use crate::simp_rules::{case_rules, datatype_rules_for, reflexivity_rule, PROPOSITIONAL_RULES};

/// How deeply evaluation may nest. Each level costs stack, and the
/// browser build has little.
const MAX_DEPTH: u32 = 1200;

/// How many reductions one call may take before it gives up.
const MAX_STEPS: u64 = 2_000_000;

/// The most values a quantified variable may range over.
const MAX_VALUES: u64 = 5_000;

struct Equations {
    /// Which argument is taken apart, and how many there are.
    rec_arg: usize,
    arity: usize,
    by_ctor: BTreeMap<Name, Thm>,
}

struct Datatype {
    info: DatatypeInfo,
    /// `c xs = c ys <-> x1 = y1 /\ ...`, by constructor.
    injective: BTreeMap<Name, Thm>,
    /// `c xs = d ys <-> False`, by the two constructors.
    distinct: BTreeMap<(Name, Name), Thm>,
    /// What a quantifier over the type becomes, for a type that is not
    /// recursive: one statement per constructor.
    cases: Option<(Thm, Thm)>,
}

pub struct Evaluator {
    num: Rc<Num>,
    definitions: BTreeMap<Name, Thm>,
    equations: RefCell<BTreeMap<Name, Option<Rc<Equations>>>>,
    raw_equations: BTreeMap<Name, Vec<Thm>>,
    datatypes: RefCell<BTreeMap<Name, Rc<Datatype>>>,
    raw_datatypes: BTreeMap<Name, DatatypeInfo>,
    mem_set_of: Option<Thm>,
    set_ext: Option<Thm>,
    rules: BTreeMap<String, Thm>,
    /// `decide_P : P(x) <-> Q(x)` tells how to work out a definition `P`
    /// that cannot be computed as it stands, by the name of `P`. For a
    /// set `S`, `decide_in_S` does the same for `x in S`.
    methods: BTreeMap<Name, Thm>,
    /// `Nat.div_by` and `Nat.mod_by`, once a library has proved them.
    division: Lemmas,
    calls: RefCell<HashMap<Term, Thm>>,
    depth: Cell<u32>,
    steps: Cell<u64>,
}

impl std::fmt::Debug for Evaluator {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Evaluator")
    }
}

/// Whether a value of this type is itself a finished answer. Functions
/// and sets are not: they are carried around as written and only opened
/// when applied, or asked about a member.
fn is_data(ty: &Type) -> bool {
    ty.as_fun().is_none() && !matches!(ty, Type::Con(name, _) if name.as_str() == SET)
}

/// Whether nothing in `t` is unknown.
pub fn is_ground(t: &Term) -> bool {
    fn walk(t: &Term) -> bool {
        match t.view() {
            TermView::Free(..) => false,
            TermView::Bound(..) | TermView::Const(..) => true,
            TermView::App(f, x) => walk(f) && walk(x),
            TermView::Lam(_, _, body) => walk(body),
        }
    }
    t.is_closed() && walk(t)
}

/// Whether `t` is `pattern` with something for each of its variables,
/// adding what they stand for.
fn fits(pattern: &Term, t: &Term, types: &mut TypeSubst, values: &mut Vec<(Term, Term)>) -> bool {
    match (pattern.view(), t.view()) {
        (TermView::Free(_, ty), _) => {
            if let Some((_, known)) = values.iter().find(|(var, _)| var == pattern) {
                return known == t;
            }
            values.push((pattern.clone(), t.clone()));
            Type::match_against(ty, t.ty(), types)
        }
        (TermView::App(f, x), TermView::App(g, y)) => {
            fits(f, g, types, values) && fits(x, y, types, values)
        }
        (TermView::Const(c, ty), TermView::Const(d, want)) => {
            c == d && Type::match_against(ty, want, types)
        }
        _ => false,
    }
}

/// Extends `|- f = g` over the arguments: `|- f a b = g a b`.
fn over(mut head: Thm, args: &[&Term]) -> Result<Thm> {
    for arg in args {
        head = mk_comb(&head, &refl(arg)?)?;
    }
    Ok(head)
}

impl Evaluator {
    /// `None` while the Nat prelude is being checked.
    pub fn new(env: &Env) -> Option<Evaluator> {
        let num = Num::shared(env)?;
        let mut rules: BTreeMap<String, Thm> =
            PROPOSITIONAL_RULES.with(|rules| rules.iter().cloned().collect());
        rules.insert("eq_self".to_string(), reflexivity_rule().ok()?);
        let mut raw_equations: BTreeMap<Name, Vec<Thm>> = BTreeMap::new();
        for (name, thm) in env.all_equations() {
            raw_equations
                .entry(name.clone())
                .or_default()
                .push(thm.clone());
        }
        for (name, thms) in env.stepwise_equations() {
            raw_equations.insert(name.clone(), thms.clone());
        }
        Some(Evaluator {
            num,
            definitions: env
                .defs()
                .map(|def| (def.name.clone(), def.equation.clone()))
                .collect(),
            equations: RefCell::default(),
            raw_equations,
            datatypes: RefCell::default(),
            raw_datatypes: env
                .sorts()
                .filter_map(|(name, _)| {
                    let info = env.theory().datatype(name.as_str())?;
                    Some((name.clone(), info.clone()))
                })
                .collect(),
            mem_set_of: env.theory().theorem(hol_kernel::MEM_SET_OF).cloned(),
            set_ext: env.theory().theorem(hol_kernel::SET_EXT).cloned(),
            rules,
            methods: env
                .theorems()
                .filter_map(|info| {
                    let name = info.name.as_str().strip_prefix("decide_")?;
                    Some((Name::new(name), info.thm.clone()))
                })
                .collect(),
            division: Lemmas::collect(env, "Nat.divide_"),
            calls: RefCell::default(),
            depth: Cell::new(0),
            steps: Cell::new(0),
        })
    }

    /// `|- t = value`, with numbers in binary. `None` when `t` is not
    /// closed, or evaluation gets stuck or takes too long.
    pub fn evaluate(&self, t: &Term) -> Option<Thm> {
        if !is_ground(t) {
            return None;
        }
        self.depth.set(0);
        self.steps.set(0);
        self.eval(t)
    }

    /// The same, with numbers in the form they are shown in.
    pub fn evaluate_shown(&self, t: &Term) -> Option<Thm> {
        let thm = self.evaluate(t)?;
        if thm.concl().dest_eq()?.1.ty() == &Type::con("Nat", vec![]) {
            return trans(&thm, &self.num.to_shown(&rhs(&thm)).ok()?).ok();
        }
        // An integer is one constructor around a natural number.
        let value = rhs(&thm);
        if let Some((sign, n)) = value.as_app() {
            if value.ty() == &Type::con("Int", vec![]) && numeral_value(n).is_some() {
                let shown = under(sign, &self.num.to_shown(n).ok()?).ok()?;
                return trans(&thm, &shown).ok();
            }
        }
        Some(thm)
    }

    /// The truth value of a closed statement.
    pub fn truth(&self, t: &Term) -> Option<bool> {
        let value = rhs(&self.evaluate(t)?);
        match (value.is_true(), value.is_false()) {
            (true, _) => Some(true),
            (_, true) => Some(false),
            _ => None,
        }
    }

    fn eval(&self, t: &Term) -> Option<Thm> {
        self.steps.set(self.steps.get() + 1);
        if self.depth.get() >= MAX_DEPTH || self.steps.get() > MAX_STEPS {
            return None;
        }
        self.depth.set(self.depth.get() + 1);
        let result = self.eval_inner(t);
        self.depth.set(self.depth.get() - 1);
        result
    }

    /// Continues from `|- t = u` with the value of `u`.
    fn then(&self, step: Thm) -> Option<Thm> {
        let next = self.eval(&rhs(&step))?;
        trans(&step, &next).ok()
    }

    fn rule(&self, name: &str, args: &[&Term]) -> Option<Thm> {
        let mut thm = self.rules.get(name)?.clone();
        for arg in args {
            thm = forall_elim(&thm, arg).ok()?;
        }
        Some(thm)
    }

    /// `|- (x = x) = True`.
    fn same(&self, x: &Term) -> Option<Thm> {
        let map: TypeSubst = [(Name::new("A"), x.ty().clone())].into_iter().collect();
        forall_elim(&inst_type(self.rules.get("eq_self")?, &map), x).ok()
    }

    /// An argument, evaluated if it is data and left alone otherwise.
    fn argument(&self, t: &Term) -> Option<Thm> {
        if is_data(t.ty()) && !t.ty().is_prop() {
            self.eval(t)
        } else {
            refl(t).ok()
        }
    }

    fn eval_inner(&self, t: &Term) -> Option<Thm> {
        if !is_data(t.ty()) || t.is_true() || t.is_false() {
            return refl(t).ok();
        }
        if t.ty().is_prop() {
            if let Some((a, b)) = t.dest_and() {
                return self.connective(t, a, b, "and", false);
            }
            if let Some((a, b)) = t.dest_or() {
                return self.connective(t, a, b, "or", true);
            }
            if let Some((a, b)) = t.dest_imp() {
                return self.implication(t, a, b);
            }
            if let Some((a, b)) = t.dest_eq() {
                return self.equation(t, a, b);
            }
            if let Some((x, set)) = t.dest_mem() {
                return self.membership(t, x, set);
            }
            if let Some(pred) = t.dest_forall() {
                return self.quantifier(t, pred, true);
            }
            if let Some(pred) = t.dest_exists() {
                return self.quantifier(t, pred, false);
            }
        }
        if numeral_value(t).is_some() {
            return self.num.to_binary(t).ok();
        }
        let (head, args) = t.strip_app();
        if let Some((name, _)) = head.as_const() {
            if let Some(result) = self.arithmetic(t, name.as_str(), head, &args) {
                return result;
            }
            if matches!(name.as_str(), "Nat.div" | "Nat.mod") && args.len() == 2 {
                if let Some(thm) = self.divide(name.as_str(), head, &args) {
                    return Some(thm);
                }
            }
            if self.is_constructor(t.ty(), name) {
                let mut thm = refl(head).ok()?;
                for arg in &args {
                    thm = mk_comb(&thm, &self.argument(arg)?).ok()?;
                }
                return Some(thm);
            }
        }
        // Evaluate the arguments, then take one step at the head.
        let mut inputs = refl(head).ok()?;
        for arg in &args {
            inputs = mk_comb(&inputs, &self.argument(arg)?).ok()?;
        }
        let call = rhs(&inputs);
        let is_recursive = head
            .as_const()
            .is_some_and(|(name, _)| self.raw_equations.contains_key(name));
        if is_recursive {
            if let Some(known) = self.calls.borrow().get(&call) {
                return trans(&inputs, known).ok();
            }
        }
        if is_recursive {
            self.count_up(&call);
        }
        let answer = self.then(self.head_step(&call)?)?;
        if is_recursive {
            self.calls.borrow_mut().insert(call, answer.clone());
        }
        trans(&inputs, &answer).ok()
    }

    /// `|- n mod d = r` from `d * q + r = n`, rather than by counting.
    fn divide(&self, name: &str, head: &Term, args: &[&Term]) -> Option<Thm> {
        let (a, b) = (self.eval(args[0])?, self.eval(args[1])?);
        let step = both(head, &a, &b).ok()?;
        let (n, d) = (rhs(&a), rhs(&b));
        let (vn, vd) = (numeral_value(&n)?, numeral_value(&d)?);
        if vd.bits() == 0 {
            return None;
        }
        let q = self.num.lit(&(&vn / &vd)).ok()?;
        let r = self.num.lit(&(&vn % &vd)).ok()?;
        let product = self.num.mul(&d, &q).ok()?;
        let shifted = both(&self.num.add, &product, &refl(&r).ok()?).ok()?;
        let whole = trans(&shifted, &self.num.add(&rhs(&product), &r).ok()?).ok()?;
        let small = Num::is_true(&self.num.lt(&r, &d).ok()?).ok()?;
        let lemma = name.strip_prefix("Nat.")?;
        let result = self
            .division
            .apply(lemma, &[&n, &d, &q, &r], &[&whole, &small])
            .ok()?;
        trans(&step, &result).ok()
    }

    /// Recursion on a large number would nest as deeply as the number is
    /// large. Working up to it in strides leaves the values the recursion
    /// needs in the table of known calls.
    fn count_up(&self, call: &Term) {
        const STRIDE: u32 = 100;
        const MOST: u32 = 20_000;
        let (head, args) = call.strip_app();
        let Some(rec_arg) = head
            .as_const()
            .and_then(|(name, _)| self.equations_of(name))
            .map(|equations| equations.rec_arg)
        else {
            return;
        };
        let Some(n) = args.get(rec_arg).and_then(|arg| numeral_value(arg)) else {
            return;
        };
        let Ok(n) = u32::try_from(&n) else { return };
        // The recursion itself also lands here, one below a stride's end.
        if n <= STRIDE || n > MOST || self.depth.get() + n < MAX_DEPTH / 4 {
            return;
        }
        let at = |k: u32| -> Option<Term> {
            let mut term = head.clone();
            for (i, arg) in args.iter().enumerate() {
                let arg = if i == rec_arg {
                    self.num.small(k).ok()?
                } else {
                    (*arg).clone()
                };
                term = Term::app(&term, &arg).ok()?;
            }
            Some(term)
        };
        let below = at(n - 1).is_some_and(|t| self.calls.borrow().contains_key(&t));
        let nearby = (n / STRIDE) * STRIDE;
        let started = at(nearby).is_some_and(|t| self.calls.borrow().contains_key(&t));
        if below || started {
            return;
        }
        for k in (STRIDE..n).step_by(STRIDE as usize) {
            let Some(term) = at(k) else { return };
            if self.calls.borrow().contains_key(&term) {
                continue;
            }
            let Some(step) = self.head_step(&term) else {
                return;
            };
            let Some(value) = self.then(step) else { return };
            self.calls.borrow_mut().insert(term, value);
        }
    }

    /// `|- t = u` from the library's `decide_P`, for a `t` that is `P` of
    /// something.
    fn method(&self, name: &str, t: &Term) -> Option<Thm> {
        let method = self.methods.get(&Name::new(name))?;
        let mut types = TypeSubst::new();
        if !fits(method.concl().dest_eq()?.0, t, &mut types, &mut Vec::new()) {
            return None;
        }
        let method = inst_type(method, &types);
        let mut values = Vec::new();
        fits(method.concl().dest_eq()?.0, t, &mut types, &mut values);
        inst(&method, &values).ok()
    }

    /// One reduction at the head of an application whose arguments are
    /// already values: beta, a definition, or a recursive equation.
    fn head_step(&self, t: &Term) -> Option<Thm> {
        let (head, args) = t.strip_app();
        if head.is_lam() {
            let first = beta(&Term::app(head, args.first()?).ok()?).ok()?;
            return over(first, &args[1..]).ok();
        }
        let (name, ty) = head.as_const()?;
        if let Some(step) = self.method(name.as_str(), t) {
            return Some(step);
        }
        if let Some(definition) = self.definitions.get(name) {
            let (generic, _) = definition.concl().dest_eq()?;
            let mut types = TypeSubst::new();
            if !Type::match_against(generic.ty(), ty, &mut types) {
                return None;
            }
            return over(inst_type(definition, &types), &args).ok();
        }
        let equations = self.equations_of(name)?;
        if args.len() < equations.arity {
            return None;
        }
        let subject = args[equations.rec_arg];
        // `|- subject = c xs`: already so, unless it is a number.
        let opened = if numeral_value(subject).is_some_and(|n| n.bits() > 0) {
            self.num.as_succ(subject).ok()?
        } else {
            refl(subject).ok()?
        };
        let shape = rhs(&opened);
        let (ctor, parts) = shape.strip_app();
        let equation = equations.by_ctor.get(ctor.as_const()?.0)?;
        let mut types = TypeSubst::new();
        let generic = {
            let mut body = equation.concl();
            while let Some(TermView::Lam(_, _, inner)) = body.dest_forall().map(Term::view) {
                body = inner;
            }
            body.dest_eq()?.0.strip_app().0.ty().clone()
        };
        if !Type::match_against(&generic, ty, &mut types) {
            return None;
        }
        let mut thm = inst_type(equation, &types);
        for (i, arg) in args[..equations.arity].iter().enumerate() {
            if i == equations.rec_arg {
                for part in &parts {
                    thm = forall_elim(&thm, part).ok()?;
                }
            } else {
                thm = forall_elim(&thm, arg).ok()?;
            }
        }
        let mut call = refl(head).ok()?;
        for (i, arg) in args[..equations.arity].iter().enumerate() {
            let arg = if i == equations.rec_arg {
                opened.clone()
            } else {
                refl(arg).ok()?
            };
            call = mk_comb(&call, &arg).ok()?;
        }
        over(trans(&call, &thm).ok()?, &args[equations.arity..]).ok()
    }

    fn equations_of(&self, name: &Name) -> Option<Rc<Equations>> {
        if let Some(known) = self.equations.borrow().get(name) {
            return known.clone();
        }
        let built = self.build_equations(name).map(Rc::new);
        self.equations
            .borrow_mut()
            .insert(name.clone(), built.clone());
        built
    }

    fn build_equations(&self, name: &Name) -> Option<Equations> {
        let mut by_ctor = BTreeMap::new();
        let mut shape = None;
        for thm in self.raw_equations.get(name)? {
            let mut body = thm.concl();
            while let Some(TermView::Lam(_, _, inner)) = body.dest_forall().map(Term::view) {
                body = inner;
            }
            let (lhs, _) = body.dest_eq()?;
            let (_, args) = lhs.strip_app();
            let rec_arg = args
                .iter()
                .position(|arg| !matches!(arg.view(), TermView::Bound(..)))?;
            let ctor = args[rec_arg].strip_app().0.as_const()?.0.clone();
            shape = Some((rec_arg, args.len()));
            by_ctor.insert(ctor, thm.clone());
        }
        let (rec_arg, arity) = shape?;
        Some(Equations {
            rec_arg,
            arity,
            by_ctor,
        })
    }

    fn datatype(&self, name: &Name) -> Option<Rc<Datatype>> {
        if let Some(known) = self.datatypes.borrow().get(name) {
            return Some(known.clone());
        }
        let info = self.raw_datatypes.get(name)?.clone();
        let recursive = info.ctors.iter().any(|c| c.recursive.contains(&true));
        let (injective, distinct) = datatype_rules_for(&info);
        let built = Rc::new(Datatype {
            cases: (!recursive).then(|| case_rules(&info).ok()).flatten(),
            info,
            injective,
            distinct,
        });
        self.datatypes
            .borrow_mut()
            .insert(name.clone(), built.clone());
        Some(built)
    }

    fn is_constructor(&self, ty: &Type, name: &Name) -> bool {
        match ty {
            Type::Con(owner, _) => self
                .raw_datatypes
                .get(owner)
                .is_some_and(|info| info.ctor(name).is_some()),
            Type::Var(_) => false,
        }
    }

    /// The built-in operations on numbers. The outer `None` means `t` is
    /// not one of them.
    fn arithmetic(&self, t: &Term, name: &str, head: &Term, args: &[&Term]) -> Option<Option<Thm>> {
        let binary = matches!(name, "add" | "mul" | "sub" | "le" | "lt");
        let unary = matches!(name, "succ" | "pred");
        if !(binary && args.len() == 2 || unary && args.len() == 1) {
            return None;
        }
        Some((|| {
            let a = self.eval(args[0])?;
            if unary {
                let step = under(head, &a).ok()?;
                let value = if name == "succ" {
                    self.num.succ(&rhs(&a)).ok()?
                } else {
                    self.num.pred(&rhs(&a)).ok()?
                };
                return trans(&step, &value).ok();
            }
            let b = self.eval(args[1])?;
            let step = both(head, &a, &b).ok()?;
            let (a, b) = (rhs(&a), rhs(&b));
            let value = match name {
                "add" => self.num.add(&a, &b),
                "mul" => self.num.mul(&a, &b),
                "sub" => self.num.sub(&a, &b),
                "le" => self.num.le(&a, &b),
                _ => self.num.lt(&a, &b),
            };
            debug_assert_eq!(step.concl().dest_eq().map(|(l, _)| l == t), Some(true));
            trans(&step, &value.ok()?).ok()
        })())
    }

    /// `/\` and `\/`: `settles` is the value of one side that decides the
    /// whole.
    fn connective(&self, t: &Term, a: &Term, b: &Term, name: &str, settles: bool) -> Option<Thm> {
        let (op, _) = t.strip_app();
        let word = |v: bool| if v { "true" } else { "false" };
        let left = self.eval(a);
        if let Some(left) = &left {
            let step = both(op, left, &refl(b).ok()?).ok()?;
            let settled = if settles {
                rhs(left).is_true()
            } else {
                rhs(left).is_false()
            };
            let rule = self.rule(&format!("{name}_{}_left", word(settled == settles)), &[b])?;
            let step = trans(&step, &rule).ok()?;
            return if settled { Some(step) } else { self.then(step) };
        }
        // The left side is stuck; the right side may settle it alone.
        let right = self.eval(b)?;
        let settled = if settles {
            rhs(&right).is_true()
        } else {
            rhs(&right).is_false()
        };
        if !settled {
            return None;
        }
        let step = both(op, &refl(a).ok()?, &right).ok()?;
        let rule = self.rule(&format!("{name}_{}_right", word(settles)), &[a])?;
        trans(&step, &rule).ok()
    }

    fn implication(&self, t: &Term, a: &Term, b: &Term) -> Option<Thm> {
        let (op, _) = t.strip_app();
        if let Some(left) = self.eval(a) {
            let step = both(op, &left, &refl(b).ok()?).ok()?;
            if rhs(&left).is_false() {
                return trans(&step, &self.rule("imp_false_left", &[b])?).ok();
            }
            return self.then(trans(&step, &self.rule("imp_true_left", &[b])?).ok()?);
        }
        let right = self.eval(b)?;
        if !rhs(&right).is_true() {
            return None;
        }
        let step = both(op, &refl(a).ok()?, &right).ok()?;
        trans(&step, &self.rule("imp_true_right", &[a])?).ok()
    }

    fn equation(&self, t: &Term, a: &Term, b: &Term) -> Option<Thm> {
        if a == b {
            return self.same(a);
        }
        let (op, _) = t.strip_app();
        if !is_data(a.ty()) {
            return self.then(self.extensional(a, b)?);
        }
        let left = self.eval(a)?;
        if a.ty().is_prop() {
            let step = both(op, &left, &refl(b).ok()?).ok()?;
            let rule = if rhs(&left).is_true() {
                "iff_true_left"
            } else {
                "iff_false_left"
            };
            return self.then(trans(&step, &self.rule(rule, &[b])?).ok()?);
        }
        let right = self.eval(b)?;
        let step = both(op, &left, &right).ok()?;
        let (a, b) = (rhs(&left), rhs(&right));
        if a == b {
            return trans(&step, &self.same(&a)?).ok();
        }
        let Type::Con(owner, type_args) = a.ty() else {
            return None;
        };
        if owner.as_str() == "Nat" {
            return trans(&step, &self.num.ne(&a, &b).ok()?).ok();
        }
        let datatype = self.datatype(owner)?;
        let types: TypeSubst = datatype
            .info
            .params
            .iter()
            .cloned()
            .zip(type_args.iter().cloned())
            .collect();
        let ((ca, xs), (cb, ys)) = (a.strip_app(), b.strip_app());
        let (ca, cb) = (ca.as_const()?.0, cb.as_const()?.0);
        let same = ca == cb;
        let rule = if same {
            datatype.injective.get(ca)?
        } else {
            datatype.distinct.get(&(ca.clone(), cb.clone()))?
        };
        let mut rule = inst_type(rule, &types);
        for arg in xs.iter().chain(&ys) {
            rule = forall_elim(&rule, arg).ok()?;
        }
        let step = trans(&step, &rule).ok()?;
        if same {
            self.then(step)
        } else {
            Some(step)
        }
    }

    /// `|- (S = T) = (forall x, x in S <-> x in T)` for sets, and the same
    /// for functions with `S(x) = T(x)`.
    fn extensional(&self, a: &Term, b: &Term) -> Option<Thm> {
        let eq = Term::eq(a, b).ok()?;
        let element = match a.ty() {
            Type::Con(name, args) if name.as_str() == SET => args[0].clone(),
            ty => ty.as_fun()?.0.clone(),
        };
        let is_set = a.ty().as_fun().is_none();
        let x = Term::free("x", element);
        let at = |s: &Term| {
            if is_set {
                Term::mem(&x, s)
            } else {
                Term::app(s, &x)
            }
        };
        let (at_a, at_b) = (at(a).ok()?, at(b).ok()?);
        let everywhere = Term::forall(&x, &Term::eq(&at_a, &at_b).ok()?).ok()?;
        let assumed = assume(&eq).ok()?;
        let pointwise = if is_set {
            under(at_a.as_app()?.0, &assumed).ok()?
        } else {
            mk_comb(&assumed, &refl(&x).ok()?).ok()?
        };
        let forward = imp_intro(&eq, &forall_intro(&x, &pointwise).ok()?).ok()?;
        let all = assume(&everywhere).ok()?;
        let whole = if is_set {
            let map: TypeSubst = [(Name::new("A"), x.ty().clone())].into_iter().collect();
            let ext = inst_type(self.set_ext.as_ref()?, &map);
            let ext = forall_elim(&forall_elim(&ext, a).ok()?, b).ok()?;
            imp_elim(&ext, &all).ok()?
        } else {
            funext(&x, &forall_elim(&all, &x).ok()?).ok()?
        };
        iff_intro(&forward, &imp_intro(&everywhere, &whole).ok()?).ok()
    }

    /// `x in S`: open `S` up to a comprehension and ask about `x`.
    fn membership(&self, t: &Term, x: &Term, set: &Term) -> Option<Thm> {
        let (mem_x, _) = t.as_app()?;
        let (mem, _) = mem_x.as_app()?;
        let member = self.argument(x)?;
        let mut opened = refl(set).ok()?;
        for _ in 0..1000 {
            let current = rhs(&opened);
            let (head, args) = current.strip_app();
            if head.is_const_named(SET_OF) {
                break;
            }
            if let Some((name, _)) = head.as_const() {
                let step = both(mem, &member, &opened).ok()?;
                if let Some(method) = self.method(&format!("in_{name}"), &rhs(&step)) {
                    return self.then(trans(&step, &method).ok()?);
                }
            }
            // A recursive function needs its argument in constructor form.
            let mut inputs = refl(head).ok()?;
            for arg in &args {
                inputs = mk_comb(&inputs, &self.argument(arg)?).ok()?;
            }
            let step = trans(&inputs, &self.head_step(&rhs(&inputs))?).ok()?;
            opened = trans(&opened, &step).ok()?;
        }
        let step = both(mem, &member, &opened).ok()?;
        let comprehension = rhs(&opened);
        let (_, args) = comprehension.strip_app();
        let map: TypeSubst = [(Name::new("A"), x.ty().clone())].into_iter().collect();
        let rule = inst_type(self.mem_set_of.as_ref()?, &map);
        let rule = forall_elim(&rule, args.first()?).ok()?;
        let rule = forall_elim(&rule, &rhs(&member)).ok()?;
        let step = trans(&step, &rule).ok()?;
        debug_assert!(mem.is_const_named(MEM));
        self.then(step)
    }

    /// How many values a type has, if it is finite and built without
    /// recursion.
    fn count(&self, ty: &Type) -> Option<u64> {
        let Type::Con(name, args) = ty else {
            return None;
        };
        let info = self.raw_datatypes.get(name)?;
        let types: TypeSubst = info
            .params
            .iter()
            .cloned()
            .zip(args.iter().cloned())
            .collect();
        let mut total = 0u64;
        for ctor in &info.ctors {
            let mut ways = 1u64;
            for (arg, recursive) in ctor.args.iter().zip(&ctor.recursive) {
                if *recursive {
                    return None;
                }
                ways = ways.checked_mul(self.count(&arg.subst(&types))?)?;
            }
            total = total.checked_add(ways)?;
        }
        (total <= MAX_VALUES).then_some(total)
    }

    /// A quantifier over a finite type becomes one statement for each
    /// constructor, and those are evaluated in turn.
    fn quantifier(&self, t: &Term, pred: &Term, all: bool) -> Option<Thm> {
        let (domain, _) = pred.ty().as_fun()?;
        self.count(domain)?;
        let Type::Con(name, args) = domain else {
            return None;
        };
        let datatype = self.datatype(name)?;
        let (for_all, exists) = datatype.cases.as_ref()?;
        let types: TypeSubst = datatype
            .info
            .params
            .iter()
            .cloned()
            .zip(args.iter().cloned())
            .collect();
        let rule = inst_type(if all { for_all } else { exists }, &types);
        let rule = forall_elim(&rule, pred).ok()?;
        debug_assert!(rule.concl().dest_eq().is_some_and(|(l, _)| l == t));
        // The rule applies `pred` to each constructor; nothing else in
        // it needs reducing.
        let instances = beta_norm_conv(&rhs(&rule)).ok()?;
        self.then(trans(&rule, &instances).ok()?)
    }
}

/// `|- p` from `|- p = True`.
pub fn proof_of(thm: &Thm) -> Result<Thm> {
    eq_mp(&hol_kernel::sym(thm)?, &hol_kernel::true_intro())
}
