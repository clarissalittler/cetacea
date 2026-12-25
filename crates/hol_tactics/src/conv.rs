//! Conversions: kernel-checked rewriting, definition unfolding, and
//! normalization.
//!
//! A conversion turns a term `t` into a theorem `|- t = t'`. Rewriting
//! with an equation `∀xs. l = r` matches `l` against a subterm (one-way,
//! binding only the equation's metavariables), instantiates the
//! equation, and stitches the result into the surrounding term with
//! `mk_comb` and `abs`. Every step is a kernel rule, so the simplifier
//! cannot be wrong, only slow.

use std::collections::BTreeSet;
use std::rc::Rc;

use hol_elab::Env;
use hol_kernel::{
    abs, beta_norm_conv, eta, forall_elim, inst_type, mk_comb, refl, sym, trans, Name, Term,
    TermView, Thm, Type, TypeSubst, SET,
};

use crate::eval::{is_ground, Evaluator};
use crate::num::Num;
use crate::unify::{is_meta_name, Subst};

#[derive(Clone, Debug)]
pub struct Rule {
    pub name: String,
    pub lhs: Term,
    /// `|- lhs = rhs`, possibly with hypotheses (for local equations) and
    /// metavariables (for quantified or schematic equations).
    pub thm: Thm,
    /// The two sides differ only in the order of their variables, as in
    /// `a + b = b + a`. The simplifier uses such a rule only when it
    /// makes a term smaller in a fixed order, or it would never stop.
    pub permutes: bool,
}

/// The metavariables of a term, one entry per occurrence, left to right,
/// and the term's shape with every metavariable blanked out.
fn shape(t: &Term, metas: &mut Vec<Name>, out: &mut Vec<Option<Term>>) {
    match t.view() {
        TermView::App(f, x) => {
            out.push(None);
            shape(f, metas, out);
            shape(x, metas, out);
        }
        TermView::Free(name, _) if is_meta_name(name) => {
            metas.push(name.clone());
            out.push(None);
        }
        _ => out.push(Some(t.clone())),
    }
}

fn permutes(lhs: &Term, rhs: &Term) -> bool {
    let (mut left, mut right) = (Vec::new(), Vec::new());
    let (mut left_shape, mut right_shape) = (Vec::new(), Vec::new());
    shape(lhs, &mut left, &mut left_shape);
    shape(rhs, &mut right, &mut right_shape);
    if left == right || left_shape != right_shape {
        return false;
    }
    left.sort();
    right.sort();
    left == right
}

fn size(t: &Term) -> usize {
    match t.as_app() {
        Some((f, x)) => size(f) + size(x),
        None => 1,
    }
}

/// The order that decides when a permuting rule applies: compare the
/// arguments from left to right, smaller terms first.
fn before(a: &Term, b: &Term) -> bool {
    let ((_, left), (_, right)) = (a.strip_app(), b.strip_app());
    for (x, y) in left.iter().zip(&right) {
        if x != y {
            return (size(x), x) < (size(y), y);
        }
    }
    false
}

impl Rule {
    /// Strips leading universal quantifiers with fresh metavariables. The
    /// theorem's type variables are made schematic too when `generic` is
    /// set (definitions and library lemmas), and left rigid otherwise
    /// (local hypotheses).
    pub fn from_thm(subst: &mut Subst, thm: &Thm, name: &str, generic: bool) -> Option<Rule> {
        let mut thm = thm.clone();
        if generic {
            let mut vars = BTreeSet::new();
            thm.concl().type_vars(&mut vars);
            let map: TypeSubst = vars
                .into_iter()
                .filter(|v| !hol_elab::is_meta(v))
                .map(|v| (v, subst.fresh_type_meta()))
                .collect();
            thm = inst_type(&thm, &map);
        }
        while let Some(pred) = thm.concl().dest_forall() {
            let TermView::Lam(binder, ty, _) = pred.view() else {
                break;
            };
            let meta = subst.fresh_meta(binder.as_str(), ty.clone());
            thm = forall_elim(&thm, &meta).ok()?;
        }
        let (lhs, rhs) = thm.concl().dest_eq()?;
        Some(Rule {
            name: name.to_string(),
            permutes: permutes(lhs, rhs),
            lhs: lhs.clone(),
            thm,
        })
    }
}

#[derive(Clone, Debug, Default)]
pub struct Rules {
    pub rules: Vec<Rule>,
    /// Computes with numbers too large to be successor towers. Absent
    /// where arithmetic is done by hand.
    pub numbers: Option<Rc<Num>>,
    /// Evaluates closed terms outright. Absent in the same places.
    pub evaluator: Option<Rc<Evaluator>>,
}

impl Rules {
    /// Every definition, recursive-function equation, and the set
    /// comprehension principle: the rules that define computation.
    ///
    /// When the environment asks for arithmetic by hand, the equations of
    /// recursive functions and the facts about `succ` are left out, so
    /// `refl` closes `0 + n = n` only after the student has rewritten it
    /// to `n = n`.
    pub fn definitional(env: &Env, subst: &mut Subst) -> Rules {
        // Building the rule table derives a few hundred helper theorems;
        // they are setup, not part of the step a recording describes.
        let recursion = !env.computes_by_hand();
        hol_kernel::record::paused(|| Rules::build_definitional(env, subst, recursion))
    }

    /// The definitional rules with recursion included whatever the
    /// environment says: what `decide` and the search for counterexamples
    /// evaluate with.
    pub fn evaluating(env: &Env, subst: &mut Subst) -> Rules {
        hol_kernel::record::paused(|| Rules::build_definitional(env, subst, true))
    }

    fn build_definitional(env: &Env, subst: &mut Subst, recursion: bool) -> Rules {
        let mut rules = Vec::new();
        for def in env.defs() {
            if !env.is_transparent(&def.name) {
                continue;
            }
            if let Some(rule) = Rule::from_thm(subst, &def.equation, def.name.as_str(), true) {
                rules.push(rule);
            }
        }
        // Registered lemmas: schematize their parameters first.
        for info in env.simp_lemmas().filter(|_| recursion) {
            let Ok((thm, _, _)) = crate::unify::schematize(
                subst,
                &info.thm,
                &info.type_params(),
                &info.term_params(),
            ) else {
                continue;
            };
            if let Some(rule) = Rule::from_thm(subst, &thm, info.name.as_str(), true) {
                rules.push(rule);
            }
        }
        for (name, thm) in crate::simp_rules::datatype_rules(env) {
            if !recursion && (name.starts_with("Nat.") || name == "succ.inj") {
                continue;
            }
            if let Some(rule) = Rule::from_thm(subst, &thm, &name, true) {
                rules.push(rule);
            }
        }
        for (function, thm) in env.all_equations() {
            // Projections of a pair are not arithmetic.
            if !recursion && !matches!(function.as_str(), "fst" | "snd") {
                continue;
            }
            if let Some(rule) = Rule::from_thm(subst, thm, "equation", true) {
                rules.push(rule);
            }
        }
        if let Some(thm) = env.theory().theorem(hol_kernel::MEM_SET_OF) {
            if let Some(rule) = Rule::from_thm(subst, thm, "membership", true) {
                rules.push(rule);
            }
        }
        let numbers = recursion.then(|| Num::shared(env)).flatten();
        let evaluator = recursion
            .then(|| Evaluator::new(env).map(Rc::new))
            .flatten();
        Rules {
            rules,
            numbers,
            evaluator,
        }
    }

    /// Only the equation of one definition.
    pub fn for_def(env: &Env, subst: &mut Subst, name: &Name) -> Rules {
        hol_kernel::record::paused(|| Rules::build_for_def(env, subst, name))
    }

    fn build_for_def(env: &Env, subst: &mut Subst, name: &Name) -> Rules {
        let mut rules = Vec::new();
        if let Some(def) = env.def_by_exact_name(name) {
            if let Some(rule) = Rule::from_thm(subst, &def.equation, def.name.as_str(), true) {
                rules.push(rule);
            }
        }
        if let Some(thms) = env.equations(name) {
            for thm in thms {
                if let Some(rule) = Rule::from_thm(subst, thm, name.as_str(), true) {
                    rules.push(rule);
                }
            }
        }
        Rules {
            rules,
            numbers: None,
            evaluator: None,
        }
    }

    /// Adds `x = x <-> True` and the `True`/`False` propositional
    /// simplifications, used for deciding closed statements. They are
    /// kept out of the default `simp` set so that `simp` leaves the
    /// logical structure of a goal alone.
    pub fn with_decision_rules(&mut self, subst: &mut Subst) {
        hol_kernel::record::paused(|| self.add_decision_rules(subst))
    }

    fn add_decision_rules(&mut self, subst: &mut Subst) {
        if let Ok(thm) = crate::simp_rules::reflexivity_rule() {
            if let Some(rule) = Rule::from_thm(subst, &thm, "eq_self", true) {
                self.rules.push(rule);
            }
        }
        crate::simp_rules::PROPOSITIONAL_RULES.with(|rules| {
            for (name, thm) in rules {
                self.rules.push(
                    Rule::from_thm(subst, thm, name, true)
                        .expect("decision rule must be an equation"),
                );
            }
        });
    }

    /// Adds, for every enumeration type, the rules that replace a
    /// quantifier over it by its finitely many instances.
    pub fn with_enumeration_rules(&mut self, env: &Env, subst: &mut Subst) {
        hol_kernel::record::paused(|| {
            if let Ok(thm) = crate::simp_rules::forall_true_rule() {
                if let Some(rule) = Rule::from_thm(subst, &thm, "forall_true", true) {
                    self.rules.push(rule);
                }
            }
            for (name, thm) in crate::simp_rules::enumeration_rules(env) {
                if let Some(rule) = Rule::from_thm(subst, &thm, &name, true) {
                    self.rules.push(rule);
                }
            }
        })
    }

    /// The same rules with the structural recursion equations first, so
    /// that a step-by-step search sees the unfolded shapes the old checker
    /// produced.
    pub fn equations_first(&self) -> Rules {
        let (eqs, rest): (Vec<Rule>, Vec<Rule>) = self
            .rules
            .iter()
            .cloned()
            .partition(|r| r.name == "equation");
        Rules {
            rules: eqs.into_iter().chain(rest).collect(),
            numbers: self.numbers.clone(),
            evaluator: self.evaluator.clone(),
        }
    }

    pub fn push(&mut self, rule: Rule) {
        self.rules.push(rule);
    }

    pub fn is_empty(&self) -> bool {
        self.rules.is_empty()
    }

    /// Definitional rules whose left side is exactly a constant.
    pub fn is_def_constant(&self, name: &Name) -> bool {
        self.rules.iter().any(|r| {
            matches!(r.lhs.as_const(), Some((n, _)) if n == name) && r.lhs.as_app().is_none()
        })
    }
}

/// The constant at the head of an application spine and the number of
/// arguments, when the head is a constant. Two terms whose heads are
/// different constants, or the same constant with different argument
/// counts, cannot unify, which lets `rewrite_root` skip most rules
/// without copying the substitution.
fn rigid_head(t: &Term) -> Option<(&Name, usize)> {
    let (head, args) = t.strip_app();
    head.as_const().map(|(name, _)| (name, args.len()))
}

/// Tries every rule at the root of `t`. Returns `|- t = t'`.
pub(crate) fn rewrite_root(subst: &Subst, rules: &Rules, t: &Term) -> Option<Thm> {
    if let Some(numbers) = &rules.numbers {
        if Num::needs_binary(t) {
            // Nothing else may touch such a term: the successor
            // equations would unroll it one unit at a time.
            return numbers.compute(t);
        }
    }
    let head = rigid_head(t);
    // Computed only if some rule matches: most nodes match none.
    let mut own_metas: Option<BTreeSet<Name>> = None;
    for rule in &rules.rules {
        if let (Some(mine), Some(theirs)) = (head, rigid_head(&rule.lhs)) {
            if mine != theirs {
                continue;
            }
        }
        let mut local = subst.clone();
        if !local.unify(&rule.lhs, t) {
            continue;
        }
        // One-way: the term's own metavariables must stay unsolved.
        let own_metas = own_metas.get_or_insert_with(|| {
            t.free_vars()
                .into_iter()
                .map(|(n, _)| n)
                .filter(is_meta_name)
                .collect()
        });
        if own_metas
            .iter()
            .any(|m| local.is_solved(m) && !subst.is_solved(m))
        {
            continue;
        }
        let Ok(thm) = local.apply_thm(&rule.thm) else {
            continue;
        };
        let Some((lhs, rhs)) = thm.concl().dest_eq() else {
            continue;
        };
        if lhs != t || rhs == t || (rule.permutes && !before(rhs, lhs)) {
            continue;
        }
        if rule.name.ends_with(".inj") {
            if let Some(conv) = crate::simp_rules::tidy_injectivity(rhs) {
                if let Ok(chained) = trans(&thm, &conv) {
                    return Some(chained);
                }
            }
        }
        return Some(thm);
    }
    None
}

/// Lift conversions of immediate subterms through application and abstraction.
/// Both explicit rewriting and normalization use the same kernel rules.
pub(crate) fn rewrite_children(
    t: &Term,
    mut visit: impl FnMut(&Term) -> hol_kernel::Result<Option<Thm>>,
) -> hol_kernel::Result<Option<Thm>> {
    match t.view() {
        TermView::App(f, x) => {
            let cf = visit(f)?;
            let cx = visit(x)?;
            if cf.is_none() && cx.is_none() {
                return Ok(None);
            }
            let cf = match cf {
                Some(c) => c,
                None => refl(f)?,
            };
            let cx = match cx {
                Some(c) => c,
                None => refl(x)?,
            };
            mk_comb(&cf, &cx).map(Some)
        }
        TermView::Lam(..) => {
            let (mut var, body) = t.open_fresh(&BTreeSet::new()).expect("lambda");
            let Some(mut inner) = visit(&body)? else {
                return Ok(None);
            };
            // A hypothesis used below may be about another variable of the
            // same name. Then the bound one needs a different name.
            if inner.hyps().iter().any(|hyp| hyp.contains_var(&var)) {
                let avoid = inner.hyps().iter().flat_map(Term::free_var_names).collect();
                let (renamed, body) = t.open_fresh(&avoid).expect("lambda");
                var = renamed;
                match visit(&body)? {
                    Some(again) => inner = again,
                    None => return Ok(None),
                }
            }
            abs(&var, &inner).map(Some)
        }
        _ => Ok(None),
    }
}

/// `|- t = t'` with every `fun x => f(x)` in `t` written `f`.
pub fn eta_norm_conv(t: &Term) -> hol_kernel::Result<Thm> {
    fn go(t: &Term) -> hol_kernel::Result<Option<Thm>> {
        let inside = rewrite_children(t, go)?;
        let current = inside.as_ref().map(rhs).unwrap_or_else(|| t.clone());
        if !matches!(current.view(), TermView::Lam(..)) {
            return Ok(inside);
        }
        match (inside, eta(&current)) {
            (Some(done), Ok(step)) => trans(&done, &step).map(Some),
            (None, Ok(step)) => Ok(Some(step)),
            (inside, Err(_)) => Ok(inside),
        }
    }
    match go(t)? {
        Some(conv) => Ok(conv),
        None => refl(t),
    }
}

/// Whether `t` is a number still to be worked out, with no unknowns.
fn is_closed_calculation(t: &Term) -> bool {
    matches!(t.ty(), Type::Con(name, _) if matches!(name.as_str(), "Nat" | "Int"))
        && t.strip_app().0.as_const().is_some_and(|(name, _)| {
            !matches!(name.as_str(), "zero" | "succ" | "Int.of" | "Int.negSucc")
        })
        && !hol_elab::num::is_digit(t)
        && is_ground(t)
}

/// One bottom-up pass. Returns `None` when nothing changed.
fn rewrite_pass(subst: &Subst, rules: &Rules, t: &Term) -> hol_kernel::Result<Option<Thm>> {
    if let Some(evaluator) = &rules.evaluator {
        if is_closed_calculation(t) {
            if let Some(value) = evaluator.evaluate_shown(t) {
                return Ok(Some(value));
            }
        }
    }
    let inner = rewrite_children(t, |child| rewrite_pass(subst, rules, child))?;
    let current = match &inner {
        Some(c) => rhs(c),
        None => t.clone(),
    };
    match rewrite_root(subst, rules, &current) {
        Some(root) => Ok(Some(match inner {
            Some(c) => trans(&c, &root)?,
            None => root,
        })),
        None => Ok(inner),
    }
}

pub fn rhs(thm: &Thm) -> Term {
    thm.concl().dest_eq().expect("equation").1.clone()
}

/// Rewrites to a normal form: repeated bottom-up passes with beta
/// normalization between them. Returns `|- t = t'` and whether anything
/// changed.
/// Computation can build terms far deeper than anything a student
/// wrote (`30 * 30` unfolds to a tower of 900 successors), and every
/// traversal of a term is recursive. Past this depth, simplification
/// stops with an ordinary error instead of exhausting the stack.
pub const MAX_COMPUTED_DEPTH: u32 = 600;

/// How many bottom-up rewriting passes a normalization may take. Unary
/// arithmetic needs about one pass per unit of the result, so this is
/// what lets `refl` finish `15 * 15 = 225`; the depth limit above stops
/// runaway growth long before the passes run out.
const MAX_PASSES: usize = 1000;

fn check_depth(t: &Term) -> hol_kernel::Result<()> {
    if t.depth() > MAX_COMPUTED_DEPTH {
        return Err(hol_kernel::KernelError::new(
            "simp",
            "this computation grows too large to check; numbers are built from `succ`, so results in the hundreds are the practical limit",
        ));
    }
    Ok(())
}

pub fn normalize(subst: &Subst, rules: &Rules, t: &Term) -> hol_kernel::Result<(Thm, bool)> {
    let mut acc = beta_norm_conv(t)?;
    let mut changed = rhs(&acc) != *t;
    for _ in 0..MAX_PASSES {
        let current = rhs(&acc);
        check_depth(&current)?;
        let Some(step) = rewrite_pass(subst, rules, &current)? else {
            break;
        };
        let stepped = trans(&acc, &step)?;
        let beta = beta_norm_conv(&rhs(&stepped))?;
        acc = trans(&stepped, &beta)?;
        changed = true;
    }
    check_depth(&rhs(&acc))?;
    Ok((acc, changed))
}

/// Rewrites pass by pass and stops as soon as `stop` holds of the current
/// form, returning `|- t = t'` for that form. `None` when it never holds.
pub fn normalize_until(
    subst: &Subst,
    rules: &Rules,
    t: &Term,
    stop: impl Fn(&Term) -> bool,
) -> hol_kernel::Result<Option<Thm>> {
    let mut acc = beta_norm_conv(t)?;
    for _ in 0..MAX_PASSES {
        let current = rhs(&acc);
        if stop(&current) {
            return Ok(Some(acc));
        }
        check_depth(&current)?;
        let Some(step) = rewrite_pass(subst, rules, &current)? else {
            return Ok(None);
        };
        let stepped = trans(&acc, &step)?;
        let beta = beta_norm_conv(&rhs(&stepped))?;
        acc = trans(&stepped, &beta)?;
    }
    Ok(None)
}

/// The normal form of a term, without the theorem.
pub fn normal_form(subst: &Subst, rules: &Rules, t: &Term) -> Term {
    match normalize(subst, rules, t) {
        Ok((thm, _)) => rhs(&thm),
        Err(_) => t.clone(),
    }
}

/// Unfolds definitions at the head only, until the head is not a defined
/// constant: `Reflexive(R)` becomes `forall x, R(x, x)`, but arguments
/// are left alone. Returns `|- t = t'` (a reflexive equation when
/// nothing unfolds).
pub fn head_unfold(subst: &Subst, rules: &Rules, t: &Term) -> hol_kernel::Result<Thm> {
    let mut acc = refl(t)?;
    for _ in 0..50 {
        let current = rhs(&acc);
        let (head, args) = current.strip_app();
        let Some((name, _)) = head.as_const() else {
            break;
        };
        // `x in S`: unfold the set's head and apply comprehension.
        if name.as_str() == hol_kernel::MEM && args.len() == 2 {
            let set_conv = head_unfold(subst, rules, args[1])?;
            let unfolded_set = rhs(&set_conv);
            let mem_x = current.as_app().expect("application").0.clone();
            let whole = mk_comb(&refl(&mem_x)?, &set_conv)?;
            let candidate = rhs(&whole);
            let Some(root) = rewrite_root(subst, rules, &candidate) else {
                break;
            };
            if unfolded_set == *args[1] && rhs(&root) == candidate {
                break;
            }
            let beta = beta_norm_conv(&rhs(&root))?;
            let step = trans(&trans(&whole, &root)?, &beta)?;
            let step = trans(&step, &read_membership(subst, rules, args[1], &rhs(&step))?)?;
            acc = trans(&acc, &step)?;
            continue;
        }
        if !rules.is_def_constant(name) {
            // A set defined by recursion, at a known constructor.
            let is_set = matches!(current.ty(), Type::Con(name, _) if name.as_str() == SET);
            match rewrite_root(subst, rules, &current).filter(|_| is_set) {
                Some(step) => {
                    acc = trans(&acc, &step)?;
                    continue;
                }
                None => break,
            }
        }
        let Some(head_eq) = rewrite_root(subst, rules, head) else {
            break;
        };
        let mut whole = head_eq;
        for arg in args {
            whole = mk_comb(&whole, &refl(arg)?)?;
        }
        let beta = beta_norm_conv(&rhs(&whole))?;
        let step = trans(&whole, &beta)?;
        acc = trans(&acc, &step)?;
    }
    Ok(acc)
}

/// What `x in set` has just unfolded to, put the way it is read:
/// `(a, b) in prod(A, B)` is `a in A /\ b in B`, not
/// `fst(pair(a, b)) in A /\ ...`, and `x in {a, b}` is `x = a \/ x = b`.
fn read_membership(
    subst: &Subst,
    rules: &Rules,
    set: &Term,
    unfolded: &Term,
) -> hol_kernel::Result<Thm> {
    let (head, args) = set.strip_app();
    if head.is_const_named("prod") {
        let projections = Rules {
            rules: rules
                .rules
                .iter()
                .filter(|rule| {
                    let function = rule.lhs.strip_app().0;
                    function.is_const_named("fst") || function.is_const_named("snd")
                })
                .cloned()
                .collect(),
            numbers: None,
            evaluator: None,
        };
        return Ok(normalize(subst, &projections, unfolded)?.0);
    }
    let is_singleton = |set: &Term| set.strip_app().0.is_const_named("singleton");
    if head.is_const_named("union") && args.first().is_some_and(|set| is_singleton(set)) {
        if let (Some((connective, _)), Some((first, rest))) = (
            unfolded.as_app().and_then(|(f, _)| f.as_app()),
            unfolded.dest_or(),
        ) {
            let side = |t: &Term| match t.dest_mem() {
                Some((_, set)) if is_singleton(set) => head_unfold(subst, rules, t),
                _ => refl(t),
            };
            return mk_comb(&mk_comb(&refl(connective)?, &side(first)?)?, &side(rest)?);
        }
    }
    refl(unfolded)
}

/// `|- t = t'` from `|- t' = t`.
pub fn flip(thm: &Thm) -> hol_kernel::Result<Thm> {
    sym(thm)
}
