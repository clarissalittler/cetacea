//! `auto`: the steps a reader would call routine.
//!
//! The tactic searches for a proof the way a person finishes one off. It
//! takes the hypotheses apart, substitutes equals for equals, uses each
//! `forall` and `->` on the facts at hand, splits cases, and works back
//! from the goal through hypotheses that conclude it. It looks inside
//! definitions when it needs to. The search is bounded, so it gives up
//! on anything deep, and it never guesses an induction.
//!
//! Lemmas given in brackets take part like hypotheses, except that
//! equations and biconditionals among them become simplification rules.
//! Reasoning is constructive throughout. Every step is a kernel rule.

use std::cell::{Cell, RefCell};
use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};

use hol_elab::{Env, SymbolKind};
use hol_kernel::{
    and_intro, and_left, and_right, assume, beta_norm, eq_mp, exists_elim, exists_intro,
    false_elim, forall_elim, forall_intro, iff_intro, iff_left, iff_right, imp_elim, imp_intro,
    inst_type, or_elim, or_left, or_right, refl, sym, trans, true_intro, Name, Result, Term,
    TermView, Thm, Type, TypeSubst,
};

use crate::arith::Arith;
use crate::conv::{head_unfold, normalize, rewrite_children, rewrite_root, rhs, Rules};
use crate::eval::is_ground;
use crate::num::{both, under};
use crate::unify::{is_meta_name, Subst};

/// How many goals one run may look at.
const MAX_STEPS: u32 = 2_500;

/// How many facts may be on hand at once.
const MAX_FACTS: usize = 400;

/// How many witnesses facts of the form `exists` may contribute on one
/// branch, and how many times a branch may split.
const MAX_OPENED: u32 = 24;
const MAX_SPLITS: u32 = 7;

/// One attempt at the whole goal.
struct Round {
    /// Whether to look inside the definitions that facts are stated with.
    opening: bool,
    /// Whether to draw every conclusion the facts allow, or only work
    /// back from the goal.
    forward: bool,
    /// How many times to choose between alternatives on the way down.
    depth: u32,
}

const fn round(opening: bool, forward: bool, depth: u32) -> Round {
    Round {
        opening,
        forward,
        depth,
    }
}

/// How many goals a round that only works backward may look at. Most
/// goals fall to such a round, and it costs little.
const MAX_BACKWARD_STEPS: u32 = 150;

/// The rounds of the search, cheapest first.
const ROUNDS: [Round; 9] = [
    round(false, false, 2),
    round(false, true, 1),
    round(false, true, 2),
    round(false, true, 3),
    round(true, false, 2),
    round(true, true, 1),
    round(true, true, 2),
    round(true, true, 3),
    round(true, true, 4),
];

/// A statement of the form `forall xs, A -> ... -> C`, ready to be used.
#[derive(Clone)]
struct Clause {
    thm: Thm,
    /// Its type variables are parameters, to be chosen anew at each use.
    schematic: bool,
}

#[derive(Clone, Default)]
struct Ctx {
    /// Every fact on hand, as stated and as simplified.
    known: HashMap<Term, Thm>,
    order: Vec<Term>,
    clauses: Vec<Clause>,
    splits: Vec<Thm>,
    opens: VecDeque<Thm>,
    equations: VecDeque<Thm>,
    /// Equations already used everywhere, except those that got rid of a
    /// variable. New facts and goals are rewritten with them.
    applied: Vec<Thm>,
    absurd: Option<Thm>,
    opened: u32,
    split: u32,
    /// How much of `order` and `clauses` forward chaining has seen.
    chained: (usize, usize),
    vars: Vec<Term>,
}

pub struct Auto<'a> {
    rules: Rules,
    subst: Subst,
    env: &'a Env,
    arith: Option<Arith<'a>>,
    /// Whether facts are taken out of their definitions.
    opening: Cell<bool>,
    forward: Cell<bool>,
    max_steps: Cell<u32>,
    steps: Cell<u32>,
    /// What [`Auto::expose`] has worked out so far.
    exposed: RefCell<HashMap<Term, Option<Thm>>>,
    fresh: Cell<u32>,
    /// `|- forall p, (fst(p), snd(p)) = p`, where there are pairs.
    whole: Option<Thm>,
}

/// A clause opened up: its parts, over fresh metavariables.
struct Opened {
    /// `|- A -> ... -> C`, possibly with more quantifiers inside.
    metas: Vec<Term>,
    premises: Vec<Term>,
    conclusion: Term,
}

fn has_meta(t: &Term) -> bool {
    t.free_var_names().iter().any(is_meta_name)
}

fn is_number(ty: &Type) -> bool {
    matches!(ty, Type::Con(name, _) if matches!(name.as_str(), "Nat" | "Int" | "Real"))
}

impl<'a> Auto<'a> {
    pub fn new(env: &'a Env, subst: &'a Subst, rules: &'a Rules) -> Auto<'a> {
        Auto {
            rules: rules.clone(),
            subst: subst.clone(),
            env,
            // Where arithmetic is by hand, this does none of it.
            arith: if env.computes_by_hand() {
                None
            } else {
                Arith::new(env, subst, rules)
            },
            opening: Cell::new(false),
            forward: Cell::new(false),
            max_steps: Cell::new(MAX_STEPS),
            steps: Cell::new(0),
            exposed: RefCell::default(),
            fresh: Cell::new(0),
            whole: None,
        }
    }

    fn new_var(&self, ty: &Type) -> Term {
        self.fresh.set(self.fresh.get() + 1);
        Term::free(format!("_a{}", self.fresh.get()), ty.clone())
    }

    /// Proves `goal` from `given`. `lemmas` may have metavariables, which
    /// stand for parameters.
    pub fn prove(
        &mut self,
        vars: &[Term],
        given: &[Thm],
        lemmas: &[Thm],
        goal: &Term,
    ) -> Result<Option<Thm>> {
        self.whole = pair_of_parts(self.env)?;
        if let Some(whole) = &self.whole {
            let mut vars = BTreeSet::new();
            whole.concl().type_vars(&mut vars);
            let map: TypeSubst = vars
                .into_iter()
                .map(|v| (v.clone(), Type::var(format!("?{v}").as_str())))
                .collect();
            self.add_rule(&inst_type(whole, &map));
        }
        let mut parameters = Vec::new();
        let mut plain = Vec::new();
        for lemma in lemmas {
            let closed = self.close(lemma)?;
            if closed.concl().type_metas() {
                let mut core = closed.concl().clone();
                while let Some(pred) = core.dest_forall() {
                    let TermView::Lam(_, ty, _) = pred.view() else {
                        break;
                    };
                    core = pred.beta_apply(&self.new_var(ty))?;
                }
                if core.dest_eq().is_some() {
                    self.add_rule(&closed);
                    continue;
                }
                parameters.push(Clause {
                    thm: closed,
                    schematic: true,
                });
                continue;
            }
            if self.add_rule(&closed) {
                continue;
            }
            plain.push(closed);
        }
        plain.extend(given.iter().cloned());
        let mut bases: [Option<Ctx>; 2] = [None, None];
        let mut exhausted = [false; 2];
        for Round {
            opening,
            forward,
            depth,
        } in ROUNDS
        {
            if exhausted[usize::from(opening)] {
                continue;
            }
            self.opening.set(opening);
            self.forward.set(forward);
            self.max_steps.set(if forward {
                MAX_STEPS
            } else {
                MAX_BACKWARD_STEPS
            });
            self.steps.set(0);
            let base = &mut bases[usize::from(opening)];
            if base.is_none() {
                let mut ctx = Ctx {
                    vars: vars.to_vec(),
                    clauses: parameters.clone(),
                    ..Ctx::default()
                };
                for thm in &plain {
                    self.learn(&mut ctx, thm.clone())?;
                }
                for var in vars {
                    self.take_apart(&mut ctx, var)?;
                }
                *base = Some(ctx);
            }
            let base = base.clone().expect("set above");
            if let Some(thm) = self.search(base, goal, depth)? {
                return Ok(Some(thm));
            }
            exhausted[usize::from(opening)] = forward && self.steps.get() >= MAX_STEPS;
        }
        Ok(None)
    }

    /// Quantifies over the metavariables of a lemma.
    fn close(&self, lemma: &Thm) -> Result<Thm> {
        let mut thm = lemma.clone();
        for (name, ty) in lemma.concl().free_vars().into_iter().rev() {
            if is_meta_name(&name) {
                thm = forall_intro(&Term::free(name, ty), &thm)?;
            }
        }
        Ok(thm)
    }

    /// Takes an equation or biconditional as a simplification rule.
    fn add_rule(&mut self, thm: &Thm) -> bool {
        let mut subst = std::mem::take(&mut self.subst);
        let thm = Auto::renew_types(thm, &mut subst);
        let rule = crate::conv::Rule::from_thm(&mut subst, &thm, "auto", false);
        self.subst = subst;
        match rule {
            Some(rule) if !matches!(rule.lhs.view(), TermView::Free(..)) => {
                self.rules.push(rule);
                true
            }
            _ => false,
        }
    }

    /// The lemma with its type parameters chosen anew.
    fn renew_types(thm: &Thm, subst: &mut Subst) -> Thm {
        let mut vars = BTreeSet::new();
        thm.concl().type_vars(&mut vars);
        let map: TypeSubst = vars
            .into_iter()
            .filter(hol_elab::is_meta)
            .map(|v| (v, subst.fresh_type_meta()))
            .collect();
        inst_type(thm, &map)
    }

    // ---- facts ----

    /// One step towards a connective at the head of `t`: `|- t = t'`.
    fn expose(&self, t: &Term) -> Result<Option<Thm>> {
        if let Some(known) = self.exposed.borrow().get(t) {
            return Ok(known.clone());
        }
        let found = self.expose_anew(t)?;
        self.exposed.borrow_mut().insert(t.clone(), found.clone());
        Ok(found)
    }

    fn expose_anew(&self, t: &Term) -> Result<Option<Thm>> {
        let conv = head_unfold(&self.subst, &self.rules, t)?;
        if rhs(&conv) != *t {
            return Ok(Some(conv));
        }
        if let Some(step) = rewrite_root(&self.subst, &self.rules, t) {
            return Ok(Some(step));
        }
        let (conv, changed) = match normalize(&self.subst, &self.rules, t) {
            Ok(done) => done,
            Err(_) => return Ok(None),
        };
        Ok((changed && rhs(&conv) != *t).then_some(conv))
    }

    /// Whether `p` is stated with a definition, such as `Finite(S)`.
    /// `subset` is transparent enough to read through.
    fn is_defined(&self, p: &Term) -> bool {
        p.strip_app()
            .0
            .as_const()
            .is_some_and(|(name, _)| name.as_str() != "subset" && self.rules.is_def_constant(name))
    }

    /// A variable that stands for a pair is the pair of its parts. The
    /// same goes for any type with one way to build it.
    fn take_apart(&self, ctx: &mut Ctx, var: &Term) -> Result<()> {
        let Type::Con(name, args) = var.ty() else {
            return Ok(());
        };
        if name.as_str() != "Prod" && !self.opening.get() {
            return Ok(());
        }
        let Some(info) = self.env.theory().datatype(name.as_str()) else {
            return Ok(());
        };
        let [ctor] = info.ctors.as_slice() else {
            return Ok(());
        };
        if ctor.args.is_empty() || ctor.recursive.contains(&true) {
            return Ok(());
        }
        let map: TypeSubst = info
            .params
            .iter()
            .cloned()
            .zip(args.iter().cloned())
            .collect();
        let parts = forall_elim(&inst_type(&info.cases, &map), var)?;
        self.learn(ctx, parts)
    }

    fn learn(&self, ctx: &mut Ctx, thm: Thm) -> Result<()> {
        let mut queue = VecDeque::from([thm]);
        while let Some(thm) = queue.pop_front() {
            if ctx.absurd.is_some() || ctx.order.len() > MAX_FACTS {
                return Ok(());
            }
            let thm = match Auto::rewrite_applied(ctx, thm.concl())? {
                Some(conv) => eq_mp(&conv, &thm)?,
                None => thm,
            };
            let p = thm.concl().clone();
            if p.is_true() || ctx.known.contains_key(&p) {
                continue;
            }
            if p.is_false() {
                ctx.absurd = Some(thm);
                return Ok(());
            }
            ctx.known.insert(p.clone(), thm.clone());
            ctx.order.push(p.clone());
            if p.dest_and().is_some() {
                queue.push_back(and_left(&thm)?);
                queue.push_back(and_right(&thm)?);
            } else if p.dest_iff().is_some() {
                queue.push_back(iff_left(&thm)?);
                queue.push_back(iff_right(&thm)?);
            } else if p.dest_or().is_some() {
                ctx.splits.push(thm);
            } else if p.dest_exists().is_some() {
                ctx.opens.push_back(thm);
            } else if p.dest_imp().is_some() || p.dest_forall().is_some() {
                if let Some((there, back)) = self.halves(&thm)? {
                    queue.push_back(there);
                    queue.push_back(back);
                    continue;
                }
                ctx.clauses.push(Clause {
                    thm,
                    schematic: false,
                });
            } else if let Some((a, b)) = p.dest_eq() {
                if a == b {
                    continue;
                }
                match self.expose(&p)? {
                    Some(conv) => queue.push_back(eq_mp(&conv, &thm)?),
                    None => ctx.equations.push_back(thm),
                }
            } else if self.opening.get() || !self.is_defined(&p) {
                if let Some(conv) = self.expose(&p)? {
                    queue.push_back(eq_mp(&conv, &thm)?);
                }
            }
        }
        Ok(())
    }

    /// `forall x, P(x) -> Q(x)` and its converse from `forall x, P(x) <->
    /// Q(x)`, under any quantifiers and premises.
    fn halves(&self, thm: &Thm) -> Result<Option<(Thm, Thm)>> {
        enum Layer {
            Var(Term),
            Premise(Term),
        }
        let mut layers = Vec::new();
        let mut core = thm.clone();
        loop {
            let p = core.concl().clone();
            if let Some(pred) = p.dest_forall() {
                let TermView::Lam(_, ty, _) = pred.view() else {
                    return Ok(None);
                };
                let var = self.new_var(ty);
                core = forall_elim(&core, &var)?;
                layers.push(Layer::Var(var));
            } else if let Some((a, _)) = p.dest_imp() {
                core = imp_elim(&core, &assume(a)?)?;
                layers.push(Layer::Premise(a.clone()));
            } else {
                break;
            }
        }
        if core.concl().dest_iff().is_none() {
            return Ok(None);
        }
        let wrap = |thm: Thm| {
            layers.iter().rev().try_fold(thm, |thm, layer| match layer {
                Layer::Var(x) => forall_intro(x, &thm),
                Layer::Premise(p) => imp_intro(p, &thm),
            })
        };
        Ok(Some((wrap(iff_left(&core)?)?, wrap(iff_right(&core)?)?)))
    }

    /// Turns `|- a = b` so that using it left to right makes progress.
    fn orient(&self, thm: &Thm) -> Result<Option<Thm>> {
        let Some((a, b)) = thm.concl().dest_eq() else {
            return Ok(None);
        };
        let replaceable = |x: &Term, by: &Term| x.as_free().is_some() && !by.contains_var(x);
        if replaceable(a, b) {
            return Ok(Some(thm.clone()));
        }
        if replaceable(b, a) {
            return sym(thm).map(Some);
        }
        fn size(t: &Term) -> usize {
            match t.view() {
                TermView::App(f, x) => size(f) + size(x),
                TermView::Lam(_, _, body) => 1 + size(body),
                _ => 1,
            }
        }
        // Towards constructors, so that the equation says what `f(e)` is.
        let built = |t: &Term| {
            t.strip_app().0.as_const().is_some_and(|(name, _)| {
                self.env
                    .constant_by_exact_name(name)
                    .is_some_and(|info| info.kind == SymbolKind::Ctor)
            })
        };
        let (ka, kb) = ((!built(a), size(a)), (!built(b), size(b)));
        let circular = |x: &Term, by: &Term| occurs(x, by);
        if (ka, a) > (kb, b) {
            if circular(a, b) {
                return Ok(None);
            }
            Ok(Some(thm.clone()))
        } else if a != b && !circular(b, a) {
            sym(thm).map(Some)
        } else {
            Ok(None)
        }
    }

    /// `|- t = t'` with every `a` replaced by `b`, given `|- a = b`.
    fn replace(eq: &Thm, a: &Term, t: &Term) -> Result<Option<Thm>> {
        if t == a {
            return Ok(Some(eq.clone()));
        }
        rewrite_children(t, |child| Auto::replace(eq, a, child))
    }

    /// `|- t = t'` by the equations used so far.
    fn rewrite_applied(ctx: &Ctx, t: &Term) -> Result<Option<Thm>> {
        let mut done: Option<Thm> = None;
        for eq in &ctx.applied {
            let (a, _) = eq.concl().dest_eq().expect("equation");
            let current = done.as_ref().map(rhs).unwrap_or_else(|| t.clone());
            if current == *eq.concl() {
                continue;
            }
            if let Some(step) = Auto::replace(eq, a, &current)? {
                done = Some(match done {
                    Some(so_far) => trans(&so_far, &step)?,
                    None => step,
                });
            }
        }
        Ok(done)
    }

    /// The context after using one equation everywhere, with the equation
    /// itself kept only if it is still needed.
    fn substitute(&self, ctx: &Ctx, eq: &Thm) -> Result<Ctx> {
        let (a, _) = eq.concl().dest_eq().expect("equation");
        let mut applied = Vec::new();
        for old in &ctx.applied {
            applied.push(match Auto::replace(eq, a, old.concl())? {
                Some(conv) => eq_mp(&conv, old)?,
                None => old.clone(),
            });
        }
        applied.retain(|t| t.concl().dest_eq().is_some_and(|(a, b)| a != b));
        let mut next = Ctx {
            opened: ctx.opened,
            split: ctx.split,
            applied,
            vars: ctx.vars.iter().filter(|v| *v != a).cloned().collect(),
            clauses: ctx
                .clauses
                .iter()
                .filter(|c| c.schematic)
                .cloned()
                .collect(),
            ..Ctx::default()
        };
        if a.as_free().is_none() {
            next.known.insert(eq.concl().clone(), eq.clone());
            next.order.push(eq.concl().clone());
            next.applied.push(eq.clone());
        }
        // Only the facts that are not mere consequences need moving, but
        // telling them apart costs more than redoing the work.
        for p in &ctx.order {
            let thm = &ctx.known[p];
            let moved = match Auto::replace(eq, a, p)? {
                Some(conv) => beta_norm(&eq_mp(&conv, thm)?)?,
                None => thm.clone(),
            };
            if moved.concl() == eq.concl() {
                continue;
            }
            // An opened `exists` or a split must not be opened again.
            let spent = (p.dest_exists().is_some() && !ctx.opens.iter().any(|t| t.concl() == p))
                || (p.dest_or().is_some() && !ctx.splits.iter().any(|t| t.concl() == p))
                || next.applied.iter().any(|t| t.concl() == moved.concl());
            if spent {
                next.known.insert(moved.concl().clone(), moved.clone());
                next.order.push(moved.concl().clone());
                continue;
            }
            self.learn(&mut next, moved)?;
        }
        Ok(next)
    }

    fn is_pair(&self, t: &Term) -> bool {
        self.whole.is_some()
            && matches!(t.strip_app().0.as_const(), Some((name, _)) if name.as_str() == "pair")
    }

    /// `|- t = (x, y)` with the constructor, `x` and `y`, for a `t` whose
    /// type is that of pairs.
    #[allow(clippy::type_complexity)]
    fn parts_of(&self, t: &Term) -> Result<Option<(Thm, (Term, Term, Term))>> {
        let (Some(whole), Type::Con(name, args)) = (&self.whole, t.ty()) else {
            return Ok(None);
        };
        if name.as_str() != "Prod" {
            return Ok(None);
        }
        let conv = if self.is_pair(t) {
            refl(t)?
        } else {
            let Some(info) = self.env.theory().datatype("Prod") else {
                return Ok(None);
            };
            let map: TypeSubst = info
                .params
                .iter()
                .cloned()
                .zip(args.iter().cloned())
                .collect();
            sym(&forall_elim(&inst_type(whole, &map), t)?)?
        };
        let made = rhs(&conv);
        let (pair, sides) = made.strip_app();
        let [x, y] = sides.as_slice() else {
            return Ok(None);
        };
        Ok(Some((
            conv.clone(),
            (pair.clone(), (*x).clone(), (*y).clone()),
        )))
    }

    // ---- searching ----

    fn search(&self, mut ctx: Ctx, goal: &Term, depth: u32) -> Result<Option<Thm>> {
        self.steps.set(self.steps.get() + 1);
        if self.steps.get() >= self.max_steps.get() {
            return Ok(None);
        }
        if let Some(thm) = &ctx.absurd {
            return false_elim(thm, goal).map(Some);
        }
        if let Some(thm) = ctx.known.get(goal) {
            return Ok(Some(thm.clone()));
        }
        if goal.is_true() {
            return Ok(Some(true_intro()));
        }
        if let Some((a, b)) = goal.dest_eq() {
            if a == b {
                return refl(a).map(Some);
            }
        }
        if let Some(conv) = Auto::rewrite_applied(&ctx, goal)? {
            let inner = self.search(ctx, &rhs(&conv), depth)?;
            return inner.map(|thm| eq_mp(&sym(&conv)?, &thm)).transpose();
        }
        while let Some(eq) = ctx.equations.pop_front() {
            let Some(eq) = self.orient(&eq)? else {
                continue;
            };
            let (a, _) = eq.concl().dest_eq().expect("equation");
            let next = self.substitute(&ctx, &eq)?;
            // `goal = goal'`.
            let conv = Auto::replace(&eq, a, goal)?;
            let Some(conv) = conv else {
                return self.search(next, goal, depth);
            };
            let inner = self.search(next, &rhs(&conv), depth)?;
            return inner.map(|thm| eq_mp(&sym(&conv)?, &thm)).transpose();
        }
        if let Some(ex) = ctx.opens.pop_front() {
            if ctx.opened >= MAX_OPENED {
                return self.search(ctx, goal, depth);
            }
            ctx.opened += 1;
            let pred = ex.concl().dest_exists().expect("exists");
            let TermView::Lam(_, ty, _) = pred.view() else {
                return self.search(ctx, goal, depth);
            };
            let var = self.new_var(ty);
            let body = pred.beta_apply(&var)?;
            ctx.vars.push(var.clone());
            self.take_apart(&mut ctx, &var)?;
            self.learn(&mut ctx, assume(&body)?)?;
            let inner = self.search(ctx, goal, depth)?;
            return inner.map(|thm| exists_elim(&ex, &var, &thm)).transpose();
        }
        // Nothing unknown is left: work it out.
        if self.arith.is_some() && is_ground(goal) {
            if let Some(conv) = self.rules.evaluator.as_ref().and_then(|e| e.evaluate(goal)) {
                if rhs(&conv).is_true() {
                    return eq_mp(&sym(&conv)?, &true_intro()).map(Some);
                }
            }
        }
        // Goals that can only be proved one way.
        if let Some((p, q)) = goal.dest_and() {
            let Some(left) = self.search(ctx.clone(), p, depth)? else {
                return Ok(None);
            };
            let Some(right) = self.search(ctx, q, depth)? else {
                return Ok(None);
            };
            return and_intro(&left, &right).map(Some);
        }
        if let Some((p, q)) = goal.dest_iff() {
            let Some(there) = self.search(ctx.clone(), &Term::imp(p, q)?, depth)? else {
                return Ok(None);
            };
            let Some(back) = self.search(ctx, &Term::imp(q, p)?, depth)? else {
                return Ok(None);
            };
            return iff_intro(&there, &back).map(Some);
        }
        if let Some((a, b)) = goal.dest_eq() {
            // A pair equals `(x, y)` when its parts are `x` and `y`.
            if self.is_pair(a) != self.is_pair(b) {
                if let (Some(left), Some(right)) = (self.parts_of(a)?, self.parts_of(b)?) {
                    let ((pair, x1, y1), (_, x2, y2)) = (left.1, right.1);
                    let Some(first) = self.search(ctx.clone(), &Term::eq(&x1, &x2)?, depth)? else {
                        return Ok(None);
                    };
                    let Some(second) = self.search(ctx, &Term::eq(&y1, &y2)?, depth)? else {
                        return Ok(None);
                    };
                    let middle = both(&pair, &first, &second)?;
                    return trans(&left.0, &trans(&middle, &sym(&right.0)?)?).map(Some);
                }
            }
        }
        if let Some((p, q)) = goal.dest_imp() {
            self.learn(&mut ctx, assume(p)?)?;
            let inner = self.search(ctx, q, depth)?;
            return inner.map(|thm| imp_intro(p, &thm)).transpose();
        }
        if let Some(pred) = goal.dest_forall() {
            if let TermView::Lam(_, ty, _) = pred.view() {
                let var = self.new_var(ty);
                let body = pred.beta_apply(&var)?;
                ctx.vars.push(var.clone());
                self.take_apart(&mut ctx, &var)?;
                let inner = self.search(ctx, &body, depth)?;
                return inner.map(|thm| forall_intro(&var, &thm)).transpose();
            }
        }
        if self.forward.get() && self.chain(&mut ctx)? {
            return self.search(ctx, goal, depth);
        }
        // An unfinished goal in a defined form: look inside.
        let compound = goal.dest_or().is_some() || goal.dest_exists().is_some();
        if !compound && !goal.is_false() {
            // Clauses may conclude the goal as it is stated.
            if depth > 0 {
                if let Some(thm) = self.backward(&ctx, goal, depth)? {
                    return Ok(Some(thm));
                }
            }
            if let Some(conv) = self.expose(goal)? {
                let inner = self.search(ctx, &rhs(&conv), depth)?;
                return inner.map(|thm| eq_mp(&sym(&conv)?, &thm)).transpose();
            }
        }
        if let Some(position) = self.next_split(&ctx) {
            if ctx.split < MAX_SPLITS {
                let either = ctx.splits.remove(position);
                ctx.split += 1;
                let (p, q) = either.concl().dest_or().expect("disjunction");
                let mut branches = Vec::new();
                for side in [p, q] {
                    let mut inner = ctx.clone();
                    self.learn(&mut inner, assume(side)?)?;
                    let Some(thm) = self.search(inner, goal, depth)? else {
                        return Ok(None);
                    };
                    if !thm.hyps().contains(side) {
                        return Ok(Some(thm));
                    }
                    branches.push(thm);
                }
                return or_elim(&either, &branches[0], &branches[1]).map(Some);
            }
        }
        if let Some((a, _)) = goal.dest_eq() {
            if is_number(a.ty()) {
                return self.by_arithmetic(&ctx, goal);
            }
        } else if goal
            .strip_app()
            .1
            .first()
            .is_some_and(|a| is_number(a.ty()) && !compound)
        {
            if let Some(thm) = self.by_arithmetic(&ctx, goal)? {
                return Ok(Some(thm));
            }
        }
        if depth == 0 {
            return Ok(None);
        }
        if let Some((p, q)) = goal.dest_or() {
            if let Some(left) = self.search(ctx.clone(), p, depth)? {
                return or_left(&left, q).map(Some);
            }
            if let Some(right) = self.search(ctx.clone(), q, depth)? {
                return or_right(p, &right).map(Some);
            }
        }
        if goal.dest_exists().is_some() {
            if let Some(thm) = self.witness(&ctx, goal, depth)? {
                return Ok(Some(thm));
            }
        }
        if compound {
            if let Some(thm) = self.backward(&ctx, goal, depth)? {
                return Ok(Some(thm));
            }
        }
        self.refute(&ctx, goal, depth)
    }

    fn by_arithmetic(&self, ctx: &Ctx, goal: &Term) -> Result<Option<Thm>> {
        let Some(arith) = &self.arith else {
            return Ok(None);
        };
        let given: Vec<Thm> = ctx
            .order
            .iter()
            .filter(|p| {
                p.dest_not()
                    .unwrap_or(p)
                    .strip_app()
                    .1
                    .first()
                    .is_some_and(|a| is_number(a.ty()))
            })
            .map(|p| ctx.known[p].clone())
            .collect();
        arith.prove(&given, goal)
    }

    /// The next disjunction worth splitting: one with neither side known.
    fn next_split(&self, ctx: &Ctx) -> Option<usize> {
        ctx.splits.iter().position(|thm| {
            thm.concl()
                .dest_or()
                .is_some_and(|(p, q)| !ctx.known.contains_key(p) && !ctx.known.contains_key(q))
        })
    }

    /// Opens a clause over fresh metavariables.
    fn open(&self, clause: &Clause, subst: &mut Subst) -> Result<(Thm, Opened)> {
        let mut thm = clause.thm.clone();
        if clause.schematic {
            thm = Auto::renew_types(&thm, subst);
        }
        let whole = thm.clone();
        let mut metas = Vec::new();
        let mut premises = Vec::new();
        let mut rest = thm.concl().clone();
        loop {
            if let Some(pred) = rest.dest_forall() {
                let TermView::Lam(hint, ty, _) = pred.view() else {
                    break;
                };
                let meta = subst.fresh_meta(hint.as_str(), ty.clone());
                rest = pred.beta_apply(&meta)?;
                metas.push(meta);
            } else if let Some((p, q)) = rest.dest_imp() {
                premises.push(p.clone());
                rest = q.clone();
            } else {
                break;
            }
        }
        Ok((
            whole,
            Opened {
                metas,
                premises,
                conclusion: rest,
            },
        ))
    }

    /// Applies an opened clause to solved metavariables and proofs of its
    /// premises.
    fn close_up(&self, thm: &Thm, opened: &Opened, subst: &Subst, proofs: &[Thm]) -> Result<Thm> {
        let mut thm = subst.apply_thm(thm)?;
        let mut metas = opened.metas.iter();
        let mut proofs = proofs.iter();
        loop {
            if thm.concl().dest_forall().is_some() {
                let Some(meta) = metas.next() else { break };
                thm = forall_elim(&thm, &subst.apply(meta))?;
            } else if thm.concl().dest_imp().is_some() {
                let Some(proof) = proofs.next() else { break };
                thm = imp_elim(&thm, proof)?;
            } else {
                break;
            }
        }
        Ok(thm)
    }

    /// Facts that match `pattern`, with the substitution each needs.
    fn matches(&self, ctx: &Ctx, pattern: &Term, subst: &Subst) -> Vec<(Subst, Term)> {
        let pattern = subst.apply(pattern);
        let head = pattern.strip_app().0.clone();
        let mut forms = vec![pattern.clone()];
        if let Ok(Some(conv)) = self.expose(&pattern) {
            forms.push(rhs(&conv));
        }
        let mut out = Vec::new();
        for form in &forms {
            let rigid = form.strip_app().0.as_const().is_some() || !is_meta_head(&head);
            for fact in &ctx.order {
                if rigid && fact.strip_app().0 != form.strip_app().0 && !same_name(fact, form) {
                    continue;
                }
                let mut trial = subst.clone();
                if trial.unify(form, fact) {
                    out.push((trial, fact.clone()));
                }
            }
            if !out.is_empty() {
                break;
            }
        }
        out
    }

    /// Proves a ground statement from what is on hand, without searching.
    fn at_hand(&self, ctx: &Ctx, p: &Term, fuel: u32) -> Result<Option<Thm>> {
        if let Some(thm) = ctx.known.get(p) {
            return Ok(Some(thm.clone()));
        }
        if p.is_true() {
            return Ok(Some(true_intro()));
        }
        if let Some((a, b)) = p.dest_eq() {
            if a == b {
                return refl(a).map(Some);
            }
        }
        if let Some((a, b)) = p.dest_and() {
            let (Some(x), Some(y)) = (self.at_hand(ctx, a, fuel)?, self.at_hand(ctx, b, fuel)?)
            else {
                return Ok(None);
            };
            return and_intro(&x, &y).map(Some);
        }
        if let Some((a, b)) = p.dest_or() {
            if let Some(x) = self.at_hand(ctx, a, fuel)? {
                return or_left(&x, b).map(Some);
            }
            let right = self.at_hand(ctx, b, fuel)?;
            return right.map(|y| or_right(a, &y)).transpose();
        }
        if fuel == 0 || p.dest_forall().is_some() || p.dest_exists().is_some() {
            return Ok(None);
        }
        let Some(conv) = self.expose(p)? else {
            return Ok(None);
        };
        let inner = self.at_hand(ctx, &rhs(&conv), fuel - 1)?;
        inner.map(|thm| eq_mp(&sym(&conv)?, &thm)).transpose()
    }

    /// Uses every clause on every combination of facts its premises
    /// match. True if something new was learned.
    fn chain(&self, ctx: &mut Ctx) -> Result<bool> {
        let seen = ctx.chained;
        let now = (ctx.order.len(), ctx.clauses.len());
        if seen == now {
            return Ok(false);
        }
        ctx.chained = now;
        let recent: HashSet<Term> = ctx.order[seen.0..].iter().cloned().collect();
        let mut found = Vec::new();
        for (index, clause) in ctx.clauses.iter().enumerate() {
            let mut subst = self.subst.clone();
            let (thm, opened) = self.open(clause, &mut subst)?;
            if opened.premises.is_empty() {
                continue;
            }
            let all_new = index >= seen.1;
            // Premises that pin the metavariables down come first.
            let mut partial = vec![(subst, all_new)];
            let mut atoms = Vec::new();
            for p in &opened.premises {
                flatten(p, &mut atoms);
            }
            for atom in &atoms {
                let mut next = Vec::new();
                for (subst, fresh) in &partial {
                    let p = subst.apply(atom);
                    if !has_meta(&p) {
                        // The type may still be open; `at_hand` needs none.
                        if self.at_hand(ctx, &p, 6)?.is_some() {
                            let new = recent.contains(&p) || !ctx.known.contains_key(&p);
                            next.push((subst.clone(), *fresh || new));
                        }
                        continue;
                    }
                    if p.dest_forall().is_some() || p.dest_imp().is_some() {
                        continue;
                    }
                    for (trial, fact) in self.matches(ctx, &p, subst) {
                        next.push((trial, *fresh || recent.contains(&fact)));
                    }
                    if next.len() > 60 {
                        break;
                    }
                }
                partial = next;
                if partial.is_empty() {
                    break;
                }
            }
            for (subst, fresh) in partial {
                if !fresh {
                    continue;
                }
                let conclusion = subst.apply(&opened.conclusion);
                if ctx.known.contains_key(&conclusion) {
                    continue;
                }
                let mut proofs = Vec::new();
                for p in &opened.premises {
                    match self.at_hand(ctx, &subst.apply(p), 6)? {
                        Some(thm) => proofs.push(thm),
                        None => break,
                    }
                }
                if proofs.len() < opened.premises.len() {
                    continue;
                }
                if conclusion.dest_exists().is_some() && !has_meta(&conclusion) {
                    // A witness already on hand makes another one useless,
                    // and could go on producing more for ever.
                    if ctx.opened + 1 >= MAX_OPENED || self.witness(ctx, &conclusion, 1)?.is_some()
                    {
                        continue;
                    }
                }
                if has_meta(&conclusion) {
                    // `A -> forall y, B(y)`: keep the quantifier.
                    let mut half = subst.apply_thm(&thm)?;
                    let mut proofs = proofs.iter();
                    let mut metas = opened.metas.iter();
                    loop {
                        if half.concl().dest_forall().is_some() {
                            let Some(meta) = metas.next() else { break };
                            let value = subst.apply(meta);
                            if has_meta(&value) {
                                break;
                            }
                            half = forall_elim(&half, &value)?;
                        } else if half.concl().dest_imp().is_some() {
                            let Some(proof) = proofs.next() else { break };
                            half = imp_elim(&half, proof)?;
                        } else {
                            break;
                        }
                    }
                    if proofs.next().is_none() && !has_meta(half.concl()) {
                        found.push(half);
                    }
                    continue;
                }
                found.push(self.close_up(&thm, &opened, &subst, &proofs)?);
            }
        }
        let before = ctx.order.len();
        for thm in found {
            self.learn(ctx, thm)?;
        }
        Ok(ctx.order.len() > before || ctx.absurd.is_some())
    }

    /// Clauses whose conclusion is the goal.
    fn backward(&self, ctx: &Ctx, goal: &Term, depth: u32) -> Result<Option<Thm>> {
        for clause in ctx.clauses.iter().rev() {
            let mut subst = self.subst.clone();
            let (thm, opened) = self.open(clause, &mut subst)?;
            if opened.conclusion.is_false() || is_meta_head(opened.conclusion.strip_app().0) {
                continue;
            }
            if let Some(found) = self.use_clause(ctx, &thm, &opened, subst, goal, depth)? {
                return Ok(Some(found));
            }
        }
        Ok(None)
    }

    fn use_clause(
        &self,
        ctx: &Ctx,
        thm: &Thm,
        opened: &Opened,
        subst: Subst,
        goal: &Term,
        depth: u32,
    ) -> Result<Option<Thm>> {
        // The conclusion may be a conjunction with the goal inside.
        let mut parts = vec![(opened.conclusion.clone(), Vec::new())];
        let mut candidates = Vec::new();
        while let Some((part, path)) = parts.pop() {
            if let Some((a, b)) = part.dest_and() {
                for (side, left) in [(a, true), (b, false)] {
                    let mut path = path.clone();
                    path.push(left);
                    parts.push((side.clone(), path));
                }
            }
            candidates.push((part, path));
        }
        for (part, path) in candidates {
            let mut trial = subst.clone();
            let mut conv = None;
            if !trial.unify(&part, goal) {
                trial = subst.clone();
                let Ok(Some(step)) = self.expose(&part) else {
                    continue;
                };
                if !trial.unify(&rhs(&step), goal) {
                    continue;
                }
                conv = Some(step);
            }
            let Some((solved, proofs)) = self.solve(ctx, &opened.premises, trial, depth - 1)?
            else {
                continue;
            };
            let mut found = self.close_up(thm, opened, &solved, &proofs)?;
            for left in &path {
                found = if *left {
                    and_left(&found)?
                } else {
                    and_right(&found)?
                };
            }
            if let Some(step) = conv {
                found = eq_mp(&solved.apply_thm(&step)?, &found)?;
            }
            if found.concl() == goal {
                return Ok(Some(found));
            }
        }
        Ok(None)
    }

    /// Proves statements that share metavariables, finding their values.
    fn solve(
        &self,
        ctx: &Ctx,
        goals: &[Term],
        subst: Subst,
        depth: u32,
    ) -> Result<Option<(Subst, Vec<Thm>)>> {
        self.steps.set(self.steps.get() + 1);
        if self.steps.get() >= self.max_steps.get() {
            return Ok(None);
        }
        let goals: Vec<Term> = goals.iter().map(|g| subst.apply(g)).collect();
        if goals.is_empty() {
            return Ok(Some((subst, vec![])));
        }
        // Ground statements first, so that a wrong guess fails early.
        if let Some(i) = goals.iter().position(|g| !has_meta(g)) {
            let Some(thm) = self.search(ctx.clone(), &goals[i], depth)? else {
                return Ok(None);
            };
            let mut rest = goals.clone();
            rest.remove(i);
            let Some((subst, mut proofs)) = self.solve(ctx, &rest, subst, depth)? else {
                return Ok(None);
            };
            proofs.insert(i, thm);
            return Ok(Some((subst, proofs)));
        }
        let goal = &goals[0];
        let rest = &goals[1..];
        // A conjunction is two statements.
        if let Some((a, b)) = goal.dest_and() {
            let mut parts = vec![a.clone(), b.clone()];
            parts.extend(rest.iter().cloned());
            let Some((subst, mut proofs)) = self.solve(ctx, &parts, subst, depth)? else {
                return Ok(None);
            };
            let left = proofs.remove(0);
            let right = proofs.remove(0);
            proofs.insert(0, and_intro(&left, &right)?);
            return Ok(Some((subst, proofs)));
        }
        if let Some((a, b)) = goal.dest_eq() {
            let mut trial = subst.clone();
            if trial.unify(a, b) {
                let value = trial.apply(a);
                if !has_meta(&value) {
                    if let Some((subst, mut proofs)) = self.solve(ctx, rest, trial, depth)? {
                        proofs.insert(0, refl(&subst.apply(&value))?);
                        return Ok(Some((subst, proofs)));
                    }
                }
            }
        }
        for (trial, fact) in self.matches(ctx, goal, &subst) {
            let instance = trial.apply(goal);
            let thm = if instance == fact {
                ctx.known[&fact].clone()
            } else {
                match self.at_hand(ctx, &instance, 6)? {
                    Some(thm) => thm,
                    None => continue,
                }
            };
            if let Some((subst, mut proofs)) = self.solve(ctx, rest, trial, depth)? {
                proofs.insert(0, thm);
                return Ok(Some((subst, proofs)));
            }
        }
        if depth == 0 {
            return Ok(None);
        }
        // Look inside a statement that no fact matches as it stands.
        if let Some(conv) = self.expose(goal)? {
            let next = rhs(&conv);
            if next.dest_and().is_some() || next.dest_eq().is_some() {
                let mut parts = vec![next];
                parts.extend(rest.iter().cloned());
                if let Some((subst, mut proofs)) = self.solve(ctx, &parts, subst.clone(), depth)? {
                    let conv = subst.apply_thm(&conv)?;
                    proofs[0] = eq_mp(&sym(&conv)?, &proofs[0])?;
                    return Ok(Some((subst, proofs)));
                }
            }
        }
        // Try the variables at hand for the first unknown.
        let unknown = goal
            .free_vars()
            .into_iter()
            .find(|(name, _)| is_meta_name(name));
        if let Some((name, ty)) = unknown {
            let meta = Term::free(name, ty.clone());
            for var in ctx.vars.iter().rev().filter(|v| *v.ty() == ty).take(8) {
                let mut trial = subst.clone();
                if !trial.unify(&meta, var) {
                    continue;
                }
                if let Some(done) = self.solve(ctx, &goals, trial, depth - 1)? {
                    return Ok(Some(done));
                }
            }
        }
        Ok(None)
    }

    fn witness(&self, ctx: &Ctx, goal: &Term, depth: u32) -> Result<Option<Thm>> {
        let mut subst = self.subst.clone();
        let mut layers = Vec::new();
        let mut body = goal.clone();
        while let Some(pred) = body.dest_exists() {
            let TermView::Lam(hint, ty, _) = pred.view() else {
                break;
            };
            let meta = subst.fresh_meta(hint.as_str(), ty.clone());
            let next = pred.beta_apply(&meta)?;
            layers.push((body.clone(), meta));
            body = next;
        }
        let Some((subst, proofs)) = self.solve(ctx, &[body], subst, depth - 1)? else {
            return Ok(None);
        };
        let mut thm = proofs[0].clone();
        for (whole, meta) in layers.iter().rev() {
            let value = subst.apply(meta);
            let whole = subst.apply(whole);
            if has_meta(&value) || has_meta(&whole) {
                return Ok(None);
            }
            thm = exists_intro(&whole, &value, &thm)?;
        }
        Ok(Some(thm))
    }

    /// Looks for a contradiction through a clause that concludes `False`.
    fn refute(&self, ctx: &Ctx, goal: &Term, depth: u32) -> Result<Option<Thm>> {
        for clause in ctx.clauses.iter().rev() {
            let mut subst = self.subst.clone();
            let (thm, opened) = self.open(clause, &mut subst)?;
            if !opened.conclusion.is_false() {
                continue;
            }
            // Assuming what it refutes again would go in circles.
            if opened.premises.iter().any(|p| p == goal) {
                continue;
            }
            let Some((solved, proofs)) = self.solve(ctx, &opened.premises, subst, depth - 1)?
            else {
                continue;
            };
            if opened.metas.iter().any(|m| has_meta(&solved.apply(m))) {
                continue;
            }
            let absurd = self.close_up(&thm, &opened, &solved, &proofs)?;
            return false_elim(&absurd, goal).map(Some);
        }
        Ok(None)
    }
}

/// `|- forall p, (fst(p), snd(p)) = p`.
fn pair_of_parts(env: &Env) -> Result<Option<Thm>> {
    let theory = env.theory();
    let Some(info) = theory.datatype("Prod") else {
        return Ok(None);
    };
    let equation = |name: &str| {
        env.all_equations()
            .find(|(f, _)| f.as_str() == name)
            .map(|(_, thm)| thm.clone())
    };
    let (Some(first), Some(second)) = (equation("fst"), equation("snd")) else {
        return Ok(None);
    };
    let ty = info.generic_type();
    let whole = Term::free("p", ty.clone());
    let parts = forall_elim(&info.cases, &whole)?;
    let Type::Con(_, args) = &ty else {
        return Ok(None);
    };
    let (a, b) = (
        Term::free("a", args[0].clone()),
        Term::free("b", args[1].clone()),
    );
    let outer = parts.concl().dest_exists().expect("a pair has parts");
    let inner = outer.beta_apply(&a)?;
    let body = inner
        .dest_exists()
        .expect("a pair has parts")
        .beta_apply(&b)?;
    // Assume `p = (a, b)`.
    let made = assume(&body)?;
    let mut sides = Vec::new();
    for rule in [&first, &second] {
        let computed = forall_elim(&forall_elim(rule, &a)?, &b)?;
        let f = computed
            .concl()
            .dest_eq()
            .and_then(|(l, _)| l.as_app())
            .expect("an equation for a projection")
            .0
            .clone();
        sides.push(trans(&under(&f, &made)?, &computed)?);
    }
    let pair = rhs(&made).strip_app().0.clone();
    let thm = trans(&both(&pair, &sides[0], &sides[1])?, &sym(&made)?)?;
    let thm = exists_elim(&assume(&inner)?, &b, &thm)?;
    let thm = forall_intro(&whole, &exists_elim(&parts, &a, &thm)?)?;
    Ok(Some(thm))
}

/// Whether `x` is a part of `t`.
fn occurs(x: &Term, t: &Term) -> bool {
    x == t
        || match t.view() {
            TermView::App(f, y) => occurs(x, f) || occurs(x, y),
            TermView::Lam(_, _, body) => occurs(x, body),
            _ => false,
        }
}

fn flatten(p: &Term, out: &mut Vec<Term>) {
    match p.dest_and() {
        Some((a, b)) => {
            flatten(a, out);
            flatten(b, out);
        }
        None => out.push(p.clone()),
    }
}

fn is_meta_head(head: &Term) -> bool {
    head.as_free().is_some_and(|(name, _)| is_meta_name(name))
}

/// Whether two statements start with the same constant, whatever its
/// type arguments.
fn same_name(a: &Term, b: &Term) -> bool {
    let name = |t: &Term| -> Option<Name> { Some(t.strip_app().0.as_const()?.0.clone()) };
    name(a).is_some() && name(a) == name(b)
}

trait TypeMetas {
    fn type_metas(&self) -> bool;
}

impl TypeMetas for Term {
    fn type_metas(&self) -> bool {
        let mut vars = BTreeSet::new();
        self.type_vars(&mut vars);
        vars.iter().any(hol_elab::is_meta)
    }
}
