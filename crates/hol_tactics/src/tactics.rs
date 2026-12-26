//! The tactic interpreter.
//!
//! Each tactic inspects the current goal, produces subgoals, and hands
//! the proof state a justification built from kernel rules. Structured
//! tactics (`cases ... with`, `have ... := by`) run their blocks on the
//! subgoals they create and insist that each block closes exactly its
//! own goal.

use std::cell::OnceCell;
use std::collections::{BTreeSet, VecDeque};

use hol_elab::{print_term, Diagnostic, Env, Scope, TheoremHeader};
use hol_kernel::{
    and_intro, and_left, and_right, assume, eq_mp, excluded_middle, exists_elim, exists_intro,
    false_elim, forall_elim, forall_intro, iff_intro, iff_left, iff_right, imp_elim, imp_intro,
    or_elim, or_left, or_right, refl, sorry, sym, trans, true_intro, Name, Term, TermView, Thm,
    Type,
};
use hol_syntax::{
    CaseArm, Expr, HaveProof, Ident, Mode, ProofExpr, RewriteDir, SimpTarget, Span, Tactic,
    TacticKind, Tier,
};

use crate::conv::{
    head_unfold, normalize, normalize_until as hol_tactics_normalize_until, rhs, Rule, Rules,
};
use crate::pexpr::ProofCtx;
use crate::proof::{DerivationStep, Goal, Justification, ProofState};
use crate::unify::{Subst, TermNorm};

pub type Result<T> = std::result::Result<T, Diagnostic>;

/// The goals before and after one tactic, for goal display at a cursor.
#[derive(Clone, Debug)]
pub struct StepRecord {
    pub span: Span,
    /// The editor can replace this tactic with a proof of its incoming goal.
    pub placeholder: bool,
    pub before: Vec<Goal>,
    pub after: Vec<Goal>,
}

#[derive(Clone, Debug)]
pub struct Outcome {
    pub thm: Thm,
    pub steps: Vec<StepRecord>,
    pub notes: Vec<Diagnostic>,
    /// What the kernel did for each node of the finished proof.
    pub derivation: Vec<DerivationStep>,
}

pub struct Failure {
    pub diagnostic: Diagnostic,
    pub steps: Vec<StepRecord>,
    pub notes: Vec<Diagnostic>,
    /// The goal the failing tactic was applied to, or the first
    /// unsolved goal when the script ran out.
    pub goal: Option<Goal>,
}

struct Runner<'a> {
    env: &'a Env,
    base_scope: Scope,
    computation: OnceCell<(Subst, Rules)>,
    steps: Vec<StepRecord>,
    notes: Vec<Diagnostic>,
    failing_goal: Option<Goal>,
    /// Kernel rules each tactic ran while it executed, by tactic.
    eager: Vec<DerivationStep>,
}

fn kernel(span: Span) -> impl Fn(hol_kernel::KernelError) -> Diagnostic {
    move |e| {
        Diagnostic::new(
            span,
            format!("the kernel rejected this step: {}", e.message),
        )
    }
}

/// Proves a theorem header with a tactic script.
pub fn prove(
    env: &Env,
    header: &TheoremHeader,
    tactics: &[Tactic],
) -> std::result::Result<Outcome, Box<Failure>> {
    let mut runner = Runner {
        computation: OnceCell::new(),
        env,
        base_scope: header.scope.clone(),
        steps: Vec::new(),
        notes: Vec::new(),
        failing_goal: None,
        eager: Vec::new(),
    };
    let goal = Goal {
        vars: Vec::new(),
        hyps: header.hyps.clone(),
        target: header.body.clone(),
    };
    let mut state = ProofState::new(goal);
    state.recording = !env.importing;
    let result = runner.run_block(&mut state, tactics).and_then(|_| {
        if let Some(goal) = state.current() {
            let remaining = state.open_count();
            let span = tactics.last().map(|t| t.span).unwrap_or(header.span);
            return Err(runner.with_goal(
                Diagnostic::new(
                    span,
                    format!(
                        "the proof is incomplete: {remaining} goal{} remain{}",
                        if remaining == 1 { "" } else { "s" },
                        if remaining == 1 { "s" } else { "" }
                    ),
                ),
                goal,
            ));
        }
        let mut thm = state.finish().map_err(|e| {
            Diagnostic::new(header.span, format!("the kernel rejected the finished proof: {e}"))
        })?;
        for (_, premise) in header.hyps.iter().rev() {
            thm = imp_intro(premise, &thm).map_err(kernel(header.span))?;
        }
        if let Some(extra) = thm.hyps().first() {
            return Err(Diagnostic::new(
                header.span,
                format!(
                    "the finished proof still depends on the assumption `{}`",
                    print_term(env, extra)
                ),
            ));
        }
        if thm.concl() != &header.statement {
            return Err(Diagnostic::new(
                header.span,
                format!(
                    "the proof establishes `{}` rather than the stated `{}`",
                    print_term(env, thm.concl()),
                    print_term(env, &header.statement)
                ),
            ));
        }
        if thm.tags().classical && env.mode == Mode::Constructive {
            // Point at the step where classical reasoning entered, which
            // the recording knows, instead of at the theorem as a whole.
            let entry = state
                .derivation
                .iter()
                .find(|step| step.introduced.classical);
            let mut diag = Diagnostic::new(
                entry.map(|step| step.span).unwrap_or(header.span),
                "this proof uses classical reasoning, but the file is in constructive mode".to_string(),
            );
            if let Some(step) = entry {
                diag = diag.note(if step.rules.count("excluded_middle") > 0 {
                    "this step applies the law of excluded middle".to_string()
                } else {
                    "this step cites a theorem that was proved classically".to_string()
                });
            }
            return Err(diag.note("add `mode classical` above the theorem to allow `by_cases`, `by_contra`, and classical theorems such as `em`"));
        }
        Ok(thm)
    });
    match result {
        Ok(thm) => Ok(Outcome {
            thm,
            steps: runner.steps,
            notes: runner.notes,
            derivation: {
                let mut all = runner.eager;
                all.append(&mut state.derivation);
                all
            },
        }),
        Err(diagnostic) => Err(Box::new(Failure {
            diagnostic,
            steps: runner.steps,
            notes: runner.notes,
            goal: runner.failing_goal.or_else(|| state.current().cloned()),
        })),
    }
}

impl<'a> Runner<'a> {
    fn show(&self, t: &Term) -> String {
        print_term(self.env, t)
    }

    /// Attaches the goal to a diagnostic as notes.
    fn with_goal(&self, mut diag: Diagnostic, goal: &Goal) -> Diagnostic {
        for (name, hyp) in &goal.hyps {
            diag = diag.note(format!("{name} : {}", self.show(hyp)));
        }
        diag.note(format!("target: {}", self.show(&goal.target)))
    }

    fn run_block(&mut self, state: &mut ProofState, tactics: &[Tactic]) -> Result<()> {
        // A nested block may never start work on a sibling, even if an
        // extra tactic would leave the number of open goals unchanged.
        let siblings = state.open_count().saturating_sub(1);
        for tactic in tactics {
            if state.open_count() == siblings && siblings > 0 {
                return Err(Diagnostic::new(
                    tactic.span,
                    "this block closed its goal and then kept going; move the extra tactics after the block".to_string(),
                ));
            }
            let before = state.goals().to_vec();
            let Some(goal) = state.current().cloned() else {
                return Err(Diagnostic::new(
                    tactic.span,
                    "there are no goals left to prove; remove this tactic".to_string(),
                ));
            };
            // Goals closed while this tactic runs belong to it; a nested
            // block hands the position back when it returns.
            let outer = std::mem::replace(&mut state.at, tactic.span);
            let enclosing = state.recording.then(hol_kernel::record::start);
            let stepped = self.step(state, &goal, tactic);
            let rules = enclosing
                .map(hol_kernel::record::finish)
                .unwrap_or_default();
            state.at = outer;
            if !rules.is_empty() {
                self.eager.push(DerivationStep {
                    span: tactic.span,
                    rules,
                    concl: None,
                    introduced: hol_kernel::Tags::none(),
                });
            }
            if let Err(diag) = stepped {
                let diag = if diag.span == Span::default() {
                    diag.with_span(tactic.span)
                } else {
                    diag
                };
                let has_goal_notes = diag.notes.iter().any(|n| n.starts_with("target:"));
                let diag = if has_goal_notes {
                    diag
                } else {
                    self.with_goal(diag, &goal)
                };
                self.steps.push(StepRecord {
                    span: tactic.span,
                    placeholder: false,
                    before: before.clone(),
                    after: before,
                });
                if self.failing_goal.is_none() {
                    self.failing_goal = Some(goal.clone());
                }
                return Err(diag);
            }
            self.steps.push(StepRecord {
                span: tactic.span,
                placeholder: matches!(tactic.kind, TacticKind::Sorry),
                before,
                after: state.goals().to_vec(),
            });
        }
        Ok(())
    }

    /// Runs a block that must close exactly the goal at the front.
    fn run_block_closing(
        &mut self,
        state: &mut ProofState,
        tactics: &[Tactic],
        what: &str,
        span: Span,
    ) -> Result<()> {
        let expected_after = state.open_count() - 1;
        self.run_block(state, tactics)?;
        if state.open_count() > expected_after {
            let goal = state.current().cloned().expect("open goal");
            let remaining = state.open_count() - expected_after;
            return Err(self.with_goal(
                Diagnostic::new(
                    span,
                    format!(
                        "{what} is not finished: {remaining} goal{} remain{}",
                        if remaining == 1 { "" } else { "s" },
                        if remaining == 1 { "s" } else { "" }
                    ),
                ),
                &goal,
            ));
        }
        Ok(())
    }

    /// The environment is fixed throughout one proof. Keep the rules
    /// with their starting substitution so each tactic allocates fresh
    /// metavariables after the ones already used by the rules. A proof
    /// consisting of just `sorry` needs neither.
    fn computation(&self) -> &(Subst, Rules) {
        self.computation.get_or_init(|| {
            let mut initial = Subst::new();
            let rules = Rules::definitional(self.env, &mut initial);
            (initial, rules)
        })
    }

    fn ctx<'g>(&self, goal: &'g Goal) -> ProofCtx<'g>
    where
        'a: 'g,
    {
        let (initial, rules) = self.computation();
        ProofCtx::with_rules(
            self.env,
            &self.base_scope,
            goal,
            initial.clone(),
            rules.clone(),
        )
    }

    /// `|- target = unfolded`, unfolding definitions at the head.
    fn whnf(&self, goal: &Goal) -> Result<(Thm, Term)> {
        let (initial, rules) = self.computation();
        let conv = head_unfold(initial, rules, &goal.target).map_err(kernel(Span::default()))?;
        let unfolded = rhs(&conv);
        Ok((conv, unfolded))
    }

    fn check_fresh(&self, goal: &Goal, name: &Ident) -> Result<()> {
        if goal.name_in_use(&name.name) || self.base_scope.lookup(&name.name).is_some() {
            return Err(Diagnostic::new(
                name.span,
                format!("the name `{}` is already in use; choose another", name.name),
            ));
        }
        Ok(())
    }

    fn elab_formula(&self, goal: &Goal, expr: &Expr) -> Result<Term> {
        let mut ctx = self.ctx(goal);
        let term = ctx.elab_term(expr, Some(&hol_kernel::Type::prop()))?;
        let unsolved = ctx.subst.unsolved_in(&term);
        if !unsolved.is_empty() {
            return Err(Diagnostic::new(
                expr.span(),
                "could not infer every type in this formula".to_string(),
            ));
        }
        Ok(ctx.subst.apply(&term))
    }

    fn step(&mut self, state: &mut ProofState, goal: &Goal, tactic: &Tactic) -> Result<()> {
        let span = tactic.span;
        match &tactic.kind {
            TacticKind::Intro(names) => {
                for name in names {
                    let current = state.current().cloned().expect("goal");
                    self.intro(state, &current, name)?;
                }
                Ok(())
            }
            TacticKind::Revert(name) => self.revert(state, goal, name),
            TacticKind::Exact(expr) => self.exact(state, goal, expr, span),
            TacticKind::Apply(expr) => self.apply(state, goal, expr, span),
            TacticKind::Trivial => self.trivial(state, goal, span),
            TacticKind::Decide => self.decide(state, goal, span),
            TacticKind::Arith(extra) => self.arith(state, goal, extra, span),
            TacticKind::Auto(lemmas) => self.auto(state, goal, lemmas, span),
            TacticKind::Assumption => self.assumption(state, goal, span),
            TacticKind::Split => self.split(state, goal, span),
            TacticKind::Left => self.left_right(state, goal, true, span),
            TacticKind::Right => self.left_right(state, goal, false, span),
            TacticKind::Cases { scrutinee, arms } => self.cases(state, goal, scrutinee, arms, span),
            TacticKind::Exists(witness) => self.exists(state, goal, witness, span),
            TacticKind::Refl => self.refl(state, goal, span),
            TacticKind::Rewrite {
                dir,
                all,
                proof,
                at,
            } => self.rewrite(state, goal, *dir, *all, proof, at.as_ref(), span),
            TacticKind::Unfold(name, at) => self.unfold(state, goal, name, at.as_ref(), span),
            TacticKind::Simp { rules, target } => self.simp(state, goal, rules, target, span),
            TacticKind::Induction {
                var,
                generalizing,
                arms,
            } => {
                if self.env.tier < Tier::FolNat {
                    return Err(Diagnostic::new(
                        span,
                        "induction needs natural numbers or data types; add `logic fol_nat` or `logic hol`".to_string(),
                    ));
                }
                self.induction(state, goal, var, generalizing, arms, true, span)
            }
            TacticKind::Calc { start, steps } => self.calc(state, goal, start, steps, span),
            TacticKind::StrongInduction { var, ih } => {
                self.strong_induction(state, goal, var, ih, span)
            }
            TacticKind::Funext(name) => self.funext(state, goal, name, span),
            TacticKind::Exfalso => {
                let target = goal.target.clone();
                let subgoal = Goal {
                    target: Term::false_(),
                    ..goal.clone()
                };
                state.close(
                    vec![subgoal],
                    Box::new(move |thms| false_elim(&thms[0], &target)),
                );
                Ok(())
            }
            TacticKind::Contradiction => self.contradiction(state, goal, span),
            TacticKind::ByCases { name, prop } => self.by_cases(state, goal, name, prop, span),
            TacticKind::ByContra(name) => self.by_contra(state, goal, name, span),
            TacticKind::ShowGoal => Err(self.with_goal(
                Diagnostic::new(
                    span,
                    "show_goal: the proof stops here so you can read the goal".to_string(),
                ),
                goal,
            )),
            TacticKind::Sorry => {
                let thm = sorry(&goal.target).map_err(kernel(span))?;
                state.close(vec![], Box::new(move |_| Ok(thm.clone())));
                Ok(())
            }
            TacticKind::Have {
                name,
                stated,
                proof,
            } => self.have(state, goal, name, stated.as_ref(), proof, span),
            TacticKind::Show(expr) => self.show_tactic(state, goal, expr, span),
            TacticKind::Obtain { names, proof } => self.obtain(state, goal, names, proof, span),
        }
    }

    // ---- individual tactics ----

    fn intro(&mut self, state: &mut ProofState, goal: &Goal, name: &Ident) -> Result<()> {
        self.check_fresh(goal, name)?;
        self.intro_again(state, goal, name)
    }

    /// `intro` for a name that was moved into the goal and comes back. It
    /// may be a parameter of the theorem, so only the goal's own names
    /// can clash with it.
    fn intro_again(&mut self, state: &mut ProofState, goal: &Goal, name: &Ident) -> Result<()> {
        if goal.name_in_use(&name.name) {
            return self.check_fresh(goal, name);
        }
        let (conv, unfolded) = self.whnf(goal)?;
        if let Some((premise, conclusion)) = unfolded.dest_imp() {
            let premise = premise.clone();
            let subgoal = Goal {
                hyps: {
                    let mut hyps = goal.hyps.clone();
                    hyps.push((Name::new(&name.name), premise.clone()));
                    hyps
                },
                target: conclusion.clone(),
                ..goal.clone()
            };
            let just: Justification = Box::new(move |thms| {
                let discharged = imp_intro(&premise, &thms[0])?;
                eq_mp(&sym(&conv)?, &discharged)
            });
            state.close(vec![subgoal], just);
            return Ok(());
        }
        if let Some(pred) = unfolded.dest_forall() {
            let TermView::Lam(_, ty, _) = pred.view() else {
                unreachable!();
            };
            if goal.taken_names().contains(&Name::new(&name.name)) {
                return Err(Diagnostic::new(
                    name.span,
                    format!(
                        "the name `{}` already occurs in the goal; choose another",
                        name.name
                    ),
                ));
            }
            let var = Term::free(name.name.as_str(), ty.clone());
            let body = pred.beta_apply(&var).map_err(kernel(name.span))?;
            let subgoal = Goal {
                vars: {
                    let mut vars = goal.vars.clone();
                    vars.push(var.clone());
                    vars
                },
                target: body,
                ..goal.clone()
            };
            let just: Justification = Box::new(move |thms| {
                let generalized = forall_intro(&var, &thms[0])?;
                eq_mp(&sym(&conv)?, &generalized)
            });
            state.close(vec![subgoal], just);
            return Ok(());
        }
        let mut diag = Diagnostic::new(
            name.span,
            format!(
                "`intro` needs an implication or a universal statement as the goal, but the goal is `{}`",
                self.show(&goal.target)
            ),
        );
        if unfolded.dest_and().is_some() {
            diag = diag.suggest("split");
        } else if unfolded.dest_or().is_some() {
            diag = diag.note("for a disjunction, choose a side with `left` or `right`");
        } else if unfolded.dest_exists().is_some() {
            diag = diag.note("for an existential, give a witness with `exists t`");
        }
        Err(diag)
    }

    fn revert(&mut self, state: &mut ProofState, goal: &Goal, name: &Ident) -> Result<()> {
        let Some(position) = goal.hyps.iter().rposition(|(n, _)| n.as_str() == name.name) else {
            return Err(Diagnostic::new(
                name.span,
                format!("no hypothesis named `{}`", name.name),
            ));
        };
        let (_, premise) = goal.hyps[position].clone();
        let mut hyps = goal.hyps.clone();
        hyps.remove(position);
        let target = Term::imp(&premise, &goal.target).map_err(kernel(name.span))?;
        let subgoal = Goal {
            hyps,
            target,
            ..goal.clone()
        };
        let just: Justification = Box::new(move |thms| imp_elim(&thms[0], &assume(&premise)?));
        state.close(vec![subgoal], just);
        Ok(())
    }

    fn exact(
        &mut self,
        state: &mut ProofState,
        goal: &Goal,
        expr: &ProofExpr,
        span: Span,
    ) -> Result<()> {
        let mut ctx = self.ctx(goal);
        let thm = ctx.elab_proof(expr)?;
        let thm = ctx.coerce(thm, &goal.target, span)?;
        let thm = ctx.finalize(&thm, span, "the theorem")?;
        state.close(vec![], Box::new(move |_| Ok(thm.clone())));
        Ok(())
    }

    fn apply(
        &mut self,
        state: &mut ProofState,
        goal: &Goal,
        expr: &ProofExpr,
        span: Span,
    ) -> Result<()> {
        let mut ctx = self.ctx(goal);
        let original = ctx.elab_proof(expr)?;
        let target = goal.target.clone();

        // Explore the statement with placeholder proofs, recording how to
        // rebuild it once the metavariables are known.
        #[derive(Clone)]
        enum Step {
            Premise(Term),
            Forall(Term),
            Unfold,
        }
        let mut best: Option<(Subst, Vec<Step>)> = None;
        for use_norm in [false, true] {
            let mut thm = original.clone();
            let mut plan: Vec<Step> = Vec::new();
            for _ in 0..40 {
                let concl = ctx.subst.apply(thm.concl());
                let mut trial = ctx.subst.clone();
                let matched = if use_norm {
                    let (nc, _) = normalize(&trial, &ctx.rules, &concl).map_err(kernel(span))?;
                    let (nt, _) = normalize(&trial, &ctx.rules, &target).map_err(kernel(span))?;
                    trial.unify(&rhs(&nc), &rhs(&nt))
                } else {
                    trial.unify(&concl, &target)
                };
                if matched {
                    best = Some((trial, plan));
                    break;
                }
                if let Some(pred) = concl.dest_forall() {
                    let TermView::Lam(binder, ty, _) = pred.view() else {
                        unreachable!();
                    };
                    let meta = ctx
                        .subst
                        .fresh_meta(binder.as_str(), ctx.subst.apply_type(ty));
                    thm = forall_elim(&ctx.subst.apply_thm(&thm).map_err(kernel(span))?, &meta)
                        .map_err(kernel(span))?;
                    plan.push(Step::Forall(meta));
                    continue;
                }
                if let Some((premise, _)) = concl.dest_imp() {
                    let premise = premise.clone();
                    let placeholder = assume(&premise).map_err(kernel(span))?;
                    thm = imp_elim(
                        &ctx.subst.apply_thm(&thm).map_err(kernel(span))?,
                        &placeholder,
                    )
                    .map_err(kernel(span))?;
                    plan.push(Step::Premise(premise));
                    continue;
                }
                let unfolded = head_unfold(&ctx.subst, &ctx.rules, &concl).map_err(kernel(span))?;
                if rhs(&unfolded) == concl {
                    break;
                }
                thm = eq_mp(&unfolded, &ctx.subst.apply_thm(&thm).map_err(kernel(span))?)
                    .map_err(kernel(span))?;
                plan.push(Step::Unfold);
            }
            if best.is_some() {
                break;
            }
        }
        let Some((subst, plan)) = best else {
            let concl = ctx.subst.apply(original.concl());
            let mut diag = Diagnostic::new(
                span,
                format!(
                    "cannot apply this: its conclusion does not match the goal `{}`",
                    self.show(&target)
                ),
            );
            diag = diag.note(format!("it proves: {}", ctx.show(&concl)));
            return Err(diag);
        };
        ctx.subst = subst;

        // Premises that still mention metavariables may be pinned down by a
        // hypothesis that matches exactly one of them.
        let premises: Vec<Term> = plan
            .iter()
            .filter_map(|s| match s {
                Step::Premise(p) => Some(p.clone()),
                _ => None,
            })
            .collect();
        for premise in &premises {
            if ctx.subst.unsolved_in(premise).is_empty() {
                continue;
            }
            let mut candidates: Vec<Subst> = Vec::new();
            for formula in hypothesis_consequences(goal) {
                let mut trial = ctx.subst.clone();
                if trial.unify(premise, &formula) {
                    candidates.push(trial);
                }
            }
            if candidates.len() == 1 {
                ctx.subst = candidates.remove(0);
            }
        }

        let instantiated = ctx.finalize(&original, span, "the theorem")?;
        // Rebuild the premises from the instantiated statement.
        let mut walker = instantiated.clone();
        let mut subgoals = Vec::new();
        for step in &plan {
            match step {
                Step::Forall(meta) => {
                    let value = ctx.subst.apply(meta);
                    walker = forall_elim(&walker, &value).map_err(kernel(span))?;
                }
                Step::Premise(_) => {
                    let (premise, _) = walker
                        .concl()
                        .dest_imp()
                        .map(|(a, b)| (a.clone(), b.clone()))
                        .expect("premise step");
                    subgoals.push(Goal {
                        target: premise.clone(),
                        ..goal.clone()
                    });
                    walker = imp_elim(&walker, &assume(&premise).map_err(kernel(span))?)
                        .map_err(kernel(span))?;
                }
                Step::Unfold => {
                    let conv = head_unfold(&ctx.subst, &ctx.rules, walker.concl())
                        .map_err(kernel(span))?;
                    walker = eq_mp(&conv, &walker).map_err(kernel(span))?;
                }
            }
        }
        for subgoal in &subgoals {
            let unsolved = ctx.subst.unsolved_in(&subgoal.target);
            if let Some((name, _)) = unsolved.first() {
                let display = crate::unify::meta_display_name(name);
                return Err(Diagnostic::new(
                    span,
                    format!("could not determine `{display}` from the goal or the hypotheses"),
                )
                .suggest(format!("apply ... {{{display} := ...}}")));
            }
        }
        let subst = ctx.subst.clone();
        let rules = ctx.rules.clone();
        let plan_for_just = plan.clone();
        let just: Justification = Box::new(move |thms| {
            let mut current = instantiated.clone();
            let mut proofs = thms.iter();
            for step in &plan_for_just {
                match step {
                    Step::Forall(meta) => {
                        current = forall_elim(&current, &subst.apply(meta))?;
                    }
                    Step::Premise(_) => {
                        let proof = proofs.next().expect("one proof per premise");
                        current = imp_elim(&current, proof)?;
                    }
                    Step::Unfold => {
                        let conv = head_unfold(&subst, &rules, current.concl())?;
                        current = eq_mp(&conv, &current)?;
                    }
                }
            }
            bridge(&subst, &rules, current, &target)
        });
        state.close(subgoals, just);
        Ok(())
    }

    fn trivial(&mut self, state: &mut ProofState, goal: &Goal, span: Span) -> Result<()> {
        let ctx = self.ctx(goal);
        let conv = ctx.norm(&goal.target).map_err(kernel(span))?;
        let normalized = rhs(&conv);
        if normalized.is_true() {
            let just: Justification = Box::new(move |_| eq_mp(&sym(&conv)?, &true_intro()));
            state.close(vec![], just);
            return Ok(());
        }
        if let Some((a, b)) = normalized.dest_eq() {
            if a == b {
                let a = a.clone();
                let just: Justification = Box::new(move |_| eq_mp(&sym(&conv)?, &refl(&a)?));
                state.close(vec![], just);
                return Ok(());
            }
        }
        Err(Diagnostic::new(
            span,
            format!(
                "`trivial` proves `True`, but the goal is `{}`",
                self.show(&goal.target)
            ),
        ))
    }

    /// Evaluates a goal with no unknowns. See [`crate::decide`].
    fn decide(&mut self, state: &mut ProofState, goal: &Goal, span: Span) -> Result<()> {
        // `decide` evaluates even where the section asks for arithmetic
        // by hand; a section that does not want that leaves it out.
        let by_hand;
        let (initial, plain) = if self.env.computes_by_hand() {
            let mut initial = Subst::new();
            let plain = Rules::evaluating(self.env, &mut initial);
            by_hand = (initial, plain);
            (&by_hand.0, &by_hand.1)
        } else {
            let computed = self.computation();
            (&computed.0, &computed.1)
        };
        let evaluated = plain
            .evaluator
            .as_ref()
            .and_then(|e| e.evaluate(&goal.target));
        if let Some(conv) = evaluated.as_ref().filter(|conv| rhs(conv).is_true()) {
            let thm = crate::eval::proof_of(conv).map_err(kernel(span))?;
            state.close(vec![], Box::new(move |_| Ok(thm.clone())));
            return Ok(());
        }
        let (mut subst, mut rules) = (initial.clone(), plain.clone());
        crate::decide::extend_rules(self.env, &mut subst, &mut rules);
        let conv = match evaluated.filter(|conv| rhs(conv).is_false()) {
            Some(conv) => conv,
            None => {
                normalize(&subst, &rules, &goal.target)
                    .map_err(kernel(span))?
                    .0
            }
        };
        let evaluated = rhs(&conv);
        if evaluated.is_true() {
            let just: Justification = Box::new(move |_| eq_mp(&sym(&conv)?, &true_intro()));
            state.close(vec![], just);
            return Ok(());
        }
        if evaluated.is_false() {
            let found = crate::decide::locate_false(self.env, &subst, &rules, &goal.target);
            let mut diag = Diagnostic::new(
                span,
                "`decide` evaluated the goal, and it is false".to_string(),
            );
            if found.part != goal.target {
                diag = diag.note(format!("this part is false: `{}`", self.show(&found.part)));
            }
            if !found.choices.is_empty() {
                let choices: Vec<String> = found
                    .choices
                    .iter()
                    .map(|(name, value)| format!("{name} = {}", self.show(value)))
                    .collect();
                diag = diag.note(format!("it fails when {}", choices.join(", ")));
            }
            if let Some((a, b)) = found.part.dest_eq() {
                let (na, nb) = (
                    crate::conv::normal_form(initial, plain, a),
                    crate::conv::normal_form(initial, plain, b),
                );
                if (&na, &nb) != (a, b) {
                    diag = diag.note(format!(
                        "the two sides compute to `{}` and `{}`",
                        self.show(&na),
                        self.show(&nb)
                    ));
                }
            }
            return Err(diag);
        }
        let mut diag = Diagnostic::new(
            span,
            format!(
                "`decide` could not settle the goal by evaluating it; it got as far as `{}`",
                self.show(&evaluated)
            ),
        );
        for reason in crate::decide::stuck_reasons(self.env, &evaluated) {
            diag = diag.note(reason);
        }
        Err(diag)
    }

    /// Linear arithmetic. See [`crate::arith`].
    fn arith(
        &mut self,
        state: &mut ProofState,
        goal: &Goal,
        extra: &[ProofExpr],
        span: Span,
    ) -> Result<()> {
        if self.env.computes_by_hand() {
            return Err(Diagnostic::new(
                span,
                "`arith` is not available here: this section does arithmetic by hand".to_string(),
            )
            .note("rewrite with the lemmas for `+` and `*` instead"));
        }
        let mut given = Vec::new();
        for (_, hyp) in &goal.hyps {
            given.push(assume(hyp).map_err(kernel(span))?);
        }
        for expr in extra {
            let mut ctx = self.ctx(goal);
            let thm = ctx.elab_proof(expr)?;
            given.push(ctx.finalize(&thm, expr.span(), "this fact")?);
        }
        let (subst, rules) = self.computation();
        let Some(arith) = crate::arith::Arith::new(self.env, subst, rules) else {
            return Err(Diagnostic::new(
                span,
                "`arith` needs the natural numbers".to_string(),
            ));
        };
        let proved = arith.prove(&given, &goal.target).map_err(kernel(span))?;
        if let Some(thm) = proved {
            state.close(vec![], Box::new(move |_| Ok(thm.clone())));
            return Ok(());
        }
        let mut diag = Diagnostic::new(
            span,
            format!(
                "`arith` could not prove `{}` from the equations and inequalities in the context",
                self.show(&goal.target)
            ),
        );
        if goal.target.dest_eq().is_some() {
            if let Some((a, b)) = arith.sides(&goal.target) {
                if a != goal.target.dest_eq().expect("equation").0.clone() {
                    diag = diag.note(format!(
                        "after multiplying out and cancelling, it asks for `{} = {}`",
                        self.show(&a),
                        self.show(&b)
                    ));
                }
            }
        }
        Err(diag.note(
            "`arith` adds, subtracts and scales what it is given; a product of two unknowns is one more unknown to it, and it does not look inside `forall` or `exists`",
        ))
    }

    /// Routine logic. See [`crate::auto`].
    fn auto(
        &mut self,
        state: &mut ProofState,
        goal: &Goal,
        extra: &[ProofExpr],
        span: Span,
    ) -> Result<()> {
        let mut given = Vec::new();
        for (_, hyp) in &goal.hyps {
            given.push(assume(hyp).map_err(kernel(span))?);
        }
        let mut lemmas = Vec::new();
        for expr in extra {
            let mut ctx = self.ctx(goal);
            let thm = ctx.elab_proof(expr)?;
            lemmas.push(ctx.subst.apply_thm(&thm).map_err(kernel(span))?);
        }
        let mut vars = goal.vars.clone();
        vars.extend(
            goal.hyps
                .iter()
                .map(|(_, t)| t)
                .chain([&goal.target])
                .flat_map(|t| t.free_vars())
                .map(|(name, ty)| Term::free(name, ty)),
        );
        vars.sort();
        vars.dedup();
        let (subst, rules) = self.computation();
        let mut search = crate::auto::Auto::new(self.env, subst, rules);
        let proved = search
            .prove(&vars, &given, &lemmas, &goal.target)
            .map_err(kernel(span))?;
        let Some(thm) = proved else {
            return Err(Diagnostic::new(
                span,
                "`auto` did not find a proof; it takes routine steps only, so break the goal down or name the lemma it needs, as in `auto [lemma]`".to_string(),
            ));
        };
        state.close(vec![], Box::new(move |_| Ok(thm.clone())));
        Ok(())
    }

    fn assumption(&mut self, state: &mut ProofState, goal: &Goal, span: Span) -> Result<()> {
        let ctx = self.ctx(goal);
        let nt = ctx.norm(&goal.target).map_err(kernel(span))?;
        for (_, hyp) in &goal.hyps {
            if hyp == &goal.target {
                let thm = assume(hyp).map_err(kernel(span))?;
                state.close(vec![], Box::new(move |_| Ok(thm.clone())));
                return Ok(());
            }
            let nh = ctx.norm(hyp).map_err(kernel(span))?;
            if rhs(&nh) == rhs(&nt) {
                let thm = assume(hyp).map_err(kernel(span))?;
                let bridge = trans(&nh, &sym(&nt).map_err(kernel(span))?).map_err(kernel(span))?;
                let thm = eq_mp(&bridge, &thm).map_err(kernel(span))?;
                state.close(vec![], Box::new(move |_| Ok(thm.clone())));
                return Ok(());
            }
        }
        Err(Diagnostic::new(
            span,
            "no matching assumption found".to_string(),
        ))
    }

    fn split(&mut self, state: &mut ProofState, goal: &Goal, span: Span) -> Result<()> {
        let (conv, unfolded) = self.whnf(goal)?;
        if let Some((a, b)) = unfolded.dest_and() {
            let left = Goal {
                target: a.clone(),
                ..goal.clone()
            };
            let right = Goal {
                target: b.clone(),
                ..goal.clone()
            };
            let just: Justification =
                Box::new(move |thms| eq_mp(&sym(&conv)?, &and_intro(&thms[0], &thms[1])?));
            state.close(vec![left, right], just);
            return Ok(());
        }
        if let Some((a, b)) = unfolded.dest_iff() {
            let forward = Goal {
                target: Term::imp(a, b).map_err(kernel(span))?,
                ..goal.clone()
            };
            let backward = Goal {
                target: Term::imp(b, a).map_err(kernel(span))?,
                ..goal.clone()
            };
            let just: Justification =
                Box::new(move |thms| eq_mp(&sym(&conv)?, &iff_intro(&thms[0], &thms[1])?));
            state.close(vec![forward, backward], just);
            return Ok(());
        }
        if let Some((a, b)) = unfolded.dest_eq() {
            if let Some(elem) = set_element_type(a.ty()) {
                let (a, b) = (a.clone(), b.clone());
                let inclusion = |small: &Term, large: &Term| -> Result<Goal> {
                    let ty = Type::funs(&[a.ty().clone(), a.ty().clone()], Type::prop());
                    let subset = self
                        .env
                        .theory()
                        .constant("subset", ty)
                        .map_err(kernel(span))?;
                    Ok(Goal {
                        target: Term::apps(&subset, &[small.clone(), large.clone()])
                            .map_err(kernel(span))?,
                        ..goal.clone()
                    })
                };
                let goals = vec![inclusion(&a, &b)?, inclusion(&b, &a)?];
                let (subst, rules) = self.computation().clone();
                let extensionality = self
                    .env
                    .theory()
                    .theorem(hol_kernel::SET_EXT)
                    .expect("kernel principle")
                    .clone();
                let just: Justification = Box::new(move |thms| {
                    let elementwise = |thm: &Thm| -> hol_kernel::Result<Thm> {
                        eq_mp(&head_unfold(&subst, &rules, thm.concl())?, thm)
                    };
                    let ext = hol_kernel::inst_type(
                        &extensionality,
                        &std::iter::once((Name::new("A"), elem.clone())).collect(),
                    );
                    let ext = forall_elim(&forall_elim(&ext, &a)?, &b)?;
                    let x = Term::free("%element", elem.clone());
                    let same = iff_intro(
                        &forall_elim(&elementwise(&thms[0])?, &x)?,
                        &forall_elim(&elementwise(&thms[1])?, &x)?,
                    )?;
                    eq_mp(
                        &sym(&conv)?,
                        &imp_elim(&ext, &hol_kernel::forall_intro(&x, &same)?)?,
                    )
                });
                state.close(goals, just);
                return Ok(());
            }
        }
        Err(Diagnostic::new(
            span,
            format!(
                "`split` needs a conjunction or biconditional as the goal, but the goal is `{}`",
                self.show(&goal.target)
            ),
        ))
    }

    fn left_right(
        &mut self,
        state: &mut ProofState,
        goal: &Goal,
        left: bool,
        span: Span,
    ) -> Result<()> {
        let (conv, unfolded) = self.whnf(goal)?;
        let Some((a, b)) = unfolded.dest_or() else {
            return Err(Diagnostic::new(
                span,
                format!(
                    "`{}` needs a disjunction as the goal, but the goal is `{}`",
                    if left { "left" } else { "right" },
                    self.show(&goal.target)
                ),
            ));
        };
        let (a, b) = (a.clone(), b.clone());
        let subgoal = Goal {
            target: if left { a.clone() } else { b.clone() },
            ..goal.clone()
        };
        let just: Justification = Box::new(move |thms| {
            let disj = if left {
                or_left(&thms[0], &b)?
            } else {
                or_right(&a, &thms[0])?
            };
            eq_mp(&sym(&conv)?, &disj)
        });
        state.close(vec![subgoal], just);
        Ok(())
    }

    /// Destructures a proof of a disjunction, existential, conjunction,
    /// or biconditional. Returns the subgoals in arm order and the
    /// justification.
    fn destructure(
        &self,
        goal: &Goal,
        thm: Thm,
        arms: &[(String, Vec<Ident>)],
        span: Span,
    ) -> Result<(Vec<Goal>, Justification)> {
        let (initial, rules) = self.computation();
        let conv = head_unfold(initial, rules, thm.concl()).map_err(kernel(span))?;
        let concl = rhs(&conv);
        let thm = eq_mp(&conv, &thm).map_err(kernel(span))?;
        let arm_names: Vec<&str> = arms.iter().map(|(n, _)| n.as_str()).collect();
        let fresh = |name: &Ident| -> Result<()> {
            self.check_fresh(goal, name)?;
            if goal.taken_names().contains(&Name::new(&name.name)) {
                return Err(Diagnostic::new(
                    name.span,
                    format!(
                        "the name `{}` already occurs in the goal; choose another",
                        name.name
                    ),
                ));
            }
            Ok(())
        };
        if let Some((a, b)) = concl.dest_or() {
            let ok_shape = arm_names == ["left", "right"] || arm_names == ["inl", "inr"];
            if arm_names == ["right", "left"] || arm_names == ["inr", "inl"] {
                return Err(Diagnostic::new(
                    span,
                    format!("put the `{}` case first", arm_names[1]),
                ));
            }
            if !ok_shape || arms.iter().any(|(_, b)| b.len() != 1) {
                return Err(Diagnostic::new(
                    span,
                    "a disjunction has two cases: `| left h => ...` and `| right h => ...`"
                        .to_string(),
                ));
            }
            fresh(&arms[0].1[0])?;
            fresh(&arms[1].1[0])?;
            let (a, b) = (a.clone(), b.clone());
            let mut left_hyps = goal.hyps.clone();
            left_hyps.push((Name::new(&arms[0].1[0].name), a.clone()));
            let mut right_hyps = goal.hyps.clone();
            right_hyps.push((Name::new(&arms[1].1[0].name), b.clone()));
            let left = Goal {
                hyps: left_hyps,
                ..goal.clone()
            };
            let right = Goal {
                hyps: right_hyps,
                ..goal.clone()
            };
            let just: Justification = Box::new(move |thms| or_elim(&thm, &thms[0], &thms[1]));
            return Ok((vec![left, right], just));
        }
        if let Some(pred) = concl.dest_exists() {
            if arms.len() != 1 || arms[0].1.len() != 2 {
                return Err(Diagnostic::new(
                    span,
                    "an existential has one case naming the witness and its property: `| intro x hx => ...`".to_string(),
                ));
            }
            let (var_name, hyp_name) = (&arms[0].1[0], &arms[0].1[1]);
            fresh(var_name)?;
            fresh(hyp_name)?;
            if var_name.name == hyp_name.name {
                return Err(Diagnostic::new(
                    hyp_name.span,
                    "the two names must differ".to_string(),
                ));
            }
            let TermView::Lam(_, ty, _) = pred.view() else {
                unreachable!();
            };
            let var = Term::free(var_name.name.as_str(), ty.clone());
            let property = pred.beta_apply(&var).map_err(kernel(span))?;
            let mut vars = goal.vars.clone();
            vars.push(var.clone());
            let mut hyps = goal.hyps.clone();
            hyps.push((Name::new(&hyp_name.name), property));
            let subgoal = Goal {
                vars,
                hyps,
                ..goal.clone()
            };
            let just: Justification = Box::new(move |thms| exists_elim(&thm, &var, &thms[0]));
            return Ok((vec![subgoal], just));
        }
        if concl.dest_and().is_some() || concl.dest_iff().is_some() {
            if arms.len() != 1 || arms[0].1.len() != 2 {
                return Err(Diagnostic::new(
                    span,
                    "a conjunction has one case naming both halves: `| intro hp hq => ...`"
                        .to_string(),
                ));
            }
            let (left_name, right_name) = (&arms[0].1[0], &arms[0].1[1]);
            fresh(left_name)?;
            fresh(right_name)?;
            if left_name.name == right_name.name {
                return Err(Diagnostic::new(
                    right_name.span,
                    "the two names must differ".to_string(),
                ));
            }
            let is_and = concl.dest_and().is_some();
            let (left_thm, right_thm) = if is_and {
                (
                    and_left(&thm).map_err(kernel(span))?,
                    and_right(&thm).map_err(kernel(span))?,
                )
            } else {
                (
                    iff_left(&thm).map_err(kernel(span))?,
                    iff_right(&thm).map_err(kernel(span))?,
                )
            };
            let (a, b) = (left_thm.concl().clone(), right_thm.concl().clone());
            let mut hyps = goal.hyps.clone();
            hyps.push((Name::new(&left_name.name), a.clone()));
            hyps.push((Name::new(&right_name.name), b.clone()));
            let subgoal = Goal {
                hyps,
                ..goal.clone()
            };
            let just: Justification = Box::new(move |thms| {
                let discharged = imp_intro(&a, &imp_intro(&b, &thms[0])?)?;
                imp_elim(&imp_elim(&discharged, &left_thm)?, &right_thm)
            });
            return Ok((vec![subgoal], just));
        }
        Err(Diagnostic::new(
            span,
            format!(
                "`cases` needs a disjunction, existential, or conjunction, but this proves `{}`",
                self.show(&concl)
            ),
        ))
    }

    fn cases(
        &mut self,
        state: &mut ProofState,
        goal: &Goal,
        scrutinee: &ProofExpr,
        arms: &[CaseArm],
        span: Span,
    ) -> Result<()> {
        if let ProofExpr::Name(ident) = scrutinee {
            let is_var = goal.hyp(&ident.name).is_none()
                && (goal.has_var(&ident.name) || self.base_scope.lookup(&ident.name).is_some());
            if is_var {
                return self.induction(state, goal, ident, &[], arms, false, span);
            }
        }
        let mut ctx = self.ctx(goal);
        let thm = ctx.elab_proof(scrutinee)?;
        let thm = ctx.finalize(&thm, span, "the hypothesis")?;
        let arm_specs: Vec<(String, Vec<Ident>)> = arms
            .iter()
            .map(|arm| (arm.ctor.name.clone(), arm.binders.clone()))
            .collect();
        let (subgoals, just) = self.destructure(goal, thm, &arm_specs, span)?;
        state.close(subgoals, just);
        for arm in arms {
            let what = format!("case `{}`", arm.ctor.name);
            self.run_block_closing(state, &arm.body, &what, arm.span)?;
        }
        Ok(())
    }

    fn obtain(
        &mut self,
        state: &mut ProofState,
        goal: &Goal,
        names: &[Ident],
        proof: &ProofExpr,
        span: Span,
    ) -> Result<()> {
        let mut ctx = self.ctx(goal);
        let thm = ctx.elab_proof(proof)?;
        let thm = ctx.finalize(&thm, span, "the hypothesis")?;
        if names.len() < 2 {
            return Err(Diagnostic::new(span, "`obtain` names a witness and its property, or the two halves of a conjunction: `obtain x hx := h`".to_string()));
        }
        // `obtain x y hx hy := h` keeps taking apart what the last name
        // would have stood for.
        let mut goal = goal.clone();
        let mut thm = thm;
        let mut names = names;
        while names.len() > 2 {
            let rest = Ident::new("_rest", names[1].span);
            let pair = vec![names[0].clone(), rest];
            let (subgoals, just) =
                self.destructure(&goal, thm, &[("intro".to_string(), pair)], span)?;
            state.close(subgoals, just);
            goal = state.current().cloned().expect("goal");
            let (_, last) = goal.hyps.pop().expect("the rest");
            thm = assume(&last).map_err(kernel(span))?;
            names = &names[1..];
        }
        let (subgoals, just) =
            self.destructure(&goal, thm, &[("intro".to_string(), names.to_vec())], span)?;
        state.close(subgoals, just);
        Ok(())
    }

    fn exists(
        &mut self,
        state: &mut ProofState,
        goal: &Goal,
        witness: &Expr,
        span: Span,
    ) -> Result<()> {
        let (conv, unfolded) = self.whnf(goal)?;
        let Some(pred) = unfolded.dest_exists() else {
            return Err(Diagnostic::new(
                span,
                format!(
                    "`exists` needs an existential goal, but the goal is `{}`",
                    self.show(&goal.target)
                ),
            ));
        };
        let TermView::Lam(_, ty, _) = pred.view() else {
            unreachable!();
        };
        let mut ctx = self.ctx(goal);
        let term = ctx.elab_term(witness, Some(ty)).map_err(|d| {
            if d.message.contains("was expected here") {
                Diagnostic::new(witness.span(), format!("witness {}", d.message))
            } else {
                d
            }
        })?;
        if !ctx.subst.unsolved_in(&term).is_empty() {
            return Err(Diagnostic::new(
                witness.span(),
                "could not infer the witness's type".to_string(),
            ));
        }
        let term = ctx.subst.apply(&term);
        let instance = pred.beta_apply(&term).map_err(kernel(span))?;
        let subgoal = Goal {
            target: instance,
            ..goal.clone()
        };
        let unfolded = unfolded.clone();
        let just: Justification = Box::new(move |thms| {
            let ex = exists_intro(&unfolded, &term, &thms[0])?;
            eq_mp(&sym(&conv)?, &ex)
        });
        state.close(vec![subgoal], just);
        Ok(())
    }

    fn refl(&mut self, state: &mut ProofState, goal: &Goal, span: Span) -> Result<()> {
        let ctx = self.ctx(goal);
        let conv = ctx.norm(&goal.target).map_err(kernel(span))?;
        let normalized = rhs(&conv);
        if normalized.is_true() {
            let just: Justification = Box::new(move |_| eq_mp(&sym(&conv)?, &true_intro()));
            state.close(vec![], just);
            return Ok(());
        }
        if let Some(closed) = close_trivial(&normalized) {
            let just: Justification = Box::new(move |_| eq_mp(&sym(&conv)?, &closed));
            state.close(vec![], just);
            return Ok(());
        }
        let Some((a, b)) = normalized.dest_eq() else {
            // An equation whose sides compute to different values
            // simplifies all the way to `False`; say what the sides were.
            if let Some((left, right)) = goal.target.dest_eq() {
                if let (Ok(nl), Ok(nr)) = (ctx.norm(left), ctx.norm(right)) {
                    return Err(Diagnostic::new(
                        span,
                        format!(
                            "`refl` failed: after computation the two sides are `{}` and `{}`, which differ",
                            self.show(&rhs(&nl)),
                            self.show(&rhs(&nr))
                        ),
                    ));
                }
            }
            return Err(Diagnostic::new(
                span,
                format!(
                    "`refl` needs an equality as the goal, but the goal is `{}`, which computes to `{}`",
                    self.show(&goal.target),
                    self.show(&normalized)
                ),
            ));
        };
        if a != b {
            let (a, b) = (a.clone(), b.clone());
            if self.env.computes_by_hand() {
                return Err(Diagnostic::new(
                    span,
                    format!(
                        "`refl` failed: `{}` and `{}` are not the same expression",
                        self.show(&a),
                        self.show(&b)
                    ),
                )
                .note("arithmetic is done by hand here: `refl` compares the two sides as written, so rewrite until they match"));
            }
            return Err(Diagnostic::new(
                span,
                format!(
                    "`refl` failed: after computation the two sides are `{}` and `{}`, which differ",
                    self.show(&a),
                    self.show(&b)
                ),
            ));
        }
        let a = a.clone();
        let just: Justification = Box::new(move |_| eq_mp(&sym(&conv)?, &refl(&a)?));
        state.close(vec![], just);
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn rewrite(
        &mut self,
        state: &mut ProofState,
        goal: &Goal,
        dir: RewriteDir,
        all: bool,
        proof: &ProofExpr,
        at: Option<&Ident>,
        span: Span,
    ) -> Result<()> {
        let mut ctx = self.ctx(goal);
        let thm = ctx.elab_proof(proof)?;
        // Strip quantifiers with metavariables and orient the equation.
        let mut equation = thm;
        for _ in 0..20 {
            let concl = ctx.subst.apply(equation.concl());
            if let Some(pred) = concl.dest_forall() {
                let TermView::Lam(binder, ty, _) = pred.view() else {
                    unreachable!();
                };
                let meta = ctx
                    .subst
                    .fresh_meta(binder.as_str(), ctx.subst.apply_type(ty));
                equation = forall_elim(
                    &ctx.subst.apply_thm(&equation).map_err(kernel(span))?,
                    &meta,
                )
                .map_err(kernel(span))?;
                continue;
            }
            if concl.dest_eq().is_some() {
                break;
            }
            // `x in {a}` says `x = a`.
            let unfolded = head_unfold(&ctx.subst, &ctx.rules, &concl).map_err(kernel(span))?;
            if rhs(&unfolded) == concl {
                break;
            }
            let applied = ctx.subst.apply_thm(&equation).map_err(kernel(span))?;
            equation = eq_mp(&unfolded, &applied).map_err(kernel(span))?;
        }
        let concl = ctx.subst.apply(equation.concl());
        if concl.dest_eq().is_none() {
            return Err(Diagnostic::new(
                span,
                format!(
                    "`rewrite` needs an equation, but this proves `{}`",
                    ctx.show(&concl)
                ),
            ));
        }
        let equation = match dir {
            RewriteDir::LeftToRight => equation,
            RewriteDir::RightToLeft => sym(&equation).map_err(kernel(span))?,
        };
        let rule = Rule {
            name: "rewrite".to_string(),
            lhs: ctx
                .subst
                .apply(equation.concl())
                .dest_eq()
                .unwrap()
                .0
                .clone(),
            thm: equation.clone(),
            permutes: false,
        };
        let (subject, hyp_index) = match at {
            None => (goal.target.clone(), None),
            Some(name) => {
                let Some(position) = goal.hyps.iter().rposition(|(n, _)| n.as_str() == name.name)
                else {
                    return Err(Diagnostic::new(
                        name.span,
                        format!("no hypothesis named `{}`", name.name),
                    ));
                };
                (goal.hyps[position].1.clone(), Some(position))
            }
        };
        let which = if all {
            Which::All
        } else if self.env.computes_by_hand() {
            Which::LeftmostFirst
        } else {
            Which::ShallowestFirst
        };
        let (mut conv, mut count) =
            rewrite_occurrences(&mut ctx.subst, &rule, &subject, which, span)?;
        // `n + 1` in the equation finds `succ(n)`, and the other way.
        if conv.is_none() && !self.env.computes_by_hand() {
            if let Some(successors) = self.successor_rules(&ctx.subst, &ctx.rules) {
                let whole = ctx.subst.apply_thm(&equation).map_err(kernel(span))?;
                let left = whole.concl().dest_eq().expect("an equation").0.clone();
                let (left_conv, _) =
                    normalize(&ctx.subst, &successors, &left).map_err(kernel(span))?;
                let (subject_conv, _) =
                    normalize(&ctx.subst, &successors, &subject).map_err(kernel(span))?;
                let thm = sym(&left_conv)
                    .and_then(|back| trans(&back, &whole))
                    .map_err(kernel(span))?;
                let respelled = Rule {
                    lhs: rhs(&left_conv),
                    thm,
                    ..rule.clone()
                };
                if let (Some(inner), occurrences) = rewrite_occurrences(
                    &mut ctx.subst,
                    &respelled,
                    &rhs(&subject_conv),
                    which,
                    span,
                )? {
                    count = occurrences;
                    conv = Some(trans(&subject_conv, &inner).map_err(kernel(span))?);
                }
            }
        }
        // The old checker searched the computed form of the goal; do the
        // same when the pattern does not occur literally.
        if conv.is_none() {
            let probe_rules = ctx.rules.equations_first();
            let found = hol_tactics_normalize_until(&ctx.subst, &probe_rules, &subject, |form| {
                form != &subject && find_first_match(&ctx.subst, &rule, form).is_some()
            })
            .map_err(kernel(span))?;
            if let Some(normalized) = found {
                let computed = rhs(&normalized);
                if let (Some(inner), occurrences) =
                    rewrite_occurrences(&mut ctx.subst, &rule, &computed, which, span)?
                {
                    count = occurrences;
                    conv = Some(trans(&normalized, &inner).map_err(kernel(span))?);
                }
            }
        }
        let Some(conv) = conv else {
            let (l, r) = ctx
                .subst
                .apply(equation.concl())
                .dest_eq()
                .map(|(a, b)| (a.clone(), b.clone()))
                .unwrap();
            let mut diag = Diagnostic::new(
                span,
                format!(
                    "no occurrence of `{}` to rewrite in {}",
                    ctx.show(&l),
                    if at.is_some() {
                        "the hypothesis"
                    } else {
                        "the goal"
                    }
                ),
            );
            let reverse = Rule {
                name: "reverse".to_string(),
                lhs: r.clone(),
                thm: sym(&equation).map_err(kernel(span))?,
                permutes: false,
            };
            let mut probe = ctx.subst.clone();
            // A bare `?a`, as in `?a + 0 = ?a`, matches everything, so
            // finding it says nothing about the direction.
            let matches_anything = r
                .as_free()
                .is_some_and(|(name, _)| name.as_str().starts_with('?'));
            if !matches_anything
                && rewrite_occurrences(
                    &mut probe,
                    &reverse,
                    &subject,
                    Which::ShallowestFirst,
                    span,
                )?
                .0
                .is_some()
            {
                let other = match dir {
                    RewriteDir::LeftToRight => "<-",
                    RewriteDir::RightToLeft => "->",
                };
                diag = diag.note(format!(
                    "`{}` does occur; rewrite in the other direction with `rewrite {other} ...`",
                    ctx.show(&r)
                ));
            }
            return Err(diag);
        };
        if count > 1 && !all {
            let (l, _) = ctx
                .subst
                .apply(equation.concl())
                .dest_eq()
                .map(|(a, b)| (a.clone(), b.clone()))
                .unwrap();
            self.notes.push(Diagnostic::new(
                span,
                format!(
                    "rewrote the 1st of {count} occurrences of `{}`; use `rewrite all` to rewrite every occurrence",
                    ctx.show(&l)
                ),
            ));
        }
        let _ = ctx.finalize(&equation, span, "the equation")?;
        self.replace_with_conv(state, goal, conv, hyp_index, span)
    }

    /// Replaces the goal target (or a hypothesis) using `|- old = new`.
    /// The one rule `n + 1 = succ(n)`.
    fn successor_rules(&self, subst: &Subst, rules: &Rules) -> Option<Rules> {
        let numbers = rules.numbers.as_ref()?;
        let nat = Type::con("Nat", vec![]);
        let n = Term::free("?successor_of", nat.clone());
        let signature = self.env.theory().signature();
        let constant = |name: &str, ty| Term::constant(signature, name, ty).ok();
        let binary = Type::funs(&[nat.clone(), nat.clone()], nat);
        let sum = Term::apps(&constant("add", binary)?, &[n, numbers.small(1).ok()?]).ok()?;
        let (thm, _) = normalize(subst, rules, &sum).ok()?;
        let rule = Rule {
            name: "successor".to_string(),
            lhs: sum,
            thm,
            permutes: false,
        };
        Some(Rules {
            rules: vec![rule],
            ..Rules::default()
        })
    }

    fn replace_with_conv(
        &mut self,
        state: &mut ProofState,
        goal: &Goal,
        conv: Thm,
        hyp_index: Option<usize>,
        span: Span,
    ) -> Result<()> {
        let new_term = rhs(&conv);
        match hyp_index {
            None => {
                let subgoal = Goal {
                    target: new_term,
                    ..goal.clone()
                };
                let just: Justification = Box::new(move |thms| eq_mp(&sym(&conv)?, &thms[0]));
                state.close(vec![subgoal], just);
            }
            Some(position) => {
                let old_hyp = goal.hyps[position].1.clone();
                let mut hyps = goal.hyps.clone();
                hyps[position].1 = new_term.clone();
                let subgoal = Goal {
                    hyps,
                    ..goal.clone()
                };
                let just: Justification = Box::new(move |thms| {
                    let discharged = imp_intro(&new_term, &thms[0])?;
                    let converted = eq_mp(&conv, &assume(&old_hyp)?)?;
                    imp_elim(&discharged, &converted)
                });
                state.close(vec![subgoal], just);
            }
        }
        let _ = span;
        Ok(())
    }

    fn unfold(
        &mut self,
        state: &mut ProofState,
        goal: &Goal,
        name: &Ident,
        at: Option<&Ident>,
        span: Span,
    ) -> Result<()> {
        let mut subst = Subst::new();
        let qualified = match self.env.def(&name.name) {
            Some(def) => def.name.clone(),
            None => match self.env.constant(&name.name) {
                Some(info) if self.env.equations(&info.name).is_some() => info.name.clone(),
                Some(info) => {
                    return Err(Diagnostic::new(
                        name.span,
                        format!(
                            "`{}` is a {}, not a definition; there is nothing to unfold",
                            name.name,
                            info.kind.describe()
                        ),
                    ))
                }
                None => {
                    return Err(Diagnostic::new(
                        name.span,
                        format!("unknown definition `{}`", name.name),
                    ))
                }
            },
        };
        let rules = Rules::for_def(self.env, &mut subst, &qualified);
        let (subject, hyp_index) = match at {
            None => (goal.target.clone(), None),
            Some(h) => {
                let Some(position) = goal.hyps.iter().rposition(|(n, _)| n.as_str() == h.name)
                else {
                    return Err(Diagnostic::new(
                        h.span,
                        format!("no hypothesis named `{}`", h.name),
                    ));
                };
                (goal.hyps[position].1.clone(), Some(position))
            }
        };
        let (conv, changed) = normalize(&subst, &rules, &subject).map_err(kernel(span))?;
        if !changed {
            return Err(Diagnostic::new(
                span,
                format!(
                    "no occurrence of `{}` in {}",
                    name.name,
                    if at.is_some() {
                        "the hypothesis"
                    } else {
                        "the goal"
                    }
                ),
            ));
        }
        self.replace_with_conv(state, goal, conv, hyp_index, span)
    }

    fn simp(
        &mut self,
        state: &mut ProofState,
        goal: &Goal,
        extra: &[ProofExpr],
        target: &SimpTarget,
        span: Span,
    ) -> Result<()> {
        let mut ctx = self.ctx(goal);
        let mut rules = ctx.rules.clone();
        for expr in extra {
            let thm = ctx.elab_proof(expr)?;
            let thm = ctx.subst.apply_thm(&thm).map_err(kernel(span))?;
            let Some(rule) = Rule::from_thm(&mut ctx.subst, &thm, "simp", false) else {
                return Err(Diagnostic::new(
                    expr.span(),
                    format!(
                        "`simp` rules must be equations, but this proves `{}`",
                        ctx.show(thm.concl())
                    ),
                ));
            };
            rules.push(rule);
        }
        let mut targets: Vec<Option<usize>> = Vec::new();
        match target {
            SimpTarget::Goal => targets.push(None),
            SimpTarget::Hyp(name) => {
                let Some(position) = goal.hyps.iter().rposition(|(n, _)| n.as_str() == name.name)
                else {
                    return Err(Diagnostic::new(
                        name.span,
                        format!("no hypothesis named `{}`", name.name),
                    ));
                };
                targets.push(Some(position));
            }
            SimpTarget::All => {
                targets.push(None);
                targets.extend((0..goal.hyps.len()).map(Some));
            }
        }
        let mut any = false;
        let mut current = goal.clone();
        for hyp_index in targets {
            let subject = match hyp_index {
                None => current.target.clone(),
                Some(i) => current.hyps[i].1.clone(),
            };
            let (conv, changed) = normalize(&ctx.subst, &rules, &subject).map_err(kernel(span))?;
            if !changed {
                continue;
            }
            any = true;
            let goal_now = state.current().cloned().expect("goal");
            self.replace_with_conv(state, &goal_now, conv, hyp_index, span)?;
            current = state.current().cloned().expect("goal");
        }
        if !any {
            self.notes.push(Diagnostic::new(
                span,
                "this `simp` did nothing; consider deleting it".to_string(),
            ));
        }
        Ok(())
    }

    fn contradiction(&mut self, state: &mut ProofState, goal: &Goal, span: Span) -> Result<()> {
        let ctx = self.ctx(goal);
        let target = goal.target.clone();
        // Normalize hypotheses so `x in empty(T)` counts as `False`.
        let mut normalized: Vec<(Term, Thm)> = Vec::new();
        for (_, hyp) in &goal.hyps {
            let conv = ctx.norm(hyp).map_err(kernel(span))?;
            let thm = eq_mp(&conv, &assume(hyp).map_err(kernel(span))?).map_err(kernel(span))?;
            normalized.push((rhs(&conv), thm));
        }
        for (formula, thm) in &normalized {
            if formula.is_false() {
                let absurd = false_elim(thm, &target).map_err(kernel(span))?;
                state.close(vec![], Box::new(move |_| Ok(absurd.clone())));
                return Ok(());
            }
        }
        for (formula, neg_thm) in &normalized {
            let Some(p) = formula.dest_not() else {
                continue;
            };
            // `not a = a` contradicts reflexivity.
            if let Some((a, _)) = p.dest_eq().filter(|(a, b)| a == b) {
                let same = refl(a).map_err(kernel(span))?;
                let falsity = imp_elim(neg_thm, &same).map_err(kernel(span))?;
                let absurd = false_elim(&falsity, &target).map_err(kernel(span))?;
                state.close(vec![], Box::new(move |_| Ok(absurd.clone())));
                return Ok(());
            }
            for (other, pos_thm) in &normalized {
                if other == p {
                    let falsity = imp_elim(neg_thm, pos_thm).map_err(kernel(span))?;
                    let absurd = false_elim(&falsity, &target).map_err(kernel(span))?;
                    state.close(vec![], Box::new(move |_| Ok(absurd.clone())));
                    return Ok(());
                }
            }
        }
        Err(Diagnostic::new(
            span,
            "`contradiction` needs a hypothesis `False`, one like `a ≠ a`, or a proposition and its negation among the hypotheses".to_string(),
        ))
    }

    fn require_classical(&self, span: Span, tactic: &str, about: &Term) -> Result<()> {
        if self.env.mode == Mode::Constructive {
            return Err(Diagnostic::new(
                span,
                format!(
                    "`{tactic}` introduces a classical proof of `{}`, but the file is in constructive mode",
                    self.show(about)
                ),
            )
            .note("add `mode classical` above the theorem if classical reasoning is intended"));
        }
        Ok(())
    }

    fn by_cases(
        &mut self,
        state: &mut ProofState,
        goal: &Goal,
        name: &Ident,
        prop: &Expr,
        span: Span,
    ) -> Result<()> {
        let p = self.elab_formula(goal, prop)?;
        self.require_classical(span, "by_cases", &p)?;
        self.check_fresh(goal, name)?;
        let not_p = Term::not(&p).map_err(kernel(span))?;
        let mut pos_hyps = goal.hyps.clone();
        pos_hyps.push((Name::new(&name.name), p.clone()));
        let mut neg_hyps = goal.hyps.clone();
        neg_hyps.push((Name::new(&name.name), not_p));
        let positive = Goal {
            hyps: pos_hyps,
            ..goal.clone()
        };
        let negative = Goal {
            hyps: neg_hyps,
            ..goal.clone()
        };
        let just: Justification =
            Box::new(move |thms| or_elim(&excluded_middle(&p)?, &thms[0], &thms[1]));
        state.close(vec![positive, negative], just);
        Ok(())
    }

    fn by_contra(
        &mut self,
        state: &mut ProofState,
        goal: &Goal,
        name: &Ident,
        span: Span,
    ) -> Result<()> {
        let target = goal.target.clone();
        self.require_classical(span, "by_contra", &target)?;
        self.check_fresh(goal, name)?;
        let not_target = Term::not(&target).map_err(kernel(span))?;
        let mut hyps = goal.hyps.clone();
        hyps.push((Name::new(&name.name), not_target));
        let subgoal = Goal {
            hyps,
            target: Term::false_(),
            ..goal.clone()
        };
        let just: Justification = Box::new(move |thms| {
            let positive = assume(&target)?;
            let negative = false_elim(&thms[0], &target)?;
            or_elim(&excluded_middle(&target)?, &positive, &negative)
        });
        state.close(vec![subgoal], just);
        Ok(())
    }

    fn have(
        &mut self,
        state: &mut ProofState,
        goal: &Goal,
        name: &Ident,
        stated: Option<&Expr>,
        proof: &HaveProof,
        span: Span,
    ) -> Result<()> {
        self.check_fresh(goal, name)?;
        let stated_term = match stated {
            Some(expr) => Some(self.elab_formula(goal, expr)?),
            None => None,
        };
        match proof {
            HaveProof::Subgoal => {
                let formula = stated_term.expect("parser requires a statement");
                self.have_with_goal(state, goal, name, formula, None)
            }
            HaveProof::Expr(expr) => {
                let mut ctx = self.ctx(goal);
                let thm = ctx.elab_proof(expr)?;
                let thm = match &stated_term {
                    Some(formula) => ctx.coerce(thm, formula, expr.span()).map_err(|d| {
                        if d.message.starts_with("proof has type") {
                            let message =
                                d.message
                                    .replacen("proof has type", "have proof has type", 1);
                            Diagnostic::new(
                                expr.span(),
                                message.replace("but expected", "but the stated formula is"),
                            )
                        } else {
                            d
                        }
                    })?,
                    None => thm,
                };
                let thm = ctx.finalize(&thm, expr.span(), "the theorem")?;
                let formula = thm.concl().clone();
                self.have_with_goal(state, goal, name, formula, Some(thm))
            }
            HaveProof::Block(body) => {
                let formula = stated_term.expect("parser requires a statement");
                self.have_with_goal(state, goal, name, formula, None)?;
                let what = format!("the proof of `have {}`", name.name);
                self.run_block_closing(state, body, &what, span)
            }
        }
    }

    /// Adds `name : formula` to the goal; the formula is proved by `thm`
    /// if given, otherwise by a new first subgoal.
    fn have_with_goal(
        &mut self,
        state: &mut ProofState,
        goal: &Goal,
        name: &Ident,
        formula: Term,
        thm: Option<Thm>,
    ) -> Result<()> {
        let mut hyps = goal.hyps.clone();
        hyps.push((Name::new(&name.name), formula.clone()));
        let main = Goal {
            hyps,
            ..goal.clone()
        };
        match thm {
            Some(thm) => {
                let just: Justification =
                    Box::new(move |thms| imp_elim(&imp_intro(&formula, &thms[0])?, &thm));
                state.close(vec![main], just);
            }
            None => {
                let side = Goal {
                    target: formula.clone(),
                    ..goal.clone()
                };
                let just: Justification =
                    Box::new(move |thms| imp_elim(&imp_intro(&formula, &thms[1])?, &thms[0]));
                state.close(vec![side, main], just);
            }
        }
        Ok(())
    }

    fn show_tactic(
        &mut self,
        state: &mut ProofState,
        goal: &Goal,
        expr: &Expr,
        span: Span,
    ) -> Result<()> {
        let stated = self.elab_formula(goal, expr)?;
        let ctx = self.ctx(goal);
        let nt = ctx.norm(&goal.target).map_err(kernel(span))?;
        let ns = ctx.norm(&stated).map_err(kernel(span))?;
        if rhs(&nt) != rhs(&ns) {
            return Err(Diagnostic::new(
                span,
                format!(
                    "`show` states `{}`, but the goal is `{}`",
                    self.show(&stated),
                    self.show(&goal.target)
                ),
            ));
        }
        let subgoal = Goal {
            target: stated,
            ..goal.clone()
        };
        let just: Justification = Box::new(move |thms| {
            let bridge = trans(&ns, &sym(&nt)?)?;
            eq_mp(&bridge, &thms[0])
        });
        state.close(vec![subgoal], just);
        Ok(())
    }
}

impl<'a> Runner<'a> {
    /// Structural induction on a variable of a data type. With
    /// `with_ih` false this is case analysis: the same arms without
    /// induction hypotheses.
    #[allow(clippy::too_many_arguments)]
    fn induction(
        &mut self,
        state: &mut ProofState,
        goal: &Goal,
        var_name: &Ident,
        generalizing: &[Ident],
        arms: &[CaseArm],
        with_ih: bool,
        span: Span,
    ) -> Result<()> {
        let var = goal
            .vars
            .iter()
            .find(|v| {
                v.as_free()
                    .map(|(n, _)| n.as_str() == var_name.name)
                    .unwrap_or(false)
            })
            .cloned()
            .or_else(|| self.base_scope.lookup(&var_name.name).cloned());
        let Some(var) = var else {
            return Err(Diagnostic::new(
                var_name.span,
                format!("`{}` is not a variable in scope", var_name.name),
            ));
        };
        let hol_kernel::Type::Con(dt_name, dt_args) = var.ty().clone() else {
            return Err(Diagnostic::new(
                var_name.span,
                format!(
                    "`{}` has type `{}`, which is not a data type",
                    var_name.name,
                    var.ty()
                ),
            ));
        };
        let Some(info) = self.env.theory().datatype(dt_name.as_str()).cloned() else {
            return Err(Diagnostic::new(
                var_name.span,
                format!(
                    "`{}` has type `{}`, which is not a data type",
                    var_name.name,
                    var.ty()
                ),
            ));
        };
        // Generalize: revert the named variables and the hypotheses that
        // mention them into the target.
        let mut generalized: Vec<Term> = Vec::new();
        for name in generalizing {
            if name.name == var_name.name {
                return Err(Diagnostic::new(
                    name.span,
                    "cannot generalize the induction variable itself".to_string(),
                ));
            }
            // As for the induction variable, a parameter of the theorem
            // will do.
            let introduced = goal
                .vars
                .iter()
                .find(|v| v.as_free().is_some_and(|(n, _)| n.as_str() == name.name));
            let parameter = || self.base_scope.lookup(&name.name);
            let Some(g) = introduced
                .or_else(parameter)
                .filter(|v| v.as_free().is_some())
            else {
                return Err(Diagnostic::new(
                    name.span,
                    format!("`{}` is not a variable in scope", name.name),
                ));
            };
            generalized.push(g.clone());
        }
        let mut kept_hyps: Vec<(Name, Term)> = Vec::new();
        let mut reverted_hyps: Vec<(Name, Term)> = Vec::new();
        for (name, hyp) in &goal.hyps {
            // `cases` only looks at the variable, so what is known about
            // it simply moves along; for `induction` the choice matters
            // and is left to the student.
            let follows = !with_ih && hyp.contains_var(&var);
            if follows || generalized.iter().any(|g| hyp.contains_var(g)) {
                reverted_hyps.push((name.clone(), hyp.clone()));
            } else {
                kept_hyps.push((name.clone(), hyp.clone()));
            }
        }
        if let Some((name, _)) = kept_hyps.iter().find(|(_, h)| h.contains_var(&var)) {
            return Err(Diagnostic::new(
                span,
                format!(
                    "cannot induct on `{}` while the hypothesis `{name}` depends on it",
                    var_name.name
                ),
            )
            .note(format!("move it back into the goal first with `revert {name}`, and `intro {name}` again inside each case")));
        }
        let mut target = goal.target.clone();
        for (_, hyp) in reverted_hyps.iter().rev() {
            target = Term::imp(hyp, &target).map_err(kernel(span))?;
        }
        for g in generalized.iter().rev() {
            target = Term::forall(g, &target).map_err(kernel(span))?;
        }
        let motive = Term::lam(&var, &target).map_err(kernel(span))?;

        // Arms must follow the constructors in order.
        if arms.len() != info.ctors.len() {
            return Err(Diagnostic::new(
                span,
                format!(
                    "`{}` has {} constructor{}, so `induction` needs {} case arm{}: {}",
                    dt_name,
                    info.ctors.len(),
                    if info.ctors.len() == 1 { "" } else { "s" },
                    info.ctors.len(),
                    if info.ctors.len() == 1 { "" } else { "s" },
                    info.ctors
                        .iter()
                        .map(|c| format!("`| {} ... =>`", c.name))
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
            ));
        }
        let param_subst: hol_kernel::TypeSubst = info
            .params
            .iter()
            .cloned()
            .zip(dt_args.iter().cloned())
            .collect();
        let mut subgoals = Vec::new();
        let mut arm_shapes: Vec<(Vec<Term>, Vec<Term>)> = Vec::new();
        let taken = goal.taken_names();
        for (arm, ctor) in arms.iter().zip(&info.ctors) {
            let short = ctor
                .name
                .as_str()
                .rsplit('.')
                .next()
                .unwrap_or(ctor.name.as_str());
            if arm.ctor.name != ctor.name.as_str() && arm.ctor.name != short {
                return Err(Diagnostic::new(
                    arm.ctor.span,
                    format!("expected the case `| {} ... =>` here", ctor.name),
                ));
            }
            let rec_count = if with_ih {
                ctor.recursive.iter().filter(|r| **r).count()
            } else {
                0
            };
            if arm.binders.len() != ctor.args.len() + rec_count {
                return Err(Diagnostic::new(
                    arm.span,
                    format!(
                        "case `{}` binds {} name{}: one per constructor argument ({}) and one induction hypothesis per recursive argument ({})",
                        ctor.name,
                        ctor.args.len() + rec_count,
                        if ctor.args.len() + rec_count == 1 { "" } else { "s" },
                        ctor.args.len(),
                        rec_count
                    ),
                ));
            }
            let mut arm_vars = Vec::new();
            for (binder, ty) in arm.binders.iter().zip(&ctor.args) {
                self.check_fresh(goal, binder)?;
                if taken.contains(&Name::new(&binder.name)) {
                    return Err(Diagnostic::new(
                        binder.span,
                        format!(
                            "induction binder `{}` would shadow an existing variable",
                            binder.name
                        ),
                    ));
                }
                arm_vars.push(Term::free(binder.name.as_str(), ty.subst(&param_subst)));
            }
            let ctor_term = self
                .env
                .theory()
                .constant(
                    ctor.name.clone(),
                    hol_kernel::Type::funs(
                        &ctor
                            .args
                            .iter()
                            .map(|t| t.subst(&param_subst))
                            .collect::<Vec<_>>(),
                        var.ty().clone(),
                    ),
                )
                .map_err(kernel(span))?;
            let applied = Term::apps(&ctor_term, &arm_vars).map_err(kernel(span))?;
            let mut hyps = kept_hyps.clone();
            let mut ih_formulas = Vec::new();
            let mut ih_index = 0;
            for (i, is_rec) in ctor.recursive.iter().enumerate() {
                if !*is_rec {
                    continue;
                }
                let formula = motive.beta_apply(&arm_vars[i]).map_err(kernel(span))?;
                if with_ih {
                    let binder = &arm.binders[ctor.args.len() + ih_index];
                    self.check_fresh(goal, binder)?;
                    hyps.push((Name::new(&binder.name), formula.clone()));
                    ih_index += 1;
                }
                ih_formulas.push(formula);
            }
            let arm_target = motive.beta_apply(&applied).map_err(kernel(span))?;
            let mut vars: Vec<Term> = goal
                .vars
                .iter()
                .filter(|v| *v != &var && !generalized.contains(v))
                .cloned()
                .collect();
            vars.extend(arm_vars.iter().cloned());
            subgoals.push(Goal {
                vars,
                hyps,
                target: arm_target,
            });
            arm_shapes.push((arm_vars, ih_formulas));
        }

        let principle = hol_kernel::inst_type(&info.induction, &param_subst);
        let principle = forall_elim(&principle, &motive).map_err(kernel(span))?;
        let principle = hol_kernel::beta_norm(&principle).map_err(kernel(span))?;
        let reverted_for_just = reverted_hyps.clone();
        let generalized_for_just = generalized.clone();
        let var_for_just = var.clone();
        let just: Justification = Box::new(move |thms| {
            let mut current = principle.clone();
            for (thm, (arm_vars, ih_formulas)) in thms.iter().zip(&arm_shapes) {
                let mut step = thm.clone();
                for ih in ih_formulas.iter().rev() {
                    step = imp_intro(ih, &step)?;
                }
                for v in arm_vars.iter().rev() {
                    step = forall_intro(v, &step)?;
                }
                current = imp_elim(&current, &step)?;
            }
            current = forall_elim(&current, &var_for_just)?;
            current = hol_kernel::beta_norm(&current)?;
            for g in &generalized_for_just {
                current = forall_elim(&current, g)?;
            }
            for (_, hyp) in &reverted_for_just {
                current = imp_elim(&current, &assume(hyp)?)?;
            }
            Ok(current)
        });
        state.close(subgoals, just);

        // Reintroduce generalized variables and hypotheses in each arm,
        // then run the arm bodies.
        for arm in arms {
            for g in &generalized {
                let name = g.as_free().unwrap().0.to_string();
                let current = state.current().cloned().expect("goal");
                self.intro_again(state, &current, &Ident::new(&name, arm.span))?;
            }
            for (name, _) in &reverted_hyps {
                let current = state.current().cloned().expect("goal");
                self.intro_again(state, &current, &Ident::new(name.as_str(), arm.span))?;
            }
            let what = format!("case `{}`", arm.ctor.name);
            self.run_block_closing(state, &arm.body, &what, arm.span)?;
        }
        Ok(())
    }

    /// `strong_induction n`: prove `P(n)` with `P(m)` known for every
    /// `m < n`. Hypotheses about `n` become part of `P`.
    fn strong_induction(
        &mut self,
        state: &mut ProofState,
        goal: &Goal,
        name: &Ident,
        ih: &Ident,
        span: Span,
    ) -> Result<()> {
        if self.env.tier < Tier::FolNat {
            return Err(Diagnostic::new(
                span,
                "induction needs natural numbers; add `logic fol_nat` or `logic hol`".to_string(),
            ));
        }
        let var = goal
            .vars
            .iter()
            .find(|v| v.as_free().is_some_and(|(n, _)| n.as_str() == name.name))
            .cloned()
            .or_else(|| self.base_scope.lookup(&name.name).cloned());
        let Some(var) = var else {
            return Err(Diagnostic::new(
                name.span,
                format!("`{}` is not a variable in scope", name.name),
            ));
        };
        let nat = hol_kernel::Type::con("Nat", vec![]);
        if var.ty() != &nat || var.as_free().is_none() {
            return Err(Diagnostic::new(
                name.span,
                format!(
                    "`strong_induction` is for natural numbers, but `{}` has type `{}`",
                    name.name,
                    var.ty()
                ),
            ));
        }
        self.check_fresh(goal, ih)?;
        let about: Vec<Term> = goal
            .hyps
            .iter()
            .filter(|(_, h)| h.contains_var(&var))
            .map(|(_, h)| h.clone())
            .collect();
        let statement = Term::imps(&about, &goal.target).map_err(kernel(span))?;
        let motive = Term::lam(&var, &statement).map_err(kernel(span))?;
        let taken = goal.taken_names();
        let smaller = ["m", "k", "j", "i"]
            .into_iter()
            .map(Name::new)
            .find(|n| !taken.contains(n) && self.base_scope.lookup(n.as_str()).is_none())
            .unwrap_or_else(|| Name::new("smaller"));
        let smaller = Term::free(smaller, nat.clone());
        let lt = self
            .env
            .theory()
            .generic_constant("lt")
            .and_then(|lt| Term::apps(&lt, &[smaller.clone(), var.clone()]))
            .map_err(kernel(span))?;
        let hypothesis = motive
            .beta_apply(&smaller)
            .and_then(|known| Term::imp(&lt, &known))
            .and_then(|known| Term::forall(&smaller, &known))
            .map_err(kernel(span))?;
        let Some(info) = self.env.theorem_exact(&Name::new("Nat.arith_strong")) else {
            return Err(Diagnostic::new(
                span,
                "natural numbers are not available here".to_string(),
            ));
        };
        let parameters = [
            (
                Term::free("P", hol_kernel::Type::fun(nat, hol_kernel::Type::prop())),
                motive.clone(),
            ),
            (Term::free("n", var.ty().clone()), var.clone()),
        ];
        let principle = hol_kernel::inst(&info.thm, &parameters)
            .and_then(|thm| hol_kernel::beta_norm(&thm))
            .map_err(kernel(span))?;
        let mut hyps = goal.hyps.clone();
        hyps.push((Name::new(&ih.name), hypothesis.clone()));
        let subgoal = Goal {
            hyps,
            ..goal.clone()
        };
        let just: Justification = Box::new(move |thms| {
            let mut step = thms[0].clone();
            for h in about.iter().rev() {
                step = imp_intro(h, &step)?;
            }
            let step = forall_intro(&var, &imp_intro(&hypothesis, &step)?)?;
            let mut result = imp_elim(&principle, &step)?;
            for h in &about {
                result = imp_elim(&result, &assume(h)?)?;
            }
            Ok(result)
        });
        state.close(vec![subgoal], just);
        Ok(())
    }

    /// `funext x`: to prove `f = g` between functions, prove `f(x) = g(x)`
    /// for an arbitrary `x`.
    fn funext(
        &mut self,
        state: &mut ProofState,
        goal: &Goal,
        name: &Ident,
        span: Span,
    ) -> Result<()> {
        if self.env.tier < Tier::Hol {
            return Err(Diagnostic::new(
                span,
                "`funext` reasons about functions as values and needs `logic hol`".to_string(),
            ));
        }
        let (conv, unfolded) = self.whnf(goal)?;
        let Some((f, g)) = unfolded.dest_eq() else {
            return Err(Diagnostic::new(
                span,
                format!(
                    "`funext` needs an equality between functions, but the goal is `{}`",
                    self.show(&goal.target)
                ),
            ));
        };
        let Some((dom, _)) = f.ty().as_fun() else {
            return Err(Diagnostic::new(
                span,
                format!(
                    "`funext` needs an equality between functions, but `{}` has type `{}`",
                    self.show(f),
                    f.ty()
                ),
            ));
        };
        self.check_fresh(goal, name)?;
        if goal.taken_names().contains(&Name::new(&name.name)) {
            return Err(Diagnostic::new(
                name.span,
                format!(
                    "the name `{}` already occurs in the goal; choose another",
                    name.name
                ),
            ));
        }
        let x = Term::free(name.name.as_str(), dom.clone());
        let target = Term::eq(
            &Term::app(f, &x).map_err(kernel(span))?,
            &Term::app(g, &x).map_err(kernel(span))?,
        )
        .map_err(kernel(span))?;
        let mut vars = goal.vars.clone();
        vars.push(x.clone());
        let subgoal = Goal {
            vars,
            target,
            ..goal.clone()
        };
        let just: Justification = Box::new(move |thms| {
            let ext = hol_kernel::funext(&x, &thms[0])?;
            eq_mp(&sym(&conv)?, &ext)
        });
        state.close(vec![subgoal], just);
        Ok(())
    }

    /// `calc a = b := p` followed by `_ = c := q` steps.
    fn calc(
        &mut self,
        state: &mut ProofState,
        goal: &Goal,
        start: &Expr,
        steps: &[hol_syntax::CalcStep],
        span: Span,
    ) -> Result<()> {
        let mut ctx = self.ctx(goal);
        let mut current = ctx.elab_term(start, None)?;
        current = ctx.subst.apply(&current);
        if steps.is_empty() {
            return Err(Diagnostic::new(
                span,
                "`calc` needs at least one step".to_string(),
            ));
        }
        let first = current.clone();
        let mut subgoals = Vec::new();
        for step in steps {
            if !matches!(step.op, hol_syntax::BinOp::Eq | hol_syntax::BinOp::Iff) {
                return Err(Diagnostic::new(
                    step.span,
                    "`calc` steps use `=` (or `<->`) for now".to_string(),
                ));
            }
            let ty = current.ty().clone();
            let rhs = ctx.elab_term(&step.rhs, Some(&ty))?;
            let rhs = ctx.subst.apply(&rhs);
            let claim = Term::eq(&current, &rhs).map_err(kernel(step.span))?;
            subgoals.push(Goal {
                target: claim,
                ..goal.clone()
            });
            current = rhs;
        }
        let conclusion = Term::eq(&first, &current).map_err(kernel(span))?;
        let conversion = ctx
            .conversion(&conclusion, &goal.target, span)
            .map_err(|_| {
                Diagnostic::new(
                    span,
                    format!(
                        "the calc chain proves `{}`, but the goal is `{}`",
                        self.show(&conclusion),
                        self.show(&goal.target)
                    ),
                )
            })?;
        for sub in &mut subgoals {
            sub.target = ctx.subst.apply(&sub.target);
        }

        // Each link is an ordinary child proof. The parent contributes
        // only transitivity and (when needed) the final conversion.
        state.close(
            subgoals,
            Box::new(move |proofs| {
                let chain = proofs[1..]
                    .iter()
                    .try_fold(proofs[0].clone(), |prev, thm| trans(&prev, thm))?;
                match &conversion {
                    Some(eq) => eq_mp(eq, &chain),
                    None => Ok(chain),
                }
            }),
        );
        for step in steps {
            match &step.proof {
                hol_syntax::CalcProof::Expr(expr) => {
                    let sub = state.current().expect("one subgoal per calc step").clone();
                    self.exact(state, &sub, expr, expr.span())?;
                }
                hol_syntax::CalcProof::Block(body) => {
                    self.run_block_closing(state, body, "the calc step", step.span)?;
                }
            }
        }
        Ok(())
    }
}

/// `T` when the type is `Set T`.
fn set_element_type(ty: &Type) -> Option<Type> {
    match ty {
        Type::Con(name, args) if name.as_str() == hol_kernel::SET => args.first().cloned(),
        _ => None,
    }
}

/// Hypotheses together with their simple consequences: conclusions of
/// implications and halves of conjunctions. Used only to pin down
/// metavariables; the student still has to prove the premise.
fn hypothesis_consequences(goal: &Goal) -> Vec<Term> {
    let mut out = Vec::new();
    let mut queue: Vec<Term> = goal.hyp_formulas();
    while let Some(formula) = queue.pop() {
        if out.contains(&formula) {
            continue;
        }
        if let Some((_, conclusion)) = formula.dest_imp() {
            if !conclusion.is_false() {
                queue.push(conclusion.clone());
            }
        }
        if let Some((a, b)) = formula.dest_and() {
            queue.push(a.clone());
            queue.push(b.clone());
        }
        out.push(formula);
    }
    out
}

/// A proof of a term made of `True`, reflexive equalities, and
/// conjunctions of those; `None` otherwise.
fn close_trivial(t: &Term) -> Option<Thm> {
    if t.is_true() {
        return Some(true_intro());
    }
    if let Some((a, b)) = t.dest_eq() {
        if a == b {
            return refl(a).ok();
        }
        return None;
    }
    if let Some((a, b)) = t.dest_and() {
        return and_intro(&close_trivial(a)?, &close_trivial(b)?).ok();
    }
    None
}

/// Converts `thm` into a proof of `target` when the two agree up to
/// normalization.
fn bridge(subst: &Subst, rules: &Rules, thm: Thm, target: &Term) -> hol_kernel::Result<Thm> {
    if thm.concl() == target {
        return Ok(thm);
    }
    let (nc, _) = normalize(subst, rules, thm.concl())?;
    let (nt, _) = normalize(subst, rules, target)?;
    if rhs(&nc) != rhs(&nt) {
        return Err(hol_kernel::KernelError::new(
            "apply",
            format!(
                "`{}` does not match `{}` after normalization",
                thm.concl(),
                target
            ),
        ));
    }
    eq_mp(&trans(&nc, &sym(&nt)?)?, &thm)
}

/// Rewrites the first occurrence (or every occurrence) of the rule's left
/// side in `t`. Returns `|- t = t'` (or `None` when nothing matched) and
/// the number of occurrences of the instantiated pattern.
/// Which occurrences of a pattern `rewrite` replaces.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Which {
    All,
    ShallowestFirst,
    /// Where arithmetic is done by hand, a proof is mostly rewriting with
    /// one equation several times over, and the next match should be the
    /// one a reader sees first.
    LeftmostFirst,
}

#[derive(Clone, Copy)]
enum Stop {
    Never,
    AfterFirst,
    /// After the first match at this depth.
    AtDepth(usize),
}

/// Every subterm with its depth in the order it is read: an expression
/// before its parts, and the left side of an equation before the right.
fn reading_order(t: &Term) -> Vec<(Term, usize)> {
    let mut out = Vec::new();
    let mut stack = vec![(t.clone(), 0)];
    while let Some((term, depth)) = stack.pop() {
        match term.view() {
            TermView::App(f, x) => {
                stack.push((x.clone(), depth + 1));
                stack.push((f.clone(), depth + 1));
            }
            TermView::Lam(..) => {
                let (_, body) = term.open_fresh(&BTreeSet::new()).expect("lambda");
                stack.push((body, depth + 1));
            }
            _ => {}
        }
        out.push((term, depth));
    }
    out
}

fn rewrite_occurrences(
    subst: &mut Subst,
    rule: &Rule,
    t: &Term,
    which: Which,
    span: Span,
) -> Result<(Option<Thm>, usize)> {
    let all = which == Which::All;
    let subterms = |t: &Term| match which {
        Which::LeftmostFirst => reading_order(t),
        _ => subterms(t).collect::<Vec<_>>(),
    };
    let is_numeral = |t: &Term| {
        let mut t = t;
        while let Some((_, x)) = t.as_app().filter(|(f, _)| f.is_const_named("succ")) {
            t = x;
        }
        t.is_const_named("zero")
    };
    // First pass: find the first match to instantiate metavariables.
    let try_match = |candidate: &Term| {
        let mut trial = subst.clone();
        trial.unify(&rule.lhs, candidate).then_some(trial)
    };
    let mut candidates = subterms(t);
    if which == Which::LeftmostFirst {
        // `1` is written `succ(0)` inside, but someone rewriting `succ(n)`
        // to `n + 1` does not mean the `1` that is already there.
        candidates.sort_by_key(|(term, _)| is_numeral(term));
    }
    let first = candidates.iter().find_map(|(term, _)| try_match(term));
    let Some(first) = first else {
        return Ok((None, 0));
    };
    *subst = first;
    let instantiated = subst.apply_thm(&rule.thm).map_err(kernel(span))?;
    let (lhs, rhs_term) = instantiated.concl().dest_eq().expect("equation");
    if all && subterms(rhs_term).iter().any(|(term, _)| term == lhs) {
        return Err(Diagnostic::new(
            span,
            format!("`rewrite all` would loop: the replacement `{rhs_term}` contains `{lhs}`"),
        ));
    }
    // Unification fixes one instance. Count just that instance, even when
    // other subterms would also unify with the original schematic rule.
    let found = subterms(t);
    let mut depths = found
        .iter()
        .filter_map(|(term, depth)| (term == lhs).then_some(*depth));
    let Some(depth) = depths.next() else {
        return Ok((None, 0));
    };
    let count = 1 + depths.count();
    let mut done = false;
    let stop = match which {
        Which::All => Stop::Never,
        Which::ShallowestFirst => Stop::AtDepth(depth),
        Which::LeftmostFirst => Stop::AfterFirst,
    };
    let conv = replace_instances(t, lhs, &instantiated, stop, &mut done).map_err(kernel(span))?;
    Ok((conv, count))
}

/// Shallowest first, with the function before the argument on ties.
/// The rightmost `k` in `f(k) = k` comes before the one inside `f(k)`.
fn subterms(t: &Term) -> impl Iterator<Item = (Term, usize)> {
    let mut queue = VecDeque::from([(t.clone(), 0)]);
    std::iter::from_fn(move || {
        let (term, depth) = queue.pop_front()?;
        match term.view() {
            TermView::App(f, x) => {
                queue.push_back((f.clone(), depth + 1));
                queue.push_back((x.clone(), depth + 1));
            }
            TermView::Lam(..) => {
                let (_, body) = term.open_fresh(&BTreeSet::new()).expect("lambda");
                queue.push_back((body, depth + 1));
            }
            _ => {}
        }
        Some((term, depth))
    })
}

fn find_first_match(subst: &Subst, rule: &Rule, t: &Term) -> Option<Subst> {
    subterms(t).find_map(|(candidate, _)| {
        let mut trial = subst.clone();
        trial.unify(&rule.lhs, &candidate).then_some(trial)
    })
}

/// Rewrites matches until `stop`, never descending into a replacement.
fn replace_instances(
    t: &Term,
    lhs: &Term,
    equation: &Thm,
    stop: Stop,
    done: &mut bool,
) -> hol_kernel::Result<Option<Thm>> {
    if *done {
        return Ok(None);
    }
    if t == lhs && !matches!(stop, Stop::AtDepth(depth) if depth > 0) {
        *done = !matches!(stop, Stop::Never);
        return Ok(Some(equation.clone()));
    }
    let inside = match stop {
        Stop::AtDepth(0) => return Ok(None),
        Stop::AtDepth(depth) => Stop::AtDepth(depth - 1),
        other => other,
    };
    crate::conv::rewrite_children(t, |child| {
        replace_instances(child, lhs, equation, inside, done)
    })
}

/// Beta-normalizes a goal's statement for display.
pub fn tidy(term: &Term) -> Term {
    term.beta_normalize()
}
