//! The browser-facing analysis: one call that returns declarations,
//! diagnostics, per-theorem goal snapshots with explanations, and the
//! theorem library; plus speculative tactic hints for a cursor line.

use serde::Serialize;

use hol_elab::{print_term, Env, Status};
use hol_kernel::{Name, Term, TermView};
use hol_syntax::{parse_file, Command};
use hol_tactics::Goal;

use crate::paper::{paper_proof, split_arm, Paragraph};
use crate::{Decl, DeclStatus, Diag, FileSystem, GoalView, Options, Session, Severity};

#[derive(Clone, Debug, Serialize)]
pub struct StepView {
    pub line: u32,
    pub end_line: u32,
    pub text: String,
    pub explanation: String,
    pub after: Vec<GoalView>,
    /// Incoming goals for a sorry or admit, including nested placeholders.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub placeholder: Option<Vec<GoalView>>,
    /// The kernel rules this tactic ran, once the proof is finished:
    /// `imp_intro`, or `and_left ×2` when a rule ran more than once.
    pub rules: Vec<String>,
    /// How many equational and bookkeeping kernel rules ran as well.
    pub equational_rules: u64,
    /// Trust that entered the proof at this step: `classical`, `sorry`,
    /// or `axiom name`.
    pub introduces: Vec<String>,
}

#[derive(Clone, Debug, Serialize)]
pub struct TheoremView {
    pub name: String,
    pub line: u32,
    pub end_line: u32,
    pub initial: Vec<GoalView>,
    pub steps: Vec<StepView>,
    /// The proof in paragraphs, once it has no errors.
    pub paper: Vec<Paragraph>,
}

#[derive(Clone, Debug, Serialize)]
pub struct LibraryEntry {
    pub name: String,
    pub statement: String,
    pub status: String,
    pub is_imported: bool,
    /// False when the active policy forbids citing this theorem.
    pub allowed: bool,
}

/// The course rules in force, for the UI to show next to the editor.
#[derive(Clone, Debug, Serialize)]
pub struct RulesView {
    /// The section the rules came from, when they came from one.
    pub section: Option<String>,
    /// The only tactics available, when the policy lists them.
    pub tactics_available: Option<Vec<String>>,
    pub tactics_denied: Vec<String>,
    pub restricts_theorems: bool,
    pub deny_sorry: bool,
    pub deny_classical: bool,
    pub arithmetic_by_hand: bool,
    pub advisory: bool,
}

#[derive(Clone, Debug, Serialize)]
pub struct Analysis {
    pub ok: bool,
    pub tier: String,
    pub mode: String,
    pub declarations: Vec<Decl>,
    pub diagnostics: Vec<Diag>,
    pub violations: Vec<String>,
    pub theorems: Vec<TheoremView>,
    pub library: Vec<LibraryEntry>,
    pub assignment: Option<crate::AssignmentReport>,
    /// Present when the active policy restricts anything.
    pub rules: Option<RulesView>,
}

#[derive(Clone, Debug, Serialize)]
pub struct Hint {
    pub tactic: String,
    /// Replace a placeholder on the cursor line instead of inserting after it.
    pub replace: bool,
    /// Indented tactic, with placeholders for any new subgoals when replacing.
    pub insertion: String,
    pub description: String,
    pub closes_goal: bool,
}

fn source_lines(source: &str, span_line: u32, end_line: u32) -> String {
    source
        .lines()
        .skip(span_line.saturating_sub(1) as usize)
        .take((end_line.saturating_sub(span_line) + 1) as usize)
        .map(str::trim)
        .collect::<Vec<_>>()
        .join(" ")
}

/// Runs a check and packages everything the UI needs.
pub fn analyze(
    fs: &dyn FileSystem,
    opts: Options,
    path: Option<&str>,
    source: &str,
    manifest: Option<&crate::Manifest>,
) -> Analysis {
    let result = Session::new(fs, opts).check(path, source);
    let policy = &result.policy;
    let assignment = manifest.map(|m| crate::check_manifest(&result, m));
    let rules = policy.has_rules().then(|| RulesView {
        section: policy.section.clone(),
        tactics_available: policy.available_tactics(),
        tactics_denied: policy.deny_tactics.clone(),
        restricts_theorems: policy.restricts_theorems(),
        deny_sorry: policy.deny_sorry,
        deny_classical: policy.deny_classical,
        arithmetic_by_hand: policy.arithmetic_by_hand,
        advisory: policy.advisory,
    });
    let mut theorems = Vec::new();
    for (name, (span, steps)) in &result.steps {
        let initial = steps
            .iter()
            .min_by_key(|s| s.span.line)
            .map(|s| s.before.iter().map(|g| result.render_goal(g)).collect())
            .unwrap_or_default();
        let mut views = Vec::new();
        for step in steps {
            let mut text = source_lines(source, step.span.line, step.span.line);
            // `| zero => refl` has its first tactic on the line of the case.
            if let Some((_, tactic)) = split_arm(&text) {
                text = tactic.to_string();
            }
            let after: Vec<GoalView> = step.after.iter().map(|g| result.render_goal(g)).collect();
            let before: Vec<GoalView> = step.before.iter().map(|g| result.render_goal(g)).collect();
            let explanation = explain_step(&text, &before, &after, policy.arithmetic_by_hand);
            let kernel = result
                .derivations
                .get(name)
                .map(|derivation| kernel_view(derivation, step.span))
                .unwrap_or_default();
            views.push(StepView {
                line: step.span.line,
                end_line: step.span.end_line,
                text,
                explanation,
                after,
                placeholder: step.placeholder.then_some(before),
                rules: kernel.rules,
                equational_rules: kernel.equational,
                introduces: kernel.introduces,
            });
        }
        // Citing an unfinished theorem does not make this proof unfinished.
        let finished = result.decls.iter().any(|decl| {
            decl.name == *name
                && !decl.is_imported
                && decl.status != DeclStatus::Failed
                && !decl.tactics.iter().any(|t| t == "sorry" || t == "admit")
        });
        theorems.push(TheoremView {
            paper: if finished {
                paper_proof(source, steps, |goal| result.render_goal(goal))
            } else {
                Vec::new()
            },
            name: name.clone(),
            line: span.line,
            end_line: span.end_line,
            initial,
            steps: views,
        });
    }
    theorems.sort_by_key(|t| t.line);
    let library = result
        .env
        .theorems()
        // The prelude's internal computation lemmas are not for browsing.
        .filter(|info| !info.name.as_str().starts_with("Nat."))
        .map(|info| LibraryEntry {
            name: info.name.to_string(),
            statement: print_term(&result.env, &info.statement),
            status: match info.status {
                Status::Accepted => "accepted",
                Status::Incomplete => "incomplete",
                Status::Axiom => "axiom",
            }
            .to_string(),
            is_imported: info.is_imported,
            allowed: !info.is_imported || policy.theorem_problem(info.name.as_str()).is_none(),
        })
        .collect();
    Analysis {
        ok: result.ok_with_assignment(assignment.as_ref()),
        tier: result.env.tier.name().to_string(),
        mode: match result.env.mode {
            hol_syntax::Mode::Constructive => "constructive",
            hol_syntax::Mode::Classical => "classical",
        }
        .to_string(),
        declarations: result.decls,
        diagnostics: result.diagnostics,
        violations: result.violations,
        theorems,
        library,
        assignment,
        rules,
    }
}

/// Kernel rules that only move equations and hypotheses around. They
/// are real rules, but not the ones a logic course teaches by name, so
/// views list them separately from the introduction and elimination
/// rules.
const EQUATIONAL_RULES: &[&str] = &[
    "assume",
    "add_hyp",
    "refl",
    "sym",
    "trans",
    "mk_comb",
    "abs",
    "beta",
    "eta",
    "eq_mp",
    "inst",
    "inst_type",
];

/// What the kernel did for one tactic, for display.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct KernelView {
    /// Logical rules, with repeats counted: `imp_intro`, `and_left ×2`.
    pub rules: Vec<String>,
    /// How many equational and bookkeeping rules ran as well.
    pub equational: u64,
    /// Trust that entered the proof here: `classical`, `sorry`,
    /// `axiom name`.
    pub introduces: Vec<String>,
}

/// The kernel's recording for the tactic at `span`.
pub fn kernel_view(
    derivation: &[hol_tactics::DerivationStep],
    span: hol_syntax::Span,
) -> KernelView {
    let mut counts: Vec<(&'static str, u64)> = Vec::new();
    let mut view = KernelView::default();
    for step in derivation.iter().filter(|step| step.span == span) {
        for (rule, times) in step.rules.iter() {
            if EQUATIONAL_RULES.contains(&rule) {
                view.equational += times;
                continue;
            }
            match counts.iter_mut().find(|(name, _)| *name == rule) {
                Some((_, count)) => *count += times,
                None => counts.push((rule, times)),
            }
        }
        if step.introduced.classical {
            view.introduces.push("classical".to_string());
        }
        if step.introduced.sorry {
            view.introduces.push("sorry".to_string());
        }
        for axiom in &step.introduced.axioms {
            view.introduces.push(format!("axiom {axiom}"));
        }
    }
    view.introduces.dedup();
    view.rules = counts
        .into_iter()
        .map(|(rule, count)| {
            if count == 1 {
                rule.to_string()
            } else {
                format!("{rule} ×{count}")
            }
        })
        .collect();
    view
}

/// One sentence about what a tactic did, from the goals before and after.
fn explain_step(text: &str, before: &[GoalView], after: &[GoalView], by_hand: bool) -> String {
    let head = text.split_whitespace().next().unwrap_or("");
    let rest = text
        .split_whitespace()
        .skip(1)
        .collect::<Vec<_>>()
        .join(" ");
    let target = before.first().map(|g| g.target.as_str()).unwrap_or("");
    let next = after.first().map(|g| g.target.as_str()).unwrap_or("");
    let closed = after.len() < before.len();
    // `rewrite e at h` and the like change a hypothesis, not the goal.
    if let ("rewrite" | "rw" | "unfold" | "simp", Some((what, name))) =
        (head, rest.rsplit_once(" at "))
    {
        let hyps = after.first().map_or(&[][..], |goal| &goal.hyps);
        if let Some((_, formula)) = hyps.iter().find(|(n, _)| n == name) {
            let action = match head {
                "unfold" => format!("Unfold `{what}`"),
                "simp" => "Simplify".to_string(),
                _ => format!("Rewrite with `{what}`"),
            };
            return format!("{action} in `{name}`, which now says `{formula}`.");
        }
    }
    match head {
        "intro" | "intros" => {
            if let Some(goal) = after.first() {
                if let Some((name, hyp)) = goal
                    .hyps
                    .last()
                    .filter(|(n, _)| rest.split_whitespace().any(|r| r == n))
                {
                    return format!(
                        "Assume `{hyp}` as `{name}`; the goal is now `{}`.",
                        goal.target
                    );
                }
                if let Some(var) = goal.vars.last() {
                    return format!(
                        "Fix an arbitrary `{var}`; the goal is now `{}`.",
                        goal.target
                    );
                }
            }
            format!("Introduce `{rest}`.")
        }
        "exact" => format!("`{rest}` proves `{target}` exactly, so this goal is done."),
        "apply" => {
            if closed {
                format!("`{rest}` proves `{target}` outright.")
            } else {
                let premises: Vec<String> = after
                    .iter()
                    .take(after.len() + 1 - before.len())
                    .map(|g| format!("`{}`", g.target))
                    .collect();
                format!(
                    "To prove `{target}` with `{rest}`, it suffices to prove {}.",
                    premises.join(" and ")
                )
            }
        }
        "split" => {
            let parts: Vec<String> = after
                .iter()
                .take(2)
                .map(|g| format!("`{}`", g.target))
                .collect();
            format!("Prove both parts separately: {}.", parts.join(" and "))
        }
        "left" => format!("Choose the left side of the disjunction and prove `{next}`."),
        "right" => format!("Choose the right side of the disjunction and prove `{next}`."),
        "cases" => format!("Case analysis on `{}`.", rest.trim_end_matches(" with")),
        "induction" => {
            let mut words = rest.split_whitespace();
            format!(
                "Induction on `{}`: prove the statement for each way to build it, assuming it for the smaller one.",
                words.next().unwrap_or("")
            )
        }
        "strong_induction" => format!(
            "Strong induction on `{}`: prove the statement, assuming it for every smaller number.",
            rest.split_whitespace().next().unwrap_or("")
        ),
        "obtain" => format!("Unpack `{}` into its parts.", rest),
        "exists" | "use" => format!("Use `{rest}` as the witness; now prove `{next}`."),
        "refl" | "rfl" if by_hand => {
            "Both sides are the same expression, so this goal is done.".to_string()
        }
        "refl" | "rfl" => {
            "Both sides are equal after computation, so this goal is done.".to_string()
        }
        "rewrite" | "rw" => format!("Rewrite with `{rest}`; the goal becomes `{next}`."),
        "unfold" => format!("Unfold `{rest}`; the goal becomes `{next}`."),
        "simp" => format!("Simplify by computing definitions; the goal becomes `{next}`."),
        "trivial" => "The goal is `True`, which holds outright.".to_string(),
        "decide" => {
            "The goal has no unknowns, and evaluating it gives `True`, so it is done.".to_string()
        }
        "arith" => "Adding up the equations and inequalities in the context gives this goal, so it is done."
            .to_string(),
        "auto" => "Routine logic closes this goal: taking the hypotheses apart and putting them together."
            .to_string(),
        "assumption" => format!("A hypothesis already states `{target}`."),
        "contradiction" => "The hypotheses are contradictory, so anything follows.".to_string(),
        "exfalso" => "It suffices to derive a contradiction: the goal becomes `False`.".to_string(),
        "by_cases" => format!(
            "Classically, consider both the case where {} holds and the case where it fails.",
            rest.split(':').nth(1).map(str::trim).unwrap_or(&rest)
        ),
        "by_contra" => format!("Suppose `{target}` is false and derive a contradiction."),
        "have" => format!("Establish the intermediate fact `{}`.", rest),
        "show" => format!("Restate the goal as `{rest}`."),
        "sorry" | "admit" => "This goal is left unproved.".to_string(),
        "revert" => format!("Move `{rest}` back into the goal as a premise."),
        _ => format!("The goal becomes `{next}`."),
    }
}

/// Candidate tactics from the shape of a goal.
fn candidates(goal: &Goal, env: &Env) -> Vec<(String, String)> {
    let mut out = Vec::new();
    let target = &goal.target;
    let taken = goal.taken_names();
    let fresh = |base: &str| {
        let mut name = base.to_owned();
        let mut i = 1;
        while taken.contains(&Name::new(&name)) {
            i += 1;
            name = format!("{base}{i}");
        }
        name
    };
    if let Some(TermView::Lam(var, _, _)) = target.dest_forall().map(Term::view) {
        out.push((
            format!("intro {}", fresh(var.as_str())),
            "fix an arbitrary element".to_string(),
        ));
    } else if target.dest_imp().is_some() {
        out.push((
            format!("intro {}", fresh("h")),
            "assume the premise".to_string(),
        ));
    }
    out.push(("split".to_string(), "prove both parts".to_string()));
    out.push(("left".to_string(), "prove the left side".to_string()));
    out.push(("right".to_string(), "prove the right side".to_string()));
    out.push((
        "refl".to_string(),
        "both sides compute to the same term".to_string(),
    ));
    out.push(("trivial".to_string(), "the goal holds outright".to_string()));
    if goal.vars.is_empty() && goal.hyps.is_empty() {
        out.push((
            "decide".to_string(),
            "the goal has no unknowns: evaluate it".to_string(),
        ));
    }
    out.push((
        "arith".to_string(),
        "it follows from the hypotheses by arithmetic".to_string(),
    ));
    out.push((
        "assumption".to_string(),
        "a hypothesis matches the goal".to_string(),
    ));
    out.push((
        "contradiction".to_string(),
        "the hypotheses contradict each other".to_string(),
    ));
    if target.dest_exists().is_some() {
        for var in &goal.vars {
            if let Some((name, _)) = var.as_free() {
                out.push((
                    format!("exists {name}"),
                    format!("use `{name}` as the witness"),
                ));
            }
        }
    }
    for (name, hyp) in &goal.hyps {
        out.push((format!("exact {name}"), format!("`{name}` proves the goal")));
        out.push((
            format!("apply {name}"),
            format!("reduce the goal through `{name}`"),
        ));
        if hyp.dest_and().is_some() || hyp.dest_iff().is_some() {
            out.push((
                format!("exact {name}.left"),
                format!("the left part of `{name}`"),
            ));
            out.push((
                format!("exact {name}.right"),
                format!("the right part of `{name}`"),
            ));
            out.push((
                format!(
                    "cases {name} with\n| intro {} {} =>\n    sorry",
                    fresh("hl"),
                    fresh("hr")
                ),
                format!("split `{name}` into its parts"),
            ));
        }
        if hyp.dest_or().is_some() {
            out.push((
                format!(
                    "cases {name} with\n| left {} =>\n    sorry\n| right {} =>\n    sorry",
                    fresh("hl"),
                    fresh("hr")
                ),
                format!("case analysis on `{name}`"),
            ));
        }
        if hyp.dest_exists().is_some() {
            out.push((
                format!(
                    "cases {name} with\n| intro {} {} =>\n    sorry",
                    fresh("w"),
                    fresh("hw")
                ),
                format!("name the witness in `{name}`"),
            ));
        }
    }
    // Strip only leading premises. An implication inside a conjunction
    // or a quantifier belongs to the conclusion.
    let Some((head, _)) = target.strip_app().0.as_const() else {
        return out;
    };
    for info in env.theorems().filter(|info| !info.is_internal()) {
        let mut conclusion = &info.statement;
        while let Some((_, next)) = conclusion.dest_imp() {
            conclusion = next;
        }
        if conclusion.strip_app().0.is_const_named(head.as_str())
            && conclusion.dest_iff().is_some() == target.dest_iff().is_some()
        {
            let description = if info.is_imported {
                format!("use the library theorem `{}`", info.name)
            } else {
                format!("use `{}`, proved earlier in this file", info.name)
            };
            out.push((format!("apply {}", info.name), description));
        }
        if out.len() > 40 {
            break;
        }
    }
    out
}

/// Compare the atoms of the terms, keeping names and types intact.
fn same_symbols(a: &Term, b: &Term) -> bool {
    fn atoms<'a>(term: &'a Term, out: &mut Vec<&'a Term>) {
        match term.view() {
            TermView::App(f, x) => {
                atoms(f, out);
                atoms(x, out);
            }
            TermView::Lam(_, _, body) => atoms(body, out),
            _ => out.push(term),
        }
    }
    let mut left = Vec::new();
    let mut right = Vec::new();
    atoms(a, &mut left);
    atoms(b, &mut right);
    left.sort_unstable();
    right.sort_unstable();
    left == right
}

/// Tactic hints for the goal at `line`, verified by running each
/// candidate on the actual proof state: a candidate is offered only if
/// the tactic runs without an error at the requested insertion point.
pub fn hints(
    fs: &dyn FileSystem,
    opts: Options,
    path: Option<&str>,
    source: &str,
    line: u32,
) -> Vec<Hint> {
    // The active theorem can only use its prefix. Check that once, then
    // replay just this theorem for each insertion, including nested blocks.
    let parsed = parse_file(source);
    let commands = &parsed.file.commands;
    let Some(index) = commands.iter().position(|cmd| {
        matches!(cmd, Command::Theorem { span, .. } if (span.line..=span.end_line).contains(&line))
    }) else {
        return Vec::new();
    };
    let span = commands[index].span();
    let mut prefix = Session::new(fs, opts);
    prefix.check_root(path, &commands[..index]);
    // Preserve the tier selected by a logic directive in the prefix.
    prefix.opts.tier = None;
    let check = |text: &str| {
        Session::with_env(fs, prefix.opts.clone(), prefix.env.clone()).check(path, text)
    };
    let line = line - span.line + 1;
    let lines: Vec<_> = source
        .lines()
        .skip((span.line - 1) as usize)
        .take((span.end_line - span.line + 1) as usize)
        .collect();
    let result = check(&lines.join("\n"));
    let Some((theorem, goals, indent, replace)) = result.cursor(line) else {
        return Vec::new();
    };
    let Some(goal) = goals.first() else {
        return Vec::new();
    };
    let padding = " ".repeat(indent);
    // Probe immediately before a placeholder. Keeping it during the trial
    // lets an intermediate tactic leave goals for the student to finish.
    let line = line - u32::from(replace);
    let (before, after) = lines.split_at((line as usize).min(lines.len()));
    let before = before.join("\n");
    let after = after.join("\n");
    let mut hints = Vec::new();
    let mut seen = std::collections::BTreeSet::new();
    for (tactic, description) in candidates(goal, &prefix.env) {
        if !seen.insert(tactic.clone()) {
            continue;
        }
        let inserted: Vec<_> = tactic.lines().map(|l| format!("{padding}{l}")).collect();
        let mut insertion = inserted.join("\n");
        let candidate_source = format!("{before}\n{insertion}\n{after}\n");
        let trial = check(&candidate_source);
        let first_inserted = line + 1;
        let last_inserted = line + inserted.len() as u32;
        let errors_at_insert = trial.diagnostics.iter().any(|d| {
            d.severity == Severity::Error && d.line >= first_inserted && d.line <= last_inserted
        });
        if errors_at_insert {
            continue;
        }
        // The tactic must have run: the theorem's steps must include it.
        let Some(step) = trial
            .steps
            .get(theorem)
            .and_then(|(_, steps)| steps.iter().find(|s| s.span.line == first_inserted))
        else {
            continue;
        };
        // A step that only reorders the goal (commutativity, symmetry) is
        // worth suggesting when the reordered goal is a hypothesis, and
        // is a detour otherwise.
        let detour = step.after.len() == step.before.len()
            && step.after.first().is_some_and(|after| {
                after.target != goal.target
                    && same_symbols(&after.target, &goal.target)
                    && !after.hyps.iter().any(|(_, hyp)| *hyp == after.target)
            });
        if detour {
            continue;
        }
        if replace {
            // Preserve sibling goals and their proofs. A suggestion such as
            // split replaces one hole with two, while exact leaves none.
            let new_goals = step.after.len().saturating_sub(step.before.len() - 1);
            for _ in 0..new_goals {
                insertion.push_str(&format!("\n{padding}sorry"));
            }
        }
        hints.push(Hint {
            tactic,
            replace,
            insertion,
            description,
            closes_goal: step.after.len() < step.before.len(),
        });
        if hints.len() >= 8 {
            break;
        }
    }
    hints
}
