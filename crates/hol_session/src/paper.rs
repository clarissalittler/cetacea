//! A finished proof as the paragraphs a person would write on paper.
//!
//! Each tactic becomes a sentence in terms of what is known and what is
//! left to show, not of the tactic, and the cases of a block become
//! labelled paragraphs.

use serde::Serialize;

use hol_tactics::StepRecord;

use crate::GoalView;

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Paragraph {
    /// How many cases or side proofs this paragraph is inside of.
    pub depth: usize,
    pub text: String,
}

struct Step {
    line: usize,
    col: usize,
    text: String,
    before: Vec<GoalView>,
    after: Vec<GoalView>,
}

/// Where the source line `| zero =>` or `| left h => tac` has its arrow.
pub(crate) fn split_arm(line: &str) -> Option<(&str, &str)> {
    let rest = line.trim().strip_prefix('|')?;
    let (pattern, tactic) = rest.split_once("=>")?;
    Some((pattern.trim(), tactic.trim()))
}

pub fn paper_proof(
    source: &str,
    steps: &[StepRecord],
    render: impl Fn(&hol_tactics::Goal) -> GoalView,
) -> Vec<Paragraph> {
    let lines: Vec<&str> = source.lines().collect();
    let mut views: Vec<Step> = steps
        .iter()
        .map(|step| {
            let line = step.span.line.saturating_sub(1) as usize;
            let whole = lines.get(line).copied().unwrap_or("");
            let col = step.span.col.saturating_sub(1) as usize;
            let text: String = whole.chars().skip(col).collect();
            Step {
                line,
                col,
                text: text.trim().to_string(),
                before: step.before.iter().map(&render).collect(),
                after: step.after.iter().map(&render).collect(),
            }
        })
        .collect();
    views.sort_by_key(|step| (step.line, step.col));
    let mut writer = Writer {
        lines: &lines,
        steps: &views,
        out: Vec::new(),
    };
    writer.block(0, views.len(), 0, "");
    writer.out.retain(|paragraph| !paragraph.text.is_empty());
    writer.out
}

struct Writer<'a> {
    lines: &'a [&'a str],
    steps: &'a [Step],
    out: Vec<Paragraph>,
}

impl Writer<'_> {
    /// The steps `from..to`, which all belong to one block, after `opening`.
    fn block(&mut self, from: usize, to: usize, depth: usize, opening: &str) {
        self.out.push(Paragraph {
            depth,
            text: opening.to_string(),
        });
        let Some(first) = self.steps.get(from) else {
            return;
        };
        // `h : P := by arith` starts further right than its own block.
        let base = first.col;
        let mut i = from;
        let mut waiting = first.before.len();
        // For `by_cases`: how many goals are left when its second case
        // starts, and what that case supposes.
        let mut second: Vec<(usize, String)> = Vec::new();
        while i < to {
            let step = &self.steps[i];
            let mut end = i + 1;
            while end < to && (self.steps[end].line == step.line || self.steps[end].col > base) {
                end += 1;
            }
            if step.before.len() < waiting {
                let left = code(target(&step.before));
                let text = match second
                    .iter()
                    .position(|(goals, _)| *goals == step.before.len())
                {
                    Some(at) => format!("Now suppose {}. We show {left}.", second.remove(at).1),
                    None => format!("It remains to show {left}."),
                };
                self.out.push(Paragraph { depth, text });
            }
            waiting = step.before.len();
            if word(&step.text, 0) == "by_cases" && step.after.len() > step.before.len() {
                let (_, other) = new_facts(step.before.first(), &step.after[1]);
                second.push((step.after.len() - 1, formulas(&other)));
            }
            let nested = end > i + 1;
            let goal = target(&step.before);
            let stated = self
                .out
                .iter()
                .rfind(|paragraph| !paragraph.text.is_empty())
                .is_some_and(|paragraph| paragraph.text.ends_with(&format!("{}.", code(goal))));
            let fact = known_formula(step).filter(|_| nested);
            let just_said = fact.is_some_and(|fact| {
                self.out
                    .iter()
                    .rfind(|paragraph| !paragraph.text.is_empty())
                    .is_some_and(|paragraph| paragraph.text.ends_with(&format!("{}.", code(fact))))
            });
            if just_said {
                self.say("We take the cases in turn.");
            } else {
                self.say(&match short(step).filter(|_| stated && !nested) {
                    Some(text) => text,
                    None => sentence(step, nested),
                });
            }
            if nested {
                let start = self.out.len();
                self.inside(step, i + 1, end, depth);
                // A short proof of a claim stays in the paragraph.
                if word(&step.text, 0) == "have"
                    && self.out[start..]
                        .iter()
                        .filter(|p| !p.text.is_empty())
                        .count()
                        == 1
                {
                    let inner = self.out.drain(start..).map(|p| p.text).collect::<String>();
                    self.say(&inner);
                    i = end;
                    continue;
                }
                if end < to && step.after.len() >= step.before.len() {
                    self.out.push(Paragraph {
                        depth,
                        text: String::new(),
                    });
                }
            }
            i = end;
        }
    }

    /// The arms of `cases` and `induction`, or the proof of a `have`.
    fn inside(&mut self, parent: &Step, from: usize, to: usize, depth: usize) {
        let head = word(&parent.text, 0).to_string();
        let mut starts: Vec<(usize, String)> = Vec::new();
        let mut last = None;
        for i in from..to {
            let step = &self.steps[i];
            // The nearest arm heading above this step, at this block's level.
            let arm = (parent.line + 1..=step.line).rev().find(|&n| {
                split_arm(self.lines[n]).is_some() && indent(self.lines[n]) <= parent.col
            });
            if arm.is_some() && arm != last {
                let pattern = split_arm(self.lines[arm.unwrap()]).unwrap().0;
                starts.push((i, pattern.to_string()));
                last = arm;
            }
        }
        if starts.is_empty() {
            self.block(from, to, depth + 1, "");
            return;
        }
        let count = starts.len();
        for (n, (start, pattern)) in starts.iter().enumerate() {
            let end = starts.get(n + 1).map_or(to, |next| next.0);
            let inner = &self.steps[*start].before;
            let opening = arm_opening(&head, n, count, pattern, &parent.before, inner);
            self.block(*start, end, depth + usize::from(count > 1), &opening);
        }
    }

    fn say(&mut self, text: &str) {
        let Some(paragraph) = self.out.last_mut() else {
            return;
        };
        if text.is_empty() {
            return;
        }
        if !paragraph.text.is_empty() {
            paragraph.text.push(' ');
        }
        paragraph.text.push_str(text);
    }
}

fn indent(line: &str) -> usize {
    line.len() - line.trim_start().len()
}

fn word(text: &str, n: usize) -> &str {
    text.split_whitespace().nth(n).unwrap_or("")
}

fn code(formula: &str) -> String {
    format!("`{formula}`")
}

/// "We show ..." for the goal that is left.
fn we_show(formula: &str) -> String {
    if formula == "False" {
        "We look for a contradiction.".to_string()
    } else {
        format!("We show {}.", code(formula))
    }
}

fn target(goals: &[GoalView]) -> &str {
    goals.first().map_or("", |goal| goal.target.as_str())
}

fn join(items: &[String]) -> String {
    match items {
        [] => String::new(),
        [one] => one.clone(),
        [all @ .., last] => format!("{} and {last}", all.join(", ")),
    }
}

/// `x : Int` and `y : Int` as "Let `x` and `y` be integers."
fn let_be(vars: &[&String]) -> String {
    let mut groups: Vec<(&str, Vec<String>)> = Vec::new();
    for var in vars {
        let (name, ty) = var.split_once(':').unwrap_or((var, ""));
        let ty = ty.trim();
        match groups.last_mut().filter(|(last, _)| *last == ty) {
            Some((_, names)) => names.push(code(name.trim())),
            None => groups.push((ty, vec![code(name.trim())])),
        }
    }
    groups
        .iter()
        .map(|(ty, names)| {
            let one = names.len() == 1;
            let what = match (*ty, one) {
                ("Int", true) => "any integer".to_string(),
                ("Int", false) => "any integers".to_string(),
                ("Nat", true) => "any natural number".to_string(),
                ("Nat", false) => "any natural numbers".to_string(),
                ("Real", true) => "any real number".to_string(),
                ("Real", false) => "any real numbers".to_string(),
                ("Obj", true) => "any object".to_string(),
                ("Obj", false) => "any objects".to_string(),
                ("", _) => "arbitrary".to_string(),
                (set, true) if set.starts_with("Set ") => "any set".to_string(),
                (set, false) if set.starts_with("Set ") => "any sets".to_string(),
                (other, _) => format!("arbitrary, of type `{other}`"),
            };
            format!("Let {} be {what}.", join(names))
        })
        .collect::<Vec<_>>()
        .join(" ")
}

/// What `after` knows that `before` did not.
fn new_facts<'a>(
    before: Option<&GoalView>,
    after: &'a GoalView,
) -> (Vec<&'a String>, Vec<&'a (String, String)>) {
    let old_vars: &[String] = before.map_or(&[], |goal| &goal.vars);
    let old_hyps: &[(String, String)] = before.map_or(&[], |goal| &goal.hyps);
    (
        after
            .vars
            .iter()
            .filter(|var| !old_vars.contains(var))
            .collect(),
        after
            .hyps
            .iter()
            .filter(|hyp| !old_hyps.contains(hyp))
            .collect(),
    )
}

fn formulas(hyps: &[&(String, String)]) -> String {
    join(
        &hyps
            .iter()
            .map(|(_, formula)| code(formula))
            .collect::<Vec<_>>(),
    )
}

/// `x : Int` and `P(x)` as "`x` with `P(x)`".
fn names_with(vars: &[&String], hyps: &[&(String, String)]) -> String {
    let names: Vec<String> = vars
        .iter()
        .map(|var| code(var.split(':').next().unwrap_or(var).trim()))
        .collect();
    if hyps.is_empty() {
        join(&names)
    } else {
        format!("{} with {}", join(&names), formulas(hyps))
    }
}

/// The start of one case.
fn arm_opening(
    head: &str,
    n: usize,
    count: usize,
    pattern: &str,
    before: &[GoalView],
    inner: &[GoalView],
) -> String {
    let Some(goal) = inner.first() else {
        return String::new();
    };
    let show = we_show(&goal.target);
    let (vars, hyps) = new_facts(before.first(), goal);
    let changed = before
        .first()
        .is_none_or(|outer| outer.target != goal.target);
    if head == "induction" {
        let (ih, given): (Vec<_>, Vec<_>) = hyps
            .into_iter()
            .partition(|(name, _)| pattern.split_whitespace().skip(1).any(|p| p == name));
        let _ = given;
        return if ih.is_empty() {
            format!("**Base case.** {show}")
        } else {
            let lets = if vars.is_empty() {
                String::new()
            } else {
                format!("{} ", let_be(&vars))
            };
            format!(
                "**Induction step.** {lets}Suppose {}, which is the induction hypothesis. {show}",
                formulas(&ih)
            )
        };
    }
    let mut text = if count > 1 {
        format!("**Case {}.**", n + 1)
    } else {
        String::new()
    };
    let mut add = |part: String| {
        if !text.is_empty() {
            text.push(' ');
        }
        text.push_str(&part);
    };
    if count == 1 {
        if !hyps.is_empty() {
            if vars.is_empty() {
                add(format!("So we have {}.", formulas(&hyps)));
            } else {
                add(format!("So there is some {}.", names_with(&vars, &hyps)));
            }
        }
        return text;
    }
    match word(pattern, 0) {
        "zero" => add(show),
        "succ" => {
            if !vars.is_empty() {
                add(let_be(&vars));
            }
            add(show);
        }
        _ => {
            if !hyps.is_empty() {
                add(format!("Suppose {}.", formulas(&hyps)));
            }
            if changed {
                add(show);
            }
        }
    }
    text
}

/// A fact as it is cited: by name for a theorem, by what it says for
/// something already known in this proof.
fn because(citation: &str, known: Option<&GoalView>) -> String {
    let name = citation
        .split_whitespace()
        .find(|word| !matches!(*word, "all" | "->" | "<-" | "←"))
        .unwrap_or("")
        .trim_start_matches("<-")
        .trim_matches(|c| "()[],".contains(c));
    let base = name.split('.').next().unwrap_or(name);
    let fact = known.and_then(|goal| goal.hyps.iter().find(|(n, _)| n == base));
    match fact {
        Some((_, formula)) => format!("since {}", code(formula)),
        None => format!("by {}", code(name)),
    }
}

fn capital(text: &str) -> String {
    let mut chars = text.chars();
    chars.next().map_or(String::new(), |first| {
        first.to_uppercase().chain(chars).collect()
    })
}

/// What `cases h` splits, when `h` is something known.
fn known_formula(step: &Step) -> Option<&str> {
    let subject = step.text.strip_prefix("cases ")?.trim_end_matches("with");
    let goal = step.before.first()?;
    let (_, formula) = goal.hyps.iter().find(|(name, _)| name == subject.trim())?;
    Some(formula)
}

/// How a step finishes a goal that the sentence before it has just stated.
fn short(step: &Step) -> Option<String> {
    if step.after.len() >= step.before.len() {
        return None;
    }
    let head = word(&step.text, 0);
    let rest = step.text[head.len()..].trim();
    let before = step.before.first();
    let goal = code(target(&step.before));
    let text = match head {
        "exact" | "apply" => {
            let cited = because(rest, before);
            if cited == format!("since {goal}") {
                "We know this already.".to_string()
            } else {
                format!("This holds {cited}.")
            }
        }
        "refl" | "rfl" => "Both sides are the same.".to_string(),
        "arith" => "This follows by algebra.".to_string(),
        "decide" => "Working it out shows that this is true.".to_string(),
        "assumption" => "We know this already.".to_string(),
        _ => return None,
    };
    Some(text)
}

/// One tactic as a sentence. `nested` says that its block follows.
fn sentence(step: &Step, nested: bool) -> String {
    let head = word(&step.text, 0);
    let rest = step.text[head.len()..].trim();
    let before = step.before.first();
    let after = step.after.first();
    let goal = target(&step.before);
    let next = target(&step.after);
    let closed = step.after.len() < step.before.len();
    if let ("rewrite" | "rw" | "unfold" | "simp" | "show", Some((what, name))) =
        (head, rest.rsplit_once(" at "))
    {
        let said = after.and_then(|g| g.hyps.iter().find(|(n, _)| n == name.trim()));
        if let Some((_, formula)) = said {
            return match head {
                "unfold" => format!("By definition, this means {}.", code(formula)),
                "simp" => format!("This simplifies to {}.", code(formula)),
                _ => format!("{}, {}.", capital(&because(what, before)), code(formula)),
            };
        }
    }
    match head {
        "intro" | "intros" => {
            let Some(goal) = after else {
                return String::new();
            };
            let (vars, hyps) = new_facts(before, goal);
            let mut parts = Vec::new();
            if !vars.is_empty() {
                parts.push(let_be(&vars));
            }
            if !hyps.is_empty() {
                parts.push(format!("Suppose {}.", formulas(&hyps)));
            }
            parts.push(we_show(next));
            parts.join(" ")
        }
        "exact" | "apply" if closed && goal == "False" => {
            format!("This is a contradiction, {}.", because(rest, before))
        }
        "exact" => {
            let cited = because(rest, before);
            if cited == format!("since {}", code(goal)) {
                format!("We already know {}.", code(goal))
            } else {
                format!("So {}, {cited}.", code(goal))
            }
        }
        "apply" if closed => format!("So {}, {}.", code(goal), because(rest, before)),
        "apply" => {
            let premises: Vec<String> = step
                .after
                .iter()
                .take(step.after.len() + 1 - step.before.len())
                .map(|g| code(&g.target))
                .collect();
            format!(
                "{}, it is enough to show {}.",
                capital(&because(rest, before)),
                join(&premises)
            )
        }
        "split" => {
            let parts: Vec<String> = step.after.iter().take(2).map(|g| code(&g.target)).collect();
            match parts.as_slice() {
                [first, second] => {
                    format!("There are two things to show: {first} and {second}. We start with {first}.")
                }
                _ => String::new(),
            }
        }
        "left" | "right" => format!("It is enough to show {}.", code(next)),
        "obtain" => {
            let Some(goal) = after else {
                return String::new();
            };
            let (vars, hyps) = new_facts(before, goal);
            let source = rest.split_once(":=").map_or("", |(_, from)| from.trim());
            let cited = capital(&because(source, before));
            if vars.is_empty() {
                return format!("{cited}, we have {}.", formulas(&hyps));
            }
            format!("{cited}, there is some {}.", names_with(&vars, &hyps))
        }
        "exists" | "use" if closed => format!("Taking {} shows {}.", code(rest), code(goal)),
        "exists" | "use" => format!("We take {}, and show {}.", code(rest), code(next)),
        "refl" | "rfl" => format!("Both sides of {} are the same, so it holds.", code(goal)),
        "trivial" | "assumption" => format!("So {}.", code(goal)),
        "decide" => format!("Working it out, {} is true.", code(goal)),
        "arith" if goal == "False" => "By algebra, this is a contradiction.".to_string(),
        "arith" => format!("By algebra, {}.", code(goal)),
        "auto" => format!("It follows that {}.", code(goal)),
        "rewrite" | "rw" => {
            let cited = capital(&because(rest, before));
            if closed {
                format!("{cited}, {} holds.", code(goal))
            } else {
                format!("{cited}, it is enough to show {}.", code(next))
            }
        }
        "unfold" | "show" | "change" => format!("By definition, we must show {}.", code(next)),
        "simp" if closed => format!("Simplifying shows {}.", code(goal)),
        "simp" => format!("Simplifying, we must show {}.", code(next)),
        "contradiction" => "What we know is contradictory, so this cannot happen.".to_string(),
        "exfalso" => "We show that this cannot happen, by finding a contradiction.".to_string(),
        "by_contra" => {
            let supposed = after
                .map(|goal| formulas(&new_facts(before, goal).1))
                .unwrap_or_default();
            format!("Suppose, for a contradiction, that {supposed}.")
        }
        "by_cases" => {
            let what = rest.split_once(':').map_or(rest, |(_, what)| what).trim();
            let what = what.strip_suffix(" with").unwrap_or(what);
            format!("Either {} or not. First suppose that it holds.", code(what))
        }
        "cases" if nested => {
            let subject = rest.trim_end_matches("with").trim();
            let fact =
                before.and_then(|g| g.hyps.iter().find(|(n, _)| n == subject).map(|(_, f)| f));
            match fact {
                Some(formula) => format!("We know {}.", code(formula)),
                None if subject.contains(['.', ' ']) => {
                    format!("There are cases, {}.", because(subject, before))
                }
                None => format!("We consider the cases for {}.", code(subject)),
            }
        }
        "induction" => format!("We use induction on {}.", code(word(rest, 0))),
        "strong_induction" => {
            let known = after
                .map(|goal| formulas(&new_facts(before, goal).1))
                .unwrap_or_default();
            format!(
                "We use strong induction on {}: suppose {known}. We show {}.",
                code(word(rest, 0)),
                code(next)
            )
        }
        "have" => {
            let (what, how) = rest.split_once(":=").unwrap_or((rest, ""));
            let new = after
                .map(|goal| new_facts(before, goal).1)
                .unwrap_or_default();
            let said = match new.first() {
                Some((_, formula)) => code(formula),
                None => code(what.split_once(':').map_or(what, |(_, said)| said).trim()),
            };
            let how = how.trim();
            if nested || how.starts_with("by") {
                format!("We claim that {said}.")
            } else {
                format!("{}, we get {said}.", capital(&because(how, before)))
            }
        }
        "sorry" | "admit" => "This part is not proved yet.".to_string(),
        "revert" | "calc" => String::new(),
        _ => format!("We must show {}.", code(next)),
    }
}
