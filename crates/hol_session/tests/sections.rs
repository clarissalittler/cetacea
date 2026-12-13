//! Course sections: allowed and disallowed tactics and theorems.

use hol_session::{
    analyze, hints, CheckResult, Course, DeclStatus, Options, Policy, Session, Severity, VirtualFs,
};

const LIB: &str = "theorem and_swap (P Q : Prop) : P /\\ Q -> Q /\\ P := by\n  intro h\n  split\n  exact h.right\n  exact h.left\n\ntheorem or_swap (P Q : Prop) : P \\/ Q -> Q \\/ P := by\n  intro h\n  cases h with\n  | left hp =>\n      right\n      exact hp\n  | right hq =>\n      left\n      exact hq\n";

fn fs() -> VirtualFs {
    let mut fs = VirtualFs::default();
    fs.add("lib.ctea", LIB);
    fs
}

fn check(source: &str, policy: Policy) -> CheckResult {
    let fs = fs();
    let opts = Options {
        policy,
        ..Options::default()
    };
    Session::new(&fs, opts).check(Some("hw.ctea"), source)
}

fn names(items: &[&str]) -> Vec<String> {
    items.iter().map(|s| s.to_string()).collect()
}

fn errors(result: &CheckResult) -> Vec<(u32, String)> {
    result
        .diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| (d.line, d.message.clone()))
        .collect()
}

#[test]
fn an_allow_list_reports_other_tactics_where_they_are_written() {
    let source = "theorem t (P Q : Prop) : P /\\ Q -> Q /\\ P := by\n  intro h\n  cases h with\n  | intro hp hq =>\n      split\n      exact hq\n      exact hp\n";
    let policy = Policy {
        allow_tactics: Some(names(&["intro", "exact", "split"])),
        section: Some("Week 1".to_string()),
        ..Policy::default()
    };
    let result = check(source, policy);
    assert_eq!(
        errors(&result),
        vec![(
            3,
            "`cases` is not available in the section `Week 1`".to_string()
        )]
    );
    let diag = &result.diagnostics[0];
    assert_eq!(
        diag.notes,
        vec!["tactics available here: intro, exact, split"]
    );
    // The proof is still a proof: the rule is about the course, not logic.
    assert_eq!(result.decls[0].status, DeclStatus::Accepted);
    assert!(!result.ok());
    assert_eq!(
        result.violations,
        vec!["theorem `t` uses `cases`, which the section `Week 1` does not allow"]
    );
    assert_eq!(result.located_violations, result.violations);
}

#[test]
fn nested_blocks_are_covered_and_sorry_stays_available() {
    let source = "theorem t (P Q : Prop) : P \\/ Q -> Q \\/ P := by\n  intro h\n  show Q \\/ P\n  cases h with\n  | left hp =>\n      have hq : Q \\/ P := by\n        simp\n        right\n        exact hp\n      exact hq\n  | right hq =>\n      sorry\n";
    let policy = Policy {
        allow_tactics: Some(names(&[
            "intro", "exact", "cases", "have", "left", "right", "show",
        ])),
        ..Policy::default()
    };
    let result = check(source, policy);
    assert_eq!(
        errors(&result),
        vec![(7, "`simp` is not available in this assignment".to_string())]
    );
    // `sorry` is governed by `deny_sorry`, not by the tactic list.
    assert_eq!(result.decls[0].status, DeclStatus::Incomplete);
}

#[test]
fn a_denied_tactic_stays_denied_even_when_listed() {
    let policy = Policy {
        allow_tactics: Some(names(&["intro", "exact", "simp"])),
        deny_tactics: names(&["simp"]),
        ..Policy::default()
    };
    let result = check(
        "theorem t (P : Prop) : P -> P := by\n  intro h\n  simp\n  exact h\n",
        policy,
    );
    assert_eq!(
        errors(&result),
        vec![(3, "`simp` is not allowed in this assignment".to_string())]
    );
    assert_eq!(
        result.diagnostics[0].notes,
        vec!["tactics available here: intro, exact"]
    );
}

#[test]
fn library_theorems_can_be_closed_while_local_ones_stay_open() {
    let source = "import lib.ctea\n\ntheorem mine (P Q : Prop) : P /\\ Q -> Q /\\ P := by\n  intro h\n  split\n  exact h.right\n  exact h.left\n\ntheorem uses_mine (A B : Prop) : A /\\ B -> B /\\ A := by\n  intro h\n  exact mine h\n\ntheorem uses_lib (A B : Prop) : A /\\ B -> B /\\ A := by\n  intro h\n  exact and_swap h\n";
    let policy = Policy {
        allow_theorems: Some(Vec::new()),
        ..Policy::default()
    };
    let result = check(source, policy);
    assert_eq!(
        errors(&result),
        vec![(
            15,
            "the theorem `and_swap` is not available in this assignment".to_string()
        )]
    );
    assert_eq!(
        result.violations,
        vec!["theorem `uses_lib` cites `and_swap`, which this assignment does not allow"]
    );
    let uses_lib = result.decls.iter().find(|d| d.name == "uses_lib").unwrap();
    assert_eq!(uses_lib.theorems, vec!["and_swap"]);
    let uses_mine = result.decls.iter().find(|d| d.name == "uses_mine").unwrap();
    assert!(uses_mine.theorems.is_empty());
}

#[test]
fn theorem_patterns_allow_and_deny() {
    let source = "import lib.ctea\n\ntheorem a (A B : Prop) : A /\\ B -> B /\\ A := by\n  intro h\n  exact and_swap h\n\ntheorem b (A B : Prop) : A \\/ B -> B \\/ A := by\n  intro h\n  exact or_swap {P := A; Q := B} h\n";
    let allow_and = Policy {
        allow_theorems: Some(names(&["and_*"])),
        ..Policy::default()
    };
    assert_eq!(
        errors(&check(source, allow_and)),
        vec![(
            9,
            "the theorem `or_swap` is not available in this assignment".to_string()
        )]
    );
    let deny_swap = Policy {
        deny_theorems: names(&["*_swap"]),
        ..Policy::default()
    };
    assert_eq!(errors(&check(source, deny_swap)).len(), 2);
    assert!(check(source, Policy::default()).ok());
}

#[test]
fn a_hypothesis_named_like_a_theorem_is_not_a_citation() {
    let source = "import lib.ctea\n\ntheorem t (A B : Prop) : (A /\\ B -> B /\\ A) -> A /\\ B -> B /\\ A := by\n  intro and_swap\n  intro h\n  exact and_swap h\n";
    let policy = Policy {
        allow_theorems: Some(Vec::new()),
        ..Policy::default()
    };
    let result = check(source, policy);
    assert!(result.ok(), "{:?}", errors(&result));
}

#[test]
fn a_failed_proof_still_reports_what_it_used() {
    let source = "import lib.ctea\n\ntheorem t (A B : Prop) : A /\\ B -> B /\\ A := by\n  intro h\n  simp\n  have k : B /\\ A := and_swap h\n";
    let policy = Policy {
        deny_tactics: names(&["simp"]),
        deny_theorems: names(&["and_swap"]),
        ..Policy::default()
    };
    let result = check(source, policy);
    assert_eq!(result.decls.last().unwrap().status, DeclStatus::Failed);
    let messages: Vec<String> = errors(&result).into_iter().map(|(_, m)| m).collect();
    assert!(messages
        .iter()
        .any(|m| m == "`simp` is not allowed in this assignment"));
    assert!(messages
        .iter()
        .any(|m| m == "the theorem `and_swap` is not allowed in this assignment"));
}

#[test]
fn advisory_rules_warn_without_failing() {
    let policy = Policy {
        deny_tactics: names(&["simp"]),
        advisory: true,
        ..Policy::default()
    };
    let result = check(
        "theorem t (P : Prop) : P -> P := by\n  intro h\n  simp\n  exact h\n",
        policy,
    );
    assert!(result.ok());
    assert!(result.violations.is_empty());
    assert!(result.diagnostics.iter().any(|d| {
        d.severity == Severity::Warning && d.message == "`simp` is not allowed in this assignment"
    }));
}

#[test]
fn sections_drive_a_whole_check() {
    let course = Course::parse(
        r#"{"title":"Demo","sections":[
            {"id":"rules","title":"Rules only","tier":"fol",
             "allow_tactics":["intro","exact","split"],"allow_theorems":[]},
            {"id":"library","title":"With the library","extends":"rules",
             "allow_tactics":["cases","left","right"],"allow_theorems":["and_*"]}
        ]}"#,
    )
    .unwrap();
    let source = "import lib.ctea\n\ntheorem t (A B : Prop) : A /\\ B -> B /\\ A := by\n  intro h\n  exact and_swap h\n";
    let early = check(source, course.resolve("rules").unwrap().policy);
    assert_eq!(
        errors(&early),
        vec![(
            5,
            "the theorem `and_swap` is not available in the section `Rules only`".to_string()
        )]
    );
    let later = check(source, course.resolve("library").unwrap().policy);
    assert!(later.ok(), "{:?}", errors(&later));
}

#[test]
fn hints_never_suggest_what_the_section_forbids() {
    let fs = fs();
    let source = "import lib.ctea\n\ntheorem t (A B : Prop) : A /\\ B -> B /\\ A := by\n  intro h\n  sorry\n";
    let open = Options::default();
    let all: Vec<String> = hints(&fs, open, Some("hw.ctea"), source, 4)
        .into_iter()
        .map(|h| h.tactic)
        .collect();
    assert!(all.iter().any(|t| t == "split"), "{all:?}");
    assert!(all.iter().any(|t| t.contains("and_swap")), "{all:?}");
    let restricted = Options {
        policy: Policy {
            allow_tactics: Some(names(&["intro", "exact", "apply", "cases"])),
            allow_theorems: Some(Vec::new()),
            ..Policy::default()
        },
        ..Options::default()
    };
    let some: Vec<String> = hints(&fs, restricted, Some("hw.ctea"), source, 4)
        .into_iter()
        .map(|h| h.tactic)
        .collect();
    assert!(!some.iter().any(|t| t == "split"), "{some:?}");
    assert!(!some.iter().any(|t| t.contains("and_swap")), "{some:?}");
}

#[test]
fn hints_skip_a_reordering_that_leads_nowhere() {
    let fs = fs();
    // With `h : A /\\ B`, swapping the goal `B /\\ A` reaches `h`.
    let useful = "import lib.ctea\n\ntheorem t (A B : Prop) : A /\\ B -> B /\\ A := by\n  intro h\n  sorry\n";
    let found = hints(&fs, Options::default(), Some("hw.ctea"), useful, 4);
    assert!(
        found.iter().any(|h| h.tactic == "apply and_swap"),
        "{found:?}"
    );
    // With `A` and `B` separately, swapping `A /\\ B` gets no closer.
    let detour = "import lib.ctea\n\ntheorem t (A B : Prop) : A -> B -> A /\\ B := by\n  intro ha hb\n  sorry\n";
    let found = hints(&fs, Options::default(), Some("hw.ctea"), detour, 4);
    assert!(found.iter().any(|h| h.tactic == "split"), "{found:?}");
    assert!(
        !found.iter().any(|h| h.tactic.contains("and_swap")),
        "{found:?}"
    );
}

#[test]
fn hints_say_when_a_theorem_comes_from_this_file() {
    let fs = fs();
    let source = "theorem mine (P Q : Prop) : P /\\ Q -> Q /\\ P := by\n  intro h\n  split\n  exact h.right\n  exact h.left\n\ntheorem t (A B : Prop) : A /\\ B -> B /\\ A := by\n  intro h\n  sorry\n";
    let found = hints(&fs, Options::default(), Some("hw.ctea"), source, 8);
    let hint = found
        .iter()
        .find(|h| h.tactic == "apply mine")
        .expect("apply mine");
    assert_eq!(hint.description, "use `mine`, proved earlier in this file");
}

#[test]
fn a_refused_tactic_is_not_also_given_advice() {
    let source = "theorem t (A B : Prop) : A /\\ B -> B /\\ A := by\n  intro h\n  simp\n  sorry\n";
    let policy = Policy {
        allow_tactics: Some(names(&["intro", "exact"])),
        ..Policy::default()
    };
    let refused = check(source, policy);
    let on_line_3: Vec<&str> = refused
        .diagnostics
        .iter()
        .filter(|d| d.line == 3)
        .map(|d| d.message.as_str())
        .collect();
    assert_eq!(on_line_3.len(), 1, "{on_line_3:?}");
    assert!(
        on_line_3[0].contains("`simp` is not available"),
        "{on_line_3:?}"
    );
    // Without the rule, the advice is still given.
    let open = check(source, Policy::default());
    assert!(
        open.diagnostics
            .iter()
            .any(|d| d.message.contains("did nothing")),
        "{:?}",
        open.diagnostics
            .iter()
            .map(|d| &d.message)
            .collect::<Vec<_>>()
    );
}

#[test]
fn the_analysis_describes_the_rules_and_marks_the_library() {
    let fs = fs();
    let policy = Policy {
        allow_tactics: Some(names(&["intro", "exact"])),
        allow_theorems: Some(names(&["and_*"])),
        section: Some("Week 2".to_string()),
        ..Policy::default()
    };
    let opts = Options {
        policy,
        ..Options::default()
    };
    let source =
        "import lib.ctea\n\ntheorem mine (P : Prop) : P -> P := by\n  intro h\n  exact h\n";
    let analysis = analyze(&fs, opts, Some("hw.ctea"), source, None);
    let rules = analysis.rules.expect("a restricting policy is described");
    assert_eq!(rules.section.as_deref(), Some("Week 2"));
    assert_eq!(rules.tactics_available, Some(names(&["intro", "exact"])));
    assert!(rules.restricts_theorems);
    let allowed = |name: &str| {
        analysis
            .library
            .iter()
            .find(|e| e.name == name)
            .map(|e| e.allowed)
    };
    assert_eq!(allowed("and_swap"), Some(true));
    assert_eq!(allowed("or_swap"), Some(false));
    assert_eq!(allowed("mine"), Some(true));
    let unrestricted = analyze(&fs, Options::default(), Some("hw.ctea"), source, None);
    assert!(unrestricted.rules.is_none());
}

// ---------------------------------------------------------------------
// The kernel's recording: which rules each tactic ran, and where
// classical reasoning or `sorry` entered.
// ---------------------------------------------------------------------

const CLASSICAL: &str = "mode classical\n\ntheorem lem (P : Prop) : P \\/ not P := by\n  by_cases h : P\n  left\n  exact h\n  right\n  exact h\n\ntheorem uses_lem (P : Prop) : not P \\/ P := by\n  cases lem {P := P} with\n  | left hp =>\n      right\n      exact hp\n  | right hn =>\n      left\n      exact hn\n\ntheorem unfinished (P Q : Prop) : P -> Q -> P /\\ Q := by\n  intro hp hq\n  split\n  exact hp\n  sorry\n\ntheorem leans (P Q : Prop) : P -> Q -> P /\\ Q := by\n  intro hp hq\n  exact unfinished hp hq\n";

#[test]
fn each_tactic_reports_the_kernel_rules_it_ran() {
    let analysis = analyze(&fs(), Options::default(), Some("hw.ctea"), CLASSICAL, None);
    let lem = analysis.theorems.iter().find(|t| t.name == "lem").unwrap();
    let step = |text: &str| lem.steps.iter().find(|s| s.text == text).unwrap();
    assert_eq!(
        step("by_cases h : P").rules,
        vec!["excluded_middle", "or_elim"]
    );
    assert_eq!(step("by_cases h : P").introduces, vec!["classical"]);
    assert_eq!(step("left").rules, vec!["or_left"]);
    assert!(step("left").introduces.is_empty());
    let unfinished = analysis
        .theorems
        .iter()
        .find(|t| t.name == "unfinished")
        .unwrap();
    let step = |text: &str| unfinished.steps.iter().find(|s| s.text == text).unwrap();
    assert_eq!(step("intro hp hq").rules, vec!["imp_intro ×2"]);
    assert_eq!(step("split").rules, vec!["and_intro"]);
    assert_eq!(step("sorry").introduces, vec!["sorry"]);
}

#[test]
fn refused_classical_reasoning_and_sorry_are_located() {
    let policy = Policy {
        deny_classical: true,
        deny_sorry: true,
        ..Policy::default()
    };
    let result = check(CLASSICAL, policy);
    let located: Vec<(u32, &str, &str)> = result
        .diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| (d.line, d.message.as_str(), d.notes[0].as_str()))
        .collect();
    assert_eq!(
        located,
        vec![
            (
                4,
                "classical reasoning enters the proof here, and this assignment asks for a constructive proof",
                "this step applies the law of excluded middle"
            ),
            (
                11,
                "classical reasoning enters the proof here, and this assignment asks for a constructive proof",
                "this step cites a theorem that was proved classically"
            ),
            (
                23,
                "the proof is unfinished here, and this assignment asks for complete proofs",
                "this step leaves a goal unproved"
            ),
            (
                27,
                "the proof is unfinished here, and this assignment asks for complete proofs",
                "this step cites a theorem whose own proof is unfinished"
            ),
        ]
    );
    // The summaries are still listed, and marked as already located.
    for summary in [
        "theorem `lem` uses classical reasoning",
        "theorem `unfinished` uses sorry",
        "theorem `leans` uses sorry",
    ] {
        assert!(result.violations.iter().any(|v| v == summary), "{summary}");
        assert!(result.located_violations.iter().any(|v| v == summary));
    }
}

#[test]
fn constructive_mode_points_at_the_classical_step() {
    let source = "mode classical\n\ntheorem lem (P : Prop) : P \\/ not P := by\n  by_cases h : P\n  left\n  exact h\n  right\n  exact h\n\nmode constructive\n\ntheorem t (P : Prop) : not P \\/ P := by\n  cases lem {P := P} with\n  | left hp =>\n      right\n      exact hp\n  | right hn =>\n      left\n      exact hn\n";
    let result = check(source, Policy::default());
    let error = result
        .diagnostics
        .iter()
        .find(|d| d.severity == Severity::Error)
        .unwrap();
    assert_eq!(error.line, 13);
    assert!(error
        .message
        .contains("uses classical reasoning, but the file is in constructive mode"));
    assert_eq!(
        error.notes[0],
        "this step cites a theorem that was proved classically"
    );
}

#[test]
fn hints_use_the_outer_connective_even_with_nested_implications() {
    let source = "\
theorem identity_and_true (P : Prop) : (P -> P) /\\ True := by
  split
  intro hp
  exact hp
  trivial
theorem use_pair (P : Prop) : (P -> P) /\\ True := by
  sorry
";
    let found = hints(&fs(), Options::default(), Some("hw.ctea"), source, 6);
    assert!(
        found
            .iter()
            .any(|h| h.tactic == "apply identity_and_true" && h.closes_goal),
        "{found:?}"
    );
}

#[test]
fn hints_inside_a_block_use_its_goals_and_indentation() {
    let source = "\
theorem t (A B : Prop) : A -> A /\\ A := by
  intro ha
  have helper : B -> A := by
    intro hb
    sorry
  sorry
";
    let found = hints(&fs(), Options::default(), Some("hw.ctea"), source, 4);
    assert!(
        found
            .iter()
            .any(|h| h.insertion == "    exact ha" && h.closes_goal),
        "{found:?}"
    );
}

#[test]
fn independent_glob_lists_intersect_on_actual_names_and_round_trip() {
    let allow = |patterns: &[&str]| Policy {
        allow_theorems: Some(names(patterns)),
        ..Policy::default()
    };
    let mut policy = allow(&["and_*", "or_*"]);
    policy.restrict_with(&allow(&["*_swap"]));
    let mut policy: Policy =
        serde_json::from_str(&serde_json::to_string(&policy).unwrap()).unwrap();
    assert!(policy.theorem_problem("lib.and_swap").is_none());
    assert!(policy.theorem_problem("or_swap").is_none());
    assert!(policy.theorem_problem("and_intro").is_some());
    assert!(policy.theorem_problem("iff_swap").is_some());
    policy.deny_theorems = names(&["and_swap"]);
    assert!(policy.theorem_problem("lib.and_swap").is_some());
    policy.restrict_with(&allow(&[]));
    assert!(policy.theorem_problem("or_swap").is_some());
}

#[test]
fn hint_trials_share_only_the_prefix_and_respect_its_logic() {
    use std::cell::Cell;
    struct CountingFs(Cell<usize>);
    impl hol_session::FileSystem for CountingFs {
        fn read_file(&self, path: &str) -> Option<String> {
            assert_eq!(path, "before.ctea");
            self.0.set(self.0.get() + 1);
            Some(String::new())
        }
    }
    let fs = CountingFs(Cell::new(0));
    let source = "\
import before.ctea
logic fol_nat
namespace N
theorem earlier (n : Nat) : n = n := by
  refl
theorem here (n : Nat) : n = n := by
  sorry
end N
import later.ctea
";
    let opts = Options {
        tier: Some(hol_syntax::Tier::Fol),
        ..Options::default()
    };
    let found = hints(&fs, opts, Some("work.ctea"), source, 6);
    assert_eq!(fs.0.get(), 1);
    assert!(
        found
            .iter()
            .any(|h| h.tactic == "apply N.earlier" && h.closes_goal),
        "{found:?}"
    );
}

#[test]
fn calc_links_are_children_and_report_trust_on_the_inner_tactic() {
    let source = "\
logic fol_nat
theorem t (x : Nat) : x = x := by
  calc x = x := by
        sorry
    _ = x := by
        refl
";
    let opts = Options {
        policy: Policy {
            deny_sorry: true,
            ..Policy::default()
        },
        ..Options::default()
    };
    let result = analyze(&fs(), opts, None, source, None);
    assert_eq!(result.diagnostics.len(), 1);
    assert_eq!(result.diagnostics[0].line, 4);
    let steps = &result.theorems[0].steps;
    assert_eq!(
        steps.iter().find(|s| s.line == 4).unwrap().introduces,
        vec!["sorry"]
    );
    assert!(steps
        .iter()
        .find(|s| s.line == 3)
        .unwrap()
        .introduces
        .is_empty());
    let overrun = source.replace("        sorry", "        refl\n        show_goal");
    assert!(check(&overrun, Policy::default()).has_errors());
}

#[test]
fn suggestions_replace_the_current_hole_and_leave_sibling_proofs_alone() {
    let source = "\
theorem prove_pair (P Q : Prop) (hp : P) (hq : Q) : P /\\ Q := by
  split
  sorry
  exact hq
";
    let result = check(source, Policy::default());
    assert_eq!(result.goals_at(3).unwrap().1[0].target, "P");
    let found = hints(&fs(), Options::default(), None, source, 3);
    let exact = found.iter().find(|hint| hint.tactic == "exact hp").unwrap();
    assert!(exact.replace);
    let fixed = source.replace("  sorry", &exact.insertion);
    assert_eq!(
        check(&fixed, Policy::default()).decls[0].status,
        DeclStatus::Accepted
    );

    let restricted = Options {
        policy: Policy {
            deny_tactics: names(&["exact"]),
            ..Policy::default()
        },
        ..Options::default()
    };
    assert!(!hints(&fs(), restricted, None, source, 3)
        .iter()
        .any(|h| h.tactic == "exact hp"));
}

#[test]
fn nested_admit_has_its_own_goal_even_on_the_last_line_of_a_block() {
    let source = "\
theorem t (P Q : Prop) (hp : P) (hq : Q) : Q := by
  have helper : P := by
    admit
  exact hq
";
    let result = check(source, Policy::default());
    assert_eq!(result.goals_at(3).unwrap().1[0].target, "P");
    let found = hints(&fs(), Options::default(), None, source, 3);
    assert!(
        found
            .iter()
            .any(|h| h.replace && h.insertion == "    exact hp"),
        "{found:?}"
    );
}
