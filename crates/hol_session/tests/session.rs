//! Session behavior: imports (relative, once-only, aliased, mode
//! isolation), status lines, policies, goal lookup, and countermodels.

use hol_session::{DeclStatus, Options, Policy, Session, Severity, VirtualFs};

fn library() -> VirtualFs {
    let mut fs = VirtualFs::default();
    fs.add(
        "lib/prop.ctea",
        "mode constructive\ntheorem id (P : Prop) : P -> P := by\n  intro h\n  exact h\n\nmode classical\n\ntheorem em (P : Prop) : P \\/ not P := by\n  by_cases h : P\n  left\n  exact h\n  right\n  exact h\n",
    );
    fs.add("lib/prelude.ctea", "import prop.ctea\n");
    fs
}

fn check(
    fs: &dyn hol_session::FileSystem,
    opts: Options,
    path: &str,
    source: &str,
) -> hol_session::CheckResult {
    Session::new(fs, opts).check(Some(path), source)
}

#[test]
fn imports_resolve_relative_to_the_importer_and_load_once() {
    let fs = library();
    let source = "import ../lib/prelude.ctea\nimport ../lib/prop.ctea\n\ntheorem use_id (Q : Prop) : Q -> Q := by\n  exact id\n";
    let result = check(&fs, Options::default(), "work/hw.ctea", source);
    assert!(!result.has_errors(), "{:?}", result.diagnostics);
    let local: Vec<_> = result.decls.iter().filter(|d| !d.is_imported).collect();
    assert_eq!(local.len(), 1);
    assert_eq!(local[0].render(), "accepted theorem use_id (constructive)");
    let imported: Vec<_> = result
        .decls
        .iter()
        .filter(|d| d.is_imported)
        .map(|d| d.name.as_str())
        .collect();
    assert_eq!(imported, vec!["id", "em"], "each file is loaded once");
}

#[test]
fn import_mode_does_not_leak_and_std_dir_maps_paths() {
    let fs = library();
    let opts = Options {
        std_dir: Some("lib".to_string()),
        ..Options::default()
    };
    // `std/prelude.ctea` is mapped to `lib/prelude.ctea`; the imported
    // file's `mode classical` does not leak, so `em` is rejected here.
    let source = "import ../../std/prelude.ctea\n\ntheorem classical_here (P : Prop) : P \\/ not P := by\n  exact em\n";
    let result = check(&fs, opts, "docs/x/y.ctea", source);
    assert!(result.has_errors());
    let message = &result.diagnostics[0].message;
    assert!(message.contains("classical reasoning"), "{message}");
}

#[test]
fn aliased_imports_qualify_names() {
    let fs = library();
    // An aliased import is reachable by its qualified name, and by the
    // short name while that is unambiguous.
    let source = "import ../lib/prop.ctea as prop\n\ntheorem use_qualified (Q : Prop) : Q -> Q := by\n  exact prop.id\n\ntheorem use_short (Q : Prop) : Q -> Q := by\n  exact id\n\ntheorem unknown_fails (Q : Prop) : Q -> Q := by\n  exact nope\n";
    let result = check(&fs, Options::default(), "work/hw.ctea", source);
    let statuses: Vec<_> = result
        .decls
        .iter()
        .filter(|d| !d.is_imported)
        .map(|d| (d.name.as_str(), d.status))
        .collect();
    assert_eq!(
        statuses,
        vec![
            ("use_qualified", DeclStatus::Accepted),
            ("use_short", DeclStatus::Accepted),
            ("unknown_fails", DeclStatus::Failed)
        ]
    );
    assert!(result
        .diagnostics
        .iter()
        .any(|d| d.message.contains("unknown hypothesis or theorem `nope`")));
}

#[test]
fn status_lines_and_policies() {
    let fs = VirtualFs::default();
    let source = "\
axiom magic (P : Prop) : P
theorem uses_axiom (Q : Prop) : Q := by
  exact magic
theorem hole (Q : Prop) : Q -> Q := by
  sorry
theorem depends (Q : Prop) : Q -> Q := by
  exact hole
mode classical
theorem classical (P : Prop) : not not P -> P := by
  intro h
  by_contra hn
  exact h hn
";
    let result = check(&fs, Options::default(), "hw.ctea", source);
    let lines: Vec<String> = result.decls.iter().map(|d| d.render()).collect();
    assert_eq!(
        lines,
        vec![
            "trusted axiom magic",
            "accepted theorem uses_axiom (constructive; axioms: magic)",
            "incomplete theorem hole (constructive; uses sorry)",
            "incomplete theorem depends (constructive; uses sorry)",
            "accepted theorem classical (classical)",
        ]
    );
    assert!(result.ok());

    let strict = Options {
        policy: Policy {
            deny_sorry: true,
            deny_axioms: true,
            deny_classical: true,
            ..Policy::default()
        },
        ..Options::default()
    };
    let result = check(&fs, strict, "hw.ctea", source);
    assert_eq!(result.violations.len(), 4, "{:?}", result.violations);
    assert!(!result.ok());
}

#[test]
fn goals_at_reports_the_state_after_each_tactic() {
    let fs = VirtualFs::default();
    let source = "\
theorem and_comm (P Q : Prop) : P /\\ Q -> Q /\\ P := by
  intro h
  split
  exact h.right
  exact h.left
";
    let result = check(&fs, Options::default(), "hw.ctea", source);
    assert!(result.ok(), "{:?}", result.diagnostics);
    let (name, goals) = result.goals_at(1).unwrap();
    assert_eq!(name, "and_comm");
    assert_eq!(goals.len(), 1);
    assert_eq!(goals[0].target, "P /\\ Q -> Q /\\ P");
    let (_, goals) = result.goals_at(2).unwrap();
    assert_eq!(
        goals[0].hyps,
        vec![("h".to_string(), "P /\\ Q".to_string())]
    );
    assert_eq!(goals[0].target, "Q /\\ P");
    let (_, goals) = result.goals_at(3).unwrap();
    assert_eq!(goals.len(), 2);
    assert_eq!(goals[0].target, "Q");
    assert_eq!(goals[1].target, "P");
    let (_, goals) = result.goals_at(5).unwrap();
    assert!(goals.is_empty());
    assert!(result.goals_at(9).is_none());
}

#[test]
fn propositional_countermodels_explain_false_statements() {
    let fs = VirtualFs::default();
    let source = "\
theorem converse_error (P Q : Prop) : (P -> Q) -> Q -> P := by
  intro hpq
  intro hq
  exact hq
theorem wrong_turn (P Q R : Prop) : (P -> R) -> (Q -> R) -> P -> R := by
  intro hpr
  intro hqr
  intro hp
  apply hqr
  exact hp
";
    let result = check(&fs, Options::default(), "hw.ctea", source);
    let errors: Vec<&hol_session::Diag> = result
        .diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert_eq!(errors.len(), 2);
    assert!(
        errors[0]
            .notes
            .iter()
            .any(|n| n.contains("not a tautology: it is false when P = false, Q = true")),
        "{:?}",
        errors[0].notes
    );
    assert!(
        errors[1].notes.iter().any(|n| n
            .contains("open goal does not follow from the current hypotheses: it is false when")),
        "{:?}",
        errors[1].notes
    );
    assert_eq!(result.decls[0].render(), "failed theorem converse_error");
}

#[test]
fn cached_imports_respect_tier_and_mode() {
    let fs = library().freeze();
    let body = "import ../lib/prelude.ctea\n\ndata Color\n| red\n| green\n\ntheorem t : not (red = green) := by\n  simp\n  intro h\n  exact h\n";
    // Warm the cache before changing the directives.
    for _ in 0..2 {
        // With the tier on the first line, the data type is accepted.
        let with_line = format!("logic hol\n{body}");
        assert!(check(&fs, Options::default(), "work/a.ctea", &with_line).ok());
        let result = check(&fs, Options::default(), "work/a.ctea", &with_line);
        assert!(!result.has_errors(), "{:?}", result.diagnostics);
        // The cached imports do not carry that tier to a file without it.
        let result = check(&fs, Options::default(), "work/b.ctea", body);
        assert!(
            result
                .diagnostics
                .iter()
                .any(|d| d.message.contains("logic hol")),
            "{:?}",
            result.diagnostics
        );
        // Nor the mode: `em` needs a classical file.
        let classical = "mode classical\nimport ../lib/prelude.ctea\n\ntheorem c (P : Prop) : P \\/ not P := by\n  exact em\n";
        let result = check(&fs, Options::default(), "work/c.ctea", classical);
        assert!(!result.has_errors(), "{:?}", result.diagnostics);
        assert_eq!(result.decls.last().unwrap().mode, "classical");
        let constructive =
            "import ../lib/prelude.ctea\n\ntheorem c (P : Prop) : P \\/ not P := by\n  exact em\n";
        let result = check(&fs, Options::default(), "work/d.ctea", constructive);
        assert_ne!(
            result.decls.last().unwrap().render(),
            "accepted theorem c (constructive)"
        );
    }
}

#[test]
fn changing_a_transitive_import_invalidates_theorems() {
    let mut fs = library();
    let source = "import lib/prelude.ctea\ntheorem use_id (Q : Prop) : Q -> Q := by\n  exact id\n";
    let run = |fs: &VirtualFs| check(fs, Options::default(), "hw.ctea", source);
    assert!(run(&fs).ok());
    fs.add("lib/prop.ctea", "");
    let result = run(&fs);
    assert!(!result.ok());
    assert!(result
        .diagnostics
        .iter()
        .any(|d| d.message.contains("unknown hypothesis or theorem `id`")));
}

#[test]
fn failed_proofs_leave_a_hole_for_dependents_only() {
    let source = "\
theorem bad (P : Prop) : P := by
  trivial
theorem dependent (P : Prop) : P := by
  exact bad
theorem independent : True := by
  trivial
";
    let result = check(&VirtualFs::default(), Options::default(), "hw.ctea", source);
    assert_eq!(
        result.decls.iter().map(|d| d.status).collect::<Vec<_>>(),
        [
            DeclStatus::Failed,
            DeclStatus::Incomplete,
            DeclStatus::Accepted
        ]
    );
    assert!(result.steps.contains_key("bad"));
    assert!(!result.derivations.contains_key("bad"));
    assert!(result.derivations.contains_key("dependent"));
}

#[test]
fn rewriting_uses_the_shallowest_instance_and_counts_duplicates() {
    let source = "\
logic fol_nat
theorem one (a b : Nat) (h : a = b) (k : succ(a) = b) : succ(a) = a := by
  rewrite -> h
  exact k

theorem both (a b : Nat) (h : a = b) (k : succ(b) = b) : succ(a) = a := by
  rewrite all -> h
  exact k

theorem under_binder (a b : Nat) (h : a = b) : forall n : Nat, a + n = b + n := by
  rewrite -> h
  intro n
  refl
";
    let result = check(&VirtualFs::default(), Options::default(), "hw.ctea", source);
    assert!(result.ok(), "{:?}", result.diagnostics);
    assert_eq!(result.diagnostics.len(), 1);
    assert!(result.diagnostics[0]
        .message
        .contains("1st of 2 occurrences"));
    assert_eq!(result.diagnostics[0].line, 3);
}

#[test]
fn a_cached_library_does_not_share_root_paths_or_policies() {
    let mut fs = library();
    fs.add("other/prop.ctea", "");
    let fs = fs.freeze();
    let source = "import prop.ctea\ntheorem t (P : Prop) : P -> P := by\n  exact id\n";
    let opts = Options {
        policy: Policy {
            deny_tactics: vec!["exact".to_owned()],
            ..Policy::default()
        },
        ..Options::default()
    };
    assert!(check(&fs, Options::default(), "lib/hw.ctea", source).ok());
    let denied = check(&fs, opts, "lib/hw.ctea", source);
    assert_eq!(denied.violations.len(), 1);
    let json: serde_json::Value = serde_json::from_str(&denied.to_json()).unwrap();
    assert_eq!(json["policy"]["deny_tactics"][0], "exact");
    assert!(!check(&fs, Options::default(), "other/hw.ctea", source).ok());
}

#[test]
fn import_summaries_count_only_errors() {
    let mut fs = VirtualFs::default();
    let warning = "theorem id (P : Prop) : P -> P := by\n  intro h\n  simp\n  exact h\n";
    fs.add("lib.ctea", warning);
    let run = |fs: &VirtualFs| check(fs, Options::default(), "hw.ctea", "import lib.ctea\n");
    let result = run(&fs);
    assert!(result.ok(), "{:?}", result.diagnostics);
    assert_eq!(result.diagnostics.len(), 1);
    assert_eq!(result.diagnostics[0].severity, Severity::Warning);
    fs.add(
        "lib.ctea",
        &format!("{warning}theorem bad : Unknown := by\n  sorry\n"),
    );
    let result = run(&fs);
    assert!(result.has_errors());
    assert!(result
        .diagnostics
        .last()
        .unwrap()
        .message
        .ends_with("has 1 error"));
}
