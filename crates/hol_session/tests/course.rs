//! Course workflow: tactic policies and assignment manifests.

use hol_session::{
    check_manifest, manifest_from_result, Manifest, Options, Policy, Session, VirtualFs,
};

fn check(source: &str, policy: Policy) -> hol_session::CheckResult {
    let fs = VirtualFs::default();
    let opts = Options {
        policy,
        ..Options::default()
    };
    Session::new(&fs, opts).check(Some("hw.ctea"), source)
}

#[test]
fn deny_tactics_reports_forbidden_tactics() {
    let source = "sort T\npred P(T)\ntheorem t (x : T) : P(x) -> P(x) := by\n  intro h\n  cases h with\n  | intro a b =>\n      sorry\n";
    let source = source.replace(
        "cases h with\n  | intro a b =>\n      sorry",
        "simp\n  exact h",
    );
    let result = check(
        &source,
        Policy {
            deny_tactics: vec!["simp".to_string()],
            ..Policy::default()
        },
    );
    assert_eq!(
        result.violations,
        vec!["theorem `t` uses `simp`, which this assignment does not allow".to_string()]
    );
    assert_eq!(result.decls[0].tactics, vec!["exact", "intro", "simp"]);
}

#[test]
fn manifests_pin_statements_and_imports() {
    let skeleton = "import ../std/prelude.ctea\n\ntheorem hw1 (P Q : Prop) : P /\\ Q -> Q /\\ P := by\n  sorry\n\ntheorem hw2 (P : Prop) : P -> P := by\n  sorry\n";
    let mut fs = VirtualFs::default();
    fs.add("lib/prelude.ctea", "");
    let opts = Options {
        std_dir: Some("lib".to_string()),
        ..Options::default()
    };
    let result = Session::new(&fs, opts.clone()).check(Some("work/hw.ctea"), skeleton);
    let manifest = manifest_from_result(&result, "Homework 1", Some("fol"));
    assert_eq!(manifest.theorems.len(), 2);
    assert_eq!(manifest.theorems[0].statement, "P /\\ Q -> Q /\\ P");
    assert_eq!(
        manifest.allowed_imports,
        Some(vec!["std/prelude.ctea".to_string()])
    );
    let json = serde_json::to_string(&manifest).unwrap();
    let manifest: Manifest = serde_json::from_str(&json).unwrap();

    // A complete submission.
    let good = "import ../std/prelude.ctea\n\ntheorem hw1 (P Q : Prop) : P /\\ Q -> Q /\\ P := by\n  intro h\n  split\n  exact h.right\n  exact h.left\n\ntheorem hw2 (P : Prop) : P -> P := by\n  intro h\n  exact h\n";
    let result = Session::new(&fs, opts.clone()).check(Some("work/hw.ctea"), good);
    let report = check_manifest(&result, &manifest);
    assert!(report.violations.is_empty(), "{:?}", report.violations);
    assert!(report.complete);

    // A submission that weakens a statement, drops a theorem, and imports
    // something else.
    let bad = "import ../std/prelude.ctea\nimport ../lib/secret.ctea\n\ntheorem hw1 (P Q : Prop) : P /\\ Q -> P /\\ Q := by\n  intro h\n  exact h\n";
    fs.add("lib/secret.ctea", "");
    let result = Session::new(&fs, opts).check(Some("work/hw.ctea"), bad);
    let report = check_manifest(&result, &manifest);
    assert_eq!(report.violations.len(), 3, "{:?}", report.violations);
    assert!(report.violations[0].contains("not allowed"));
    assert!(report.violations[1].contains("statement of `hw1` was changed"));
    assert!(report.violations[2].contains("`hw2` is missing"));
    assert!(!report.complete);
    assert_eq!(report.theorems[0].status, "changed");
    assert_eq!(report.theorems[1].status, "missing");
}

#[test]
fn typed_signatures_distinguish_specialization_but_ignore_binder_names() {
    let skeleton = "logic hol\ntheorem same (A : Type) (x : A) : x = x := by\n  sorry\n";
    let result = check(skeleton, Policy::default());
    let manifest = manifest_from_result(&result, "Generic", None);
    let renamed = check(
        "logic hol\ntheorem same (B : Type) (y : B) : y = y := by\n  refl\n",
        Policy::default(),
    );
    assert!(check_manifest(&renamed, &manifest).complete);
    let specialized = check(
        "logic hol\ntheorem same (x : Nat) : x = x := by\n  refl\n",
        Policy::default(),
    );
    assert_eq!(
        specialized.decls[0].statement,
        manifest.theorems[0].statement
    );
    let report = check_manifest(&specialized, &manifest);
    assert_eq!(report.theorems[0].status, "changed");
    assert!(!report.complete);
    let unused = check(
        "logic hol\ntheorem same (A : Type) (x y : A) : x = x := by\n  refl\n",
        Policy::default(),
    );
    assert!(!check_manifest(&unused, &manifest).complete);

    let legacy: Manifest =
        serde_json::from_str(r#"{"theorems":[{"name":"same","statement":"x = x"}]}"#).unwrap();
    assert!(check_manifest(&specialized, &legacy).complete);
    assert!(!check_manifest(&renamed, &legacy).complete);
}

#[test]
fn assignment_verdict_requires_every_theorem_and_a_clean_file() {
    let good = "theorem required : True := by\n  trivial\n";
    let manifest = manifest_from_result(&check(good, Policy::default()), "Test", None);
    for source in [
        "".to_string(),
        format!("{good}theorem extra : Missing := by\n  trivial\n"),
        good.replace("trivial", "sorry"),
    ] {
        let result = check(&source, Policy::default());
        let report = check_manifest(&result, &manifest);
        assert!(!report.complete);
        assert!(!result.ok_with_assignment(Some(&report)));
        let analysis = hol_session::analyze(
            &VirtualFs::default(),
            Options::default(),
            None,
            &source,
            Some(&manifest),
        );
        assert!(!analysis.ok);
    }
}

#[test]
fn manifests_match_direct_imports_exactly_including_cached_checks() {
    let mut fs = VirtualFs::default();
    fs.add("lib/local.ctea", "import helper.ctea\n");
    fs.add("lib/helper.ctea", "");
    fs.add("local.ctea", "");
    fs.add("other/lib/local.ctea", "");
    let fs = fs.freeze();
    let run = |source: &str| Session::new(&fs, Options::default()).check(Some("hw.ctea"), source);
    let skeleton = run("import ./lib/./local.ctea\n");
    let manifest = manifest_from_result(&skeleton, "Imports", None);
    assert_eq!(
        manifest.allowed_imports,
        Some(vec!["lib/local.ctea".to_owned()])
    );
    for _ in 0..2 {
        let same = run("import lib/local.ctea\n");
        assert!(check_manifest(&same, &manifest).complete);
    }
    let none = manifest_from_result(&run(""), "Closed", None);
    for path in ["local.ctea", "other/lib/local.ctea"] {
        let submission = run(&format!("import {path}\n"));
        assert!(submission.ok());
        assert!(!check_manifest(&submission, &manifest).complete);
        assert!(!check_manifest(&submission, &none).complete);
        assert!(check_manifest(&submission, &Manifest::default()).complete);
    }
}

#[test]
fn an_assignment_pins_the_definitions_its_theorems_are_about() {
    let skeleton = "logic fol
-- Handed out.
def Both (P Q : Prop) : Prop
  := P /\\ Q
theorem required (P Q : Prop) : Both(P, Q) -> P := by
  intro h
  exact h.left
";
    let manifest = manifest_from_result(&check(skeleton, Policy::default()), "Test", None);
    assert_eq!(manifest.setup, ["def Both (P Q : Prop) : Prop := P /\\ Q"]);
    let respaced = skeleton
        .replace("Prop\n  :=", "Prop :=")
        .replace("-- Handed out.", "def Mine : Prop := True");
    let report = check_manifest(&check(&respaced, Policy::default()), &manifest);
    assert!(report.complete, "{:?}", report.violations);
    // Every theorem still checks, but it no longer says the same.
    let changed = skeleton.replace(":= P /\\ Q", ":= P /\\ (Q /\\ P)");
    let report = check_manifest(&check(&changed, Policy::default()), &manifest);
    assert_eq!(report.theorems[0].status, "accepted");
    assert!(!report.complete);
}
