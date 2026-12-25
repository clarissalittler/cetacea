//! Arithmetic by hand: recursion equations are cited, not computed. Also
//! the notation and rewriting that the Number Worlds game relies on.

use hol_session::{CheckResult, Options, Policy, Session, VirtualFs};

fn check_with(by_hand: bool, body: &str) -> CheckResult {
    let mut fs = VirtualFs::default();
    fs.add(
        "std/numbers.ctea",
        include_str!("../../../lib/numbers.ctea"),
    );
    let options = Options {
        policy: Policy {
            arithmetic_by_hand: by_hand,
            ..Policy::default()
        },
        ..Options::default()
    };
    let source = format!("logic fol_nat\nimport std/numbers.ctea\n\n{body}");
    Session::new(&fs, options).check(Some("web/main.ctea"), &source)
}

fn by_hand(body: &str) -> CheckResult {
    check_with(true, body)
}

#[track_caller]
fn accepts(result: &CheckResult) {
    assert!(result.ok(), "{:?}", result.diagnostics);
}

/// The first error's message followed by its notes.
#[track_caller]
fn error(result: &CheckResult) -> String {
    assert!(!result.ok(), "expected an error");
    let first = &result.diagnostics[0];
    format!("{}\n{}", first.message, first.notes.join("\n"))
}

/// The proof itself fails, rather than an import or the syntax.
#[track_caller]
fn rejects(result: &CheckResult) {
    let message = error(result);
    assert!(message.contains("theorem `t` failed"), "{message}");
}

#[test]
fn refl_does_not_compute() {
    for (statement, tactic) in [
        ("(n : Nat) : n + 0 = n", "refl"),
        ("(n : Nat) : 0 + n = n", "refl"),
        ("(n : Nat) : 0 + n = n", "simp"),
        ("(a : Nat) : a * 0 = 0", "refl"),
        ("(a : Nat) : a ^ 0 = 1", "refl"),
        (": 2 + 2 = 4", "refl"),
        ("(a : Nat) (h : a + 0 = 1) : a = 1", "exact h"),
    ] {
        let source = format!("theorem t {statement} := by\n  {tactic}\n");
        rejects(&by_hand(&source));
    }
    // The same statement computes everywhere else.
    let source = "theorem t (n : Nat) : 0 + n = n := by\n  refl\n";
    accepts(&check_with(false, source));
    let message = error(&by_hand(source));
    assert!(message.contains("are not the same expression"), "{message}");
    assert!(message.contains("arithmetic is done by hand"), "{message}");
}

#[test]
fn equations_are_cited_instead() {
    accepts(&by_hand(
        "\
theorem two_is_succ_succ : 2 = succ(succ(0)) := by
  refl

theorem zero_add (n : Nat) : 0 + n = n := by
  induction n with
  | zero =>
      rewrite add_zero
      refl
  | succ k ih =>
      rewrite add_succ
      rewrite ih
      refl
",
    ));
}

#[test]
fn succ_injectivity_and_disjointness_are_cited() {
    let zero = "theorem t (a : Nat) (h : 0 = succ(a)) : False := by\n";
    rejects(&by_hand(&format!("{zero}  contradiction\n")));
    accepts(&by_hand(&format!("{zero}  exact zero_ne_succ h\n")));
    let succ = "theorem t (a b : Nat) (h : succ(a) = succ(b)) : a = b := by\n";
    rejects(&by_hand(&format!("{succ}  simp at h\n  exact h\n")));
    accepts(&by_hand(&format!("{succ}  exact succ_inj h\n")));
}

#[test]
fn auto_does_no_arithmetic() {
    let sum = "theorem t (n m : Nat) : n + m = m + n := by\n  auto\n";
    accepts(&check_with(false, sum));
    rejects(&by_hand(sum));
    let given = "theorem t (n m : Nat) (h : n <= m) : n <= m + 1 := by\n  auto\n";
    accepts(&check_with(false, given));
    rejects(&by_hand(given));
    accepts(&by_hand(
        "theorem t (P Q : Prop) : P /\\ Q -> Q /\\ P := by\n  auto\n",
    ));
}

#[test]
fn decide_still_evaluates() {
    accepts(&by_hand("theorem t : 20 + 20 ≠ 5 := by\n  decide\n"));
}

#[test]
fn the_flag_does_not_leak_into_later_checks() {
    // The library is cached between checks; the mode must not be.
    let mut fs = VirtualFs::default();
    fs.add(
        "std/numbers.ctea",
        include_str!("../../../lib/numbers.ctea"),
    );
    let library = fs.freeze();
    let source =
        "logic fol_nat\nimport std/numbers.ctea\ntheorem t (n : Nat) : 0 + n = n := by\n  refl\n";
    for by_hand in [true, false, true, false] {
        let options = Options {
            policy: Policy {
                arithmetic_by_hand: by_hand,
                ..Policy::default()
            },
            ..Options::default()
        };
        let result = Session::new(&library, options).check(Some("web/main.ctea"), source);
        assert_eq!(result.ok(), !by_hand, "{:?}", result.diagnostics);
    }
}

#[test]
fn powers_and_disequality_have_notation() {
    let result = by_hand(
        "\
theorem p (a m n : Nat) : a ^ m ^ n = a ^ (m ^ n) := by
  refl

theorem q (a b : Nat) (h : a ≠ b) : a != b := by
  exact h

theorem r (a b : Nat) (h : a ≤ b · 1) : a <= b * 1 := by
  exact h
",
    );
    accepts(&result);
    assert_eq!(result.decls.iter().filter(|d| !d.is_imported).count(), 3);
    // Without a definition of `pow`, the message says what to do.
    let fs = VirtualFs::default();
    let result = Session::new(&fs, Options::default()).check(
        Some("hw.ctea"),
        "logic fol_nat\ntheorem t (a : Nat) : a ^ 1 = a := by\n  refl\n",
    );
    assert!(error(&result).contains("pow"), "{}", error(&result));
}

#[test]
fn rewrite_takes_the_leftmost_match() {
    // `add_comm` fits every sum; the one that reads first is changed.
    accepts(&by_hand(
        "\
theorem t (c : forall x y : Nat, x + y = y + x) (a b d : Nat) (h : b + a = d) : a + b = d := by
  rewrite c
  exact h
",
    ));
}

#[test]
fn commutativity_rules_sort_a_sum() {
    accepts(&by_hand(
        "\
axiom comm (a b : Nat) : a + b = b + a
axiom assoc (a b c : Nat) : a + b + c = a + (b + c)
axiom left (a b c : Nat) : a + (b + c) = b + (a + c)

theorem t (a b c d : Nat) : (a + b) + (c + d) = (d + b) + (c + a) := by
  simp [assoc, left, comm]
  refl
",
    ));
}

#[test]
fn cases_carries_hypotheses_about_the_number() {
    accepts(&by_hand(
        "\
theorem t (x : Nat) (h : x ≠ 0) : exists k : Nat, x = succ(k) := by
  cases x with
  | zero =>
      exfalso
      apply h
      refl
  | succ k =>
      exists k
      refl
",
    ));
}

#[test]
fn induction_can_generalize_a_parameter() {
    let theorem = |rule: &str| {
        format!(
            "\
theorem t (b c : Nat) (h : b + 0 = c + 0) : b = c := by
  {rule} with
  | zero =>
      rewrite add_zero at h
      rewrite add_zero at h
      exact h
  | succ k ih =>
      have all := ih (succ(k))
      rewrite add_zero at h
      rewrite add_zero at h
      exact h
"
        )
    };
    accepts(&by_hand(&theorem("induction b generalizing c")));
    let message = error(&by_hand(&theorem("induction b")));
    assert!(message.contains("depends on it"), "{message}");
    let message = error(&by_hand(&theorem("induction b generalizing d")));
    assert!(message.contains("not a variable in scope"), "{message}");
}

#[test]
fn contradiction_sees_that_a_thing_equals_itself() {
    accepts(&by_hand(
        "theorem t (a : Nat) (h : a ≠ a) : 0 = 1 := by\n  contradiction\n",
    ));
    rejects(&by_hand(
        "theorem t (a b : Nat) (h : a ≠ b) : 0 = 1 := by\n  contradiction\n",
    ));
}

#[test]
fn a_numeral_can_be_an_argument_before_a_group() {
    accepts(&by_hand(
        "theorem t (f : forall x y : Nat, x * y = y * x) (a b : Nat) : 2 * (a + b) = (a + b) * 2 := by\n  exact f 2 (a + b)\n",
    ));
}

#[test]
fn countermodels_use_ordinary_arithmetic() {
    let start = std::time::Instant::now();
    let message = error(&by_hand(
        "theorem t (a m n : Nat) : (a ^ m) ^ n = a ^ (m + n) := by\n  show_goal\n",
    ));
    assert!(message.contains("is false when"), "{message}");
    // Unary numerals made these take seconds or never finish.
    for statement in [
        "(a m n : Nat) : (a ^ m) ^ n = a ^ (m * n)",
        "(x y : Nat) (h : y = x + 7) : 2 * y = 2 * (x + 7)",
        "(x q : Nat) : 37 * x + q = 37 * x + q",
    ] {
        let message = error(&by_hand(&format!(
            "theorem t {statement} := by\n  show_goal\n"
        )));
        assert!(!message.contains("is false when"), "{message}");
    }
    assert!(start.elapsed().as_secs() < 20, "{:?}", start.elapsed());
}

#[test]
fn an_unusual_pow_is_not_read_as_exponentiation() {
    let fs = VirtualFs::default();
    let source = "\
logic fol_nat
defrec pow (a n : Nat) : Nat on n
| zero => 0
| succ k => pow(a, k)

theorem t (a n : Nat) : a ^ n = 0 := by
  show_goal
";
    let result = Session::new(&fs, Options::default()).check(Some("hw.ctea"), source);
    assert!(
        !error(&result).contains("is false when"),
        "{}",
        error(&result)
    );
}
