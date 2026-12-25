//! Sets in symbols: reading and printing `x ∈ A ∩ B`, proving that two
//! sets are equal, and counterexamples about sets and relations.

use hol_session::{CheckResult, Options, Session, VirtualFs};

const HEADER: &str = "logic hol\nmode classical\nsort Obj\n\n";

fn check(source: &str, symbols: bool) -> CheckResult {
    let options = Options {
        symbols,
        ..Options::default()
    };
    Session::new(&VirtualFs::default(), options).check(None, &format!("{HEADER}{source}"))
}

fn accepts(source: &str) {
    let result = check(source, true);
    assert!(result.diagnostics.is_empty(), "{:#?}", result.diagnostics);
}

/// The notes on the first error, one per line.
fn notes(source: &str) -> String {
    let result = check(source, true);
    result.diagnostics[0].notes.join("\n")
}

/// The goal shown for a statement about sets `A B C` and families `F G`.
fn shown(formula: &str) -> String {
    let source =
        format!("theorem t (A B C : Set Obj) (F G : Set (Set Obj)) (x : Obj) : {formula} := by\n  show_goal\n");
    notes(&source)
        .lines()
        .find_map(|line| line.strip_prefix("target: ").map(str::to_owned))
        .expect("a goal")
}

#[test]
fn symbols_mean_the_same_as_the_words() {
    for (symbols, words) in [
        ("A ∩ B = A ∪ B", "inter(A, B) = union(A, B)"),
        ("A ∖ B = A \\ B", "diff(A, B) = diff(A, B)"),
        ("Aᶜᶜ = ∅", "compl(compl(A)) = empty(Obj)"),
        ("𝒫(A) × B = F × C", "prod(powerset(A), B) = prod(F, C)"),
        ("⋃F ⊆ ⋂G", "bigunion(F) subset biginter(G)"),
        (
            "(⋃F)ᶜ ⊆ ⋃(F ∩ G)",
            "compl(bigunion(F)) subset bigunion(inter(F, G))",
        ),
        ("A ∪ B ∩ C = A", "union(A, inter(B, C)) = A"),
        ("A ∩ B ∖ C = A", "diff(inter(A, B), C) = A"),
    ] {
        let read = |text: &str| {
            check(&format!("theorem t (A B C : Set Obj) (F G : Set (Set Obj)) (x : Obj) : {text} := by\n  show_goal\n"), false)
                .diagnostics[0]
                .notes
                .clone()
        };
        assert!(read(symbols)[0].starts_with("target: "), "{symbols}");
        assert_eq!(read(symbols), read(words));
    }
}

#[test]
fn what_is_printed_in_symbols_can_be_typed() {
    for formula in [
        "∀ y : Obj, y ∈ A ∩ (B ∪ C) → y ∉ A ∨ y ≠ x",
        "¬(A ⊆ B) ∧ (A ∖ B)ᶜ = Aᶜ ∪ B",
        "⋃{A, B} = A ∪ B",
        "A ∩ ⋃F = ⋃{ S : Set Obj | ∃ T : Set Obj, T ∈ F ∧ S = A ∩ T }",
        "(⋃F)ᶜ = ⋂{ S : Set Obj | Sᶜ ∈ F }",
        "A × (B ∩ C) = (A × B) ∩ (A × C)",
        "𝒫(A ∩ B) = 𝒫(A) ∩ 𝒫(B)",
        "⋃(F ∩ G) ⊆ ∅",
        "x ∈ A ↔ x ∈ {x}",
    ] {
        assert_eq!(shown(formula), formula);
    }
}

#[test]
fn words_stay_the_default() {
    let result = check(
        "theorem t (A B : Set Obj) (x : Obj) : x ∉ A ∩ B := by\n  show_goal\n",
        false,
    );
    let notes = &result.diagnostics[0].notes;
    assert!(
        notes.iter().any(|n| n == "target: not x in inter(A, B)"),
        "{notes:?}"
    );
}

#[test]
fn split_proves_a_set_equation_by_two_inclusions() {
    accepts(
        "theorem t (A B : Set Obj) (h : A ⊆ B) : A ∩ B = A := by
  split
  intro x hx
  exact hx.left
  intro x hx
  split
  exact hx
  exact h hx

theorem pairs (A : Set Obj) (B : Set Obj) (h : B = ∅) : A × B = ∅ := by
  rewrite h
  split
  intro p hp
  exact hp.right
  intro p hp
  contradiction
",
    );
    let refused = notes("theorem t (a b : Obj) : a = b := by\n  split\n");
    assert!(!refused.contains("⊆"), "{refused}");
}

#[test]
fn a_membership_proof_says_which_element_is_meant() {
    accepts(
        "theorem inclusion (A B C : Set Obj) (h : A ⊆ B) (h2 : B ⊆ C) : A ⊆ C := by
  intro x hx
  exact h2 (h hx)

theorem family (F G : Set (Set Obj)) (A : Set Obj) (h : A ∈ F) (hFG : F ⊆ G) : ⋂G ⊆ A := by
  intro x hx
  exact hx (hFG h)

theorem predicates (P Q : Obj -> Prop) (h : ∀ x : Obj, P(x) → Q(x)) (a : Obj) (ha : P(a)) : Q(a) := by
  exact h ha
",
    );
    // Nothing in a proof of P(a) says what x is here.
    let result = check(
        "theorem t (P Q : Obj -> Prop) (a : Obj) (h : ∀ x : Obj, Q(x)) (ha : P(a)) : Q(a) := by\n  exact h ha\n",
        true,
    );
    assert!(
        result.diagnostics[0]
            .message
            .contains("expected a term for the variable `x`"),
        "{:?}",
        result.diagnostics
    );
}

#[test]
fn sets_in_symbols_can_be_arguments() {
    accepts(
        "theorem t (F : Set (Set Obj)) (A B : Set Obj) (h : ∀ S : Set Obj, S ⊆ A ∩ S) : Aᶜ ⊆ A ∧ ⋃F ⊆ A ∧ (A ∩ B)ᶜ ⊆ A ∧ ∅ ⊆ A := by
  have g : ∀ S : Set Obj, S ⊆ A := by
    intro S x hx
    exact (h S hx).left
  split
  exact g Aᶜ
  split
  exact g ⋃F
  split
  exact g (A ∩ B)ᶜ
  exact g ∅
",
    );
}

#[test]
fn false_statements_about_sets_get_a_small_example() {
    for (statement, example) in [
        ("(A B : Set Obj) : A ∩ B = A ∪ B", "false when 1 is the only object; A = {1}; B = ∅. "),
        (
            "(F G : Set (Set Obj)) : ⋂(F ∩ G) = ⋂F ∩ ⋂G",
            "false when 1 is the only object; F = {∅}; G = ∅. ",
        ),
        ("(A B : Set Obj) : (A × B)ᶜ = Aᶜ × Bᶜ", "A = {1}; B = ∅. "),
        (
            "(R : Obj -> Obj -> Prop) (h : ∀ x : Obj, ∃ y : Obj, R(x, y)) : ∃ y : Obj, ∀ x : Obj, R(x, y)",
            "the objects are 1 and 2; R holds only for (1, 2) and (2, 1). ",
        ),
    ] {
        let found = notes(&format!("theorem t {statement} := by\n  show_goal\n"));
        assert!(found.contains(example), "{statement}\n{found}");
    }
}

#[test]
fn a_wrong_turn_is_reported_at_the_open_goal() {
    let found = notes(
        "theorem t (A B : Set Obj) (x : Obj) (hx : x ∈ B) : x ∈ A ∪ B := by\n  left\n  show_goal\n",
    );
    assert!(
        found.contains(
            "the open goal does not follow from the current hypotheses: it is false when"
        ),
        "{found}"
    );
}

#[test]
fn true_and_unreadable_statements_get_no_example() {
    for statement in [
        "(A B C : Set Obj) : A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C)",
        "(A : Set Obj) (F : Set (Set Obj)) : A ∩ ⋃F = ⋃{ S : Set Obj | ∃ T : Set Obj, T ∈ F ∧ S = A ∩ T }",
        "(F G H : Set (Set Obj)) (h : ⋃F ⊆ ⋃G) (h2 : ⋃G ⊆ ⋃H) : ⋃F ⊆ ⋃H",
        "(A B : Set Obj) : 𝒫(A ∩ B) = 𝒫(A) ∩ 𝒫(B)",
        // `Nat` is not a small world: this set is not everything, but no
        // example built from one, two or three objects would show it.
        "(A : Set Nat) : ∃ n : Nat, n ∈ A",
    ] {
        let found = notes(&format!("theorem t {statement} := by\n  show_goal\n"));
        assert!(!found.contains("false when"), "{statement}\n{found}");
    }
}
