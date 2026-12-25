//! `auto`, list literals, and `obtain` with several names.

use hol_session::{Options, Session, VirtualFs};

const LIBRARY: [(&str, &str); 6] = [
    ("std/nat.ctea", include_str!("../../../lib/nat.ctea")),
    ("std/list.ctea", include_str!("../../../lib/list.ctea")),
    ("std/set.ctea", include_str!("../../../lib/set.ctea")),
    ("std/finite.ctea", include_str!("../../../lib/finite.ctea")),
    ("std/card.ctea", include_str!("../../../lib/card.ctea")),
    ("std/count.ctea", include_str!("../../../lib/count.ctea")),
];

/// The rendered errors of a file that may use the counting library.
fn errors(body: &str) -> Vec<String> {
    let mut fs = VirtualFs::default();
    for (path, text) in LIBRARY {
        fs.add(path, text);
    }
    let source = format!("logic hol\nimport std/count.ctea\n\n{body}\n");
    let result = Session::new(&fs, Options::default()).check(Some("web/main.ctea"), &source);
    if result.ok() {
        return Vec::new();
    }
    result.diagnostics.iter().map(|d| d.render()).collect()
}

#[track_caller]
fn accepts(body: &str) {
    let errors = errors(body);
    assert!(errors.is_empty(), "{body}\n{errors:?}");
}

#[track_caller]
fn rejects(body: &str) -> String {
    let errors = errors(body);
    assert!(!errors.is_empty(), "should not be accepted:\n{body}");
    errors.join("\n")
}

#[test]
fn it_finishes_routine_logic() {
    for statement in [
        "(P Q R : Prop) : (P -> Q) -> (Q -> R) -> P -> R",
        "(P Q R : Prop) : P /\\ (Q \\/ R) <-> (P /\\ Q) \\/ (P /\\ R)",
        "(P : Prop) : not not (P \\/ not P)",
        "(A : Type) (S T U : Set A) : S subset T -> T subset U -> S subset U",
        "(A : Type) (S T : Set A) (x : A) : x in inter(S, T) -> x in union(S, T)",
        "(A B : Type) (f : A -> B) (x y : A) (z : B) : x = y -> f(x) = z -> f(y) = z",
        "(A : Type) (P : A -> Prop) (Q : Prop) : (exists x : A, P(x)) -> (forall x : A, P(x) -> Q) -> Q",
        "(A B : Type) (p : Prod A B) : p = (fst(p), snd(p))",
        "(A B : Type) (p : Prod A B) (x : A) : fst(p) = x -> p = (x, snd(p))",
        "(n m : Nat) : n < m -> n + 1 <= m",
    ] {
        accepts(&format!("theorem t {statement} := by\n  auto"));
    }
}

#[test]
fn it_stays_constructive_and_sound() {
    for statement in [
        "(P : Prop) : P \\/ not P",
        "(P Q : Prop) : P \\/ Q -> P",
        "(A : Type) (P : A -> Prop) : (exists x : A, P(x)) -> forall x : A, P(x)",
        "(A : Type) (S T : Set A) : S subset T -> T subset S",
        "(A B : Type) (f : A -> B) (x y : A) : f(x) = f(y) -> x = y",
    ] {
        let message = rejects(&format!("theorem t {statement} := by\n  auto"));
        assert!(message.contains("did not find a proof"), "{message}");
    }
}

#[test]
fn it_takes_lemmas() {
    let goal =
        "theorem t (A : Type) (x : A) (l r : List A) : elem(x, append(l, r)) -> not elem(x, r) -> elem(x, l) := by\n";
    rejects(&format!("{goal}  auto"));
    accepts(&format!("{goal}  auto [elem_append]"));
}

#[test]
fn lists_can_be_written_out() {
    accepts("theorem t : length([1, 2, 3]) = 3 := by\n  refl");
    accepts("theorem t (l : List Nat) (h : l = []) : l = nil := by\n  exact h");
    accepts("theorem t : append([1], [2, 3]) = cons(1, cons(2, cons(3, nil))) := by\n  decide");
    let shown = rejects("theorem t : length([1, 2]) = 3 := by\n  exact True");
    assert!(shown.contains("[1, 2]"), "{shown}");
}

#[test]
fn obtain_takes_nested_facts_apart() {
    accepts(
        "theorem t (P Q R : Prop) (h : P /\\ Q /\\ R) : R := by\n  obtain p q r := h\n  exact r",
    );
    accepts(
        "theorem t (P : Nat -> Nat -> Prop) (h : exists x y : Nat, P(x, y)) : exists y x : Nat, P(x, y) := by\n  obtain x y hxy := h\n  exists y\n  exists x\n  exact hxy",
    );
}

#[test]
fn arguments_may_follow_applied_terms() {
    accepts(
        "theorem t (f : Nat -> Nat) (P : Nat -> Prop) (Q : Prop) (g : Q -> P(f(0))) (q : Q) (h : forall x : Nat, P(x) -> Q) : Q := by\n  exact h f(0) (g q)",
    );
}

#[test]
fn a_function_is_what_it_does() {
    accepts(
        "theorem t (f : Nat -> Nat) (l : List Nat) (h : sumList(fun x : Nat => f(x), l) = 0) : sumList(f, l) = 0 := by\n  exact h",
    );
}

#[test]
fn rewriting_takes_n_plus_one_for_a_successor() {
    accepts(
        "theorem t (f : Nat -> Nat) (h : forall n : Nat, f(n + 1) = f(n)) (n : Nat) : f(n) = f(0) := by\n  induction n with\n  | zero =>\n      refl\n  | succ k ih =>\n      rewrite -> h\n      exact ih",
    );
}

#[test]
fn one_side_of_an_equation_settles_the_other() {
    accepts(
        "theorem t (F : (Nat -> Nat) -> Nat) (h : forall f : Nat -> Nat, F(f) = f(succ(0))) : F(fun k : Nat => k + k) = 1 + 1 := by\n  have r : F(fun k : Nat => k + k) = 1 + 1 := h (fun k : Nat => k + k)\n  exact r",
    );
}
