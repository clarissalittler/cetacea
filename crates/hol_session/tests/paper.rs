//! Finished proofs told as paragraphs.

use hol_session::{analyze, Options, VirtualFs};

fn paper(source: &str) -> Vec<(usize, String)> {
    let fs = VirtualFs::default();
    let analysis = analyze(&fs, Options::default(), Some("t.ctea"), source, None);
    assert!(
        analysis.diagnostics.is_empty(),
        "{:?}",
        analysis.diagnostics
    );
    analysis
        .theorems
        .last()
        .unwrap()
        .paper
        .iter()
        .map(|paragraph| (paragraph.depth, paragraph.text.clone()))
        .collect()
}

#[test]
fn cases_are_labelled_and_indented() {
    let told = paper(
        "logic fol
theorem swap (P Q : Prop) : P \\/ Q -> Q \\/ P := by
  intro h
  cases h with
  | left hp =>
      right
      exact hp
  | right hq => left
                exact hq
",
    );
    assert_eq!(
        told,
        [
            (
                0,
                "Suppose `P \\/ Q`. We show `Q \\/ P`. We know `P \\/ Q`.".to_string()
            ),
            (
                1,
                "**Case 1.** Suppose `P`. It is enough to show `P`. We know this already."
                    .to_string()
            ),
            (
                1,
                "**Case 2.** Suppose `Q`. It is enough to show `Q`. We know this already."
                    .to_string()
            ),
        ]
    );
}

#[test]
fn a_short_claim_stays_in_its_paragraph_and_goals_are_announced() {
    let told = paper(
        "logic fol
theorem both (P Q R : Prop) : (P -> Q) -> P -> Q /\\ P := by
  intro h hp
  have hq : Q := by
    apply h
    exact hp
  split
  exact hq
  exact hp
",
    );
    assert_eq!(
        told,
        [
            (
                0,
                "Suppose `P -> Q` and `P`. We show `Q /\\ P`. We claim that `Q`. Since `P -> Q`, it is enough to show `P`. We know this already. There are two things to show: `Q` and `P`. We start with `Q`. We know this already."
                    .to_string()
            ),
            (
                0,
                "It remains to show `P`. We know this already.".to_string()
            ),
        ]
    );
}

#[test]
fn an_unfinished_proof_is_not_told() {
    let fs = VirtualFs::default();
    let source = "logic fol
theorem a (P : Prop) : P -> P := by
  intro h
  sorry
theorem b (P : Prop) : P -> P := by
  intro h
  exact a h
";
    let analysis = analyze(&fs, Options::default(), Some("t.ctea"), source, None);
    assert!(analysis.theorems[0].paper.is_empty());
    // Citing an open theorem leaves this proof complete in itself.
    assert_eq!(analysis.theorems[1].paper.len(), 1);
}

#[test]
fn an_example_from_an_existential_is_introduced_by_name() {
    let told = paper(
        "logic fol
sort Person
theorem first (P : Person -> Prop) (Q : Person -> Prop) : (exists x : Person, P(x) /\\ Q(x)) -> exists x : Person, P(x) := by
  intro h
  cases h with
  | intro x hx =>
      exists x
      exact hx.left
",
    );
    let text: String = told.into_iter().map(|(_, text)| text + "\n").collect();
    assert!(
        text.contains("So there is some `x` with `P(x) /\\ Q(x)`."),
        "{text}"
    );
}
