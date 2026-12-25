//! Regular expressions: `decide` settles whether a string matches.

use hol_session::{Options, Session, VirtualFs};

fn run(body: &str) -> Vec<String> {
    let mut fs = VirtualFs::default();
    for name in ["prop", "eq", "fol", "set", "fun", "nat", "list", "language"] {
        let path = format!("{}/../../lib/{name}.ctea", env!("CARGO_MANIFEST_DIR"));
        if let Ok(text) = std::fs::read_to_string(path) {
            fs.add(&format!("lib/{name}.ctea"), &text);
        }
    }
    let source = format!(
        "logic hol\nimport lib/language.ctea\ndata Bit\n| o\n| i\n\
         def ends : Regex Bit := seq(star(alt(char(o), char(i))), text([o, i]))\n{body}"
    );
    Session::new(&fs, Options::default())
        .check(None, &source)
        .diagnostics
        .iter()
        .map(|d| d.render())
        .collect()
}

/// One message for each statement that `decide` does not prove.
fn undecided(statements: &[&str]) -> Vec<String> {
    let theorems: Vec<String> = statements
        .iter()
        .enumerate()
        .map(|(i, statement)| format!("theorem t{i} : {statement} := by\n  decide\n"))
        .collect();
    run(&theorems.concat())
}

#[test]
fn membership_is_computed_either_way() {
    let errors = undecided(&[
        "[i, o, o, i] in Language(ends)",
        "not ([i, o, o, i, o] in Language(ends))",
        "not Matches(ends, [])",
        "[] in Language(star(char(o)))",
        "[o, o] in Language(star(star(char(o))))",
        "Matches(times(char(i), 3), [i, i, i])",
        "not Matches(plus(char(i)), [])",
        "Matches(optional(char(i)), [])",
        "[2, 3, 2] in Language(star(oneOf([2, 3])))",
    ]);
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn a_wrong_answer_is_refused() {
    let errors = undecided(&[
        "[i, o] in Language(ends)",
        "not (Matches(ends, [o, i]))",
        "[] in Language(plus(char(o)))",
    ]);
    assert_eq!(errors.len(), 3, "{errors:?}");
}

#[test]
fn a_claim_about_every_short_string_is_finite() {
    let errors = run(
        "theorem t : forall w : List Bit, length(w) <= 4 -> w in Language(ends) \
         -> not (w in Language(star(char(o)))) := by\n  \
         rewrite -> every_string_up_to\n  decide\n",
    );
    assert!(errors.is_empty(), "{errors:?}");
}
