//! Real numbers: fractions, order, and what is reported about axioms.

use hol_session::{CheckResult, Options, Session, VirtualFs};

fn check(theorems: &[&str]) -> CheckResult {
    let mut fs = VirtualFs::default();
    for name in [
        "prop",
        "eq",
        "fol",
        "set",
        "fun",
        "nat",
        "list",
        "finite",
        "card",
        "count",
        "integers",
        "divisibility",
        "reals",
    ] {
        let path = format!("{}/../../lib/{name}.ctea", env!("CARGO_MANIFEST_DIR"));
        if let Ok(text) = std::fs::read_to_string(path) {
            fs.add(&format!("lib/{name}.ctea"), &text);
        }
    }
    let mut source = String::from("logic hol\nimport lib/reals.ctea\n");
    for (i, statement) in theorems.iter().enumerate() {
        source.push_str(&format!("theorem t{i} {statement} := by\n  arith\n"));
    }
    Session::new(&fs, Options::default()).check(None, &source)
}

fn errors(result: &CheckResult) -> Vec<String> {
    result.diagnostics.iter().map(|d| d.render()).collect()
}

#[test]
fn arith_works_on_real_numbers() {
    let result = check(&[
        ": 1 / 2 + 1 / 3 = 5 / 6",
        "(x y : Real) : x < y -> x < (x + y) / 2",
        "(x y : Real) : (x + y)^2 - (x - y)^2 = 4 * x * y",
        "(x : Real) : 2 * x = 7 -> x = 7 / 2",
        "(x y : Real) : x <= y -> not (x = y) -> x < y",
        "(x : Real) : 0 <= x -> x < 1 / 2 -> 3 * x < 2",
        "(m n : Int) : Real.ofInt(m - 2 * n) = Real.ofInt(m) - 2 * Real.ofInt(n)",
        "(x : Real) : x / 2 + x / 2 = x",
    ]);
    assert!(result.ok(), "{:?}", errors(&result));
}

#[test]
fn whole_number_reasoning_is_not_used_on_reals() {
    let result = check(&[
        "(x : Real) : 0 < x -> 1 <= x",
        "(x : Real) : 2 * x = 7 -> False",
        "(x y : Real) : y * (x / y) = x",
        "(x : Real) : x / 0 = 0",
    ]);
    assert_eq!(errors(&result).len(), 4, "{:?}", errors(&result));
}

#[test]
fn a_theorem_about_reals_says_what_it_assumes() {
    let result = check(&["(x y : Real) : x + y = y + x"]);
    let line = result
        .decls
        .iter()
        .find(|d| d.name == "t0")
        .map(|d| d.render());
    assert_eq!(
        line.as_deref(),
        Some("accepted theorem t0 (constructive; axioms: the real numbers)")
    );
}

#[test]
fn integers_are_not_divided() {
    let result = check(&["(x : Int) : x / 2 = x"]);
    assert!(
        errors(&result)
            .join("\n")
            .contains("`/` divides real numbers"),
        "{:?}",
        errors(&result)
    );
}
