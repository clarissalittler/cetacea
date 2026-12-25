//! Integers: the ordinary symbols, `arith`, and computing with them.

use hol_session::{Options, Session, VirtualFs};

fn check(source: &str) -> hol_session::CheckResult {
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
    ] {
        let path = format!("{}/../../lib/{name}.ctea", env!("CARGO_MANIFEST_DIR"));
        if let Ok(text) = std::fs::read_to_string(path) {
            fs.add(&format!("lib/{name}.ctea"), &text);
        }
    }
    Session::new(&fs, Options::default()).check(None, source)
}

/// Checks several one-tactic theorems at once, since the library takes a
/// moment to load. Returns the messages.
fn run(theorems: &[(&str, &str)]) -> Vec<String> {
    let mut source = String::from("logic hol\nimport lib/divisibility.ctea\n");
    for (i, (statement, tactic)) in theorems.iter().enumerate() {
        source.push_str(&format!("theorem t{i} {statement} := by\n  {tactic}\n"));
    }
    check(&source)
        .diagnostics
        .iter()
        .map(|d| d.render())
        .collect()
}

#[test]
fn integers_use_the_ordinary_symbols() {
    let errors = run(&[
        ("(x y : Int) : (x - y) * (x + y) = x^2 - y^2", "arith"),
        ("(x y : Int) : x - y <= 3 -> y < -2 -> x <= 0", "arith"),
        ("(x : Int) : 2 * x = 7 -> False", "arith"),
        ("(x y z : Int) : x - (y - z) = -(y - x) + z", "arith"),
        ("(x : Int) : x in {1, -2, 3} -> x < 4", "auto"),
        ("(a b : Nat) : a + b = b + a", "arith"),
        (": -3 * 5 = -15", "refl"),
        (": (-2)^3 = -8", "decide"),
        (": 0 < (1 : Int)", "decide"),
        ("(n : Nat) : 0 <= Int.of(n) * 2 + 1", "arith"),
    ]);
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn remainders_divisibility_and_primes_are_computed() {
    let errors = run(&[
        (": mod(-7, 3) = 2 /\\ div(-7, 3) = -3", "decide"),
        (": mod(1000003, 97) = 30", "decide"),
        (": Divides(-7, 91) /\\ not Divides(0, 3)", "decide"),
        (": Prime(997) /\\ not Prime(91) /\\ not Prime(-3)", "decide"),
        ("(n : Int) : mod(n, 4) = 3 -> mod(n, 2) = 1", "arith"),
        ("(n : Int) : mod(n + 6, 3) = mod(n, 3)", "arith"),
    ]);
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn negatives_are_shown_the_way_they_are_written() {
    let errors = run(&[("(x : Int) : x - 5 = -x * (-2)", "simp")]).join("\n");
    assert!(errors.contains("x - 5 = (-x) * (-2)"), "{errors}");
}

#[test]
fn a_false_claim_about_integers_is_refused() {
    let errors = run(&[
        ("(x : Int) : 0 <= x * x", "arith"),
        ("(x y : Int) : x - y = y - x", "arith"),
        (": Prime(91)", "decide"),
    ]);
    assert_eq!(errors.len(), 3, "{errors:?}");
}

#[test]
fn natural_numbers_have_no_negatives() {
    let result = check("logic fol_nat\ntheorem t (n : Nat) : n = -1 := by\n  arith\n");
    let text: Vec<String> = result.diagnostics.iter().map(|d| d.render()).collect();
    assert!(
        text.join("\n")
            .contains("natural numbers have no negatives"),
        "{text:?}"
    );
}
