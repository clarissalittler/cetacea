//! Counterexamples among natural numbers, integers and real numbers.

use hol_session::arith::arithmetic_countermodel;
use hol_session::{CheckResult, Options, RealFs, Session};

fn check(source: &str) -> CheckResult {
    let lib = format!("{}/../../lib", env!("CARGO_MANIFEST_DIR"));
    let opts = Options {
        std_dir: Some(lib),
        ..Options::default()
    };
    Session::new(&RealFs, opts).check(None, source)
}

/// What each statement is false for, or "" when nothing is reported.
fn found(library: &str, statements: &[&str]) -> Vec<String> {
    let mut source = format!("logic hol\nimport std/{library}.ctea\n");
    for (i, statement) in statements.iter().enumerate() {
        source.push_str(&format!("theorem t{i} {statement} := by\n  sorry\n"));
    }
    let result = check(&source);
    let errors: Vec<String> = result.diagnostics.iter().map(|d| d.render()).collect();
    assert!(errors.is_empty(), "{errors:?}");
    (0..statements.len())
        .map(|i| {
            let info = result.env.theorem(&format!("t{i}")).unwrap();
            arithmetic_countermodel(&result.env, info.thm.concl()).unwrap_or_default()
        })
        .collect()
}

#[test]
fn integers_with_definitions_and_many_variables() {
    let statements = [
        "(a b x y : Int) : a = 2 * x -> b = 2 * y -> a + b = 2 * (x * y)",
        "(a b c : Int) : Divides(a, b * c) -> Divides(a, b) \\/ Divides(a, c)",
        ": forall n : Int, Odd(n) -> Even(n)",
        "(n : Int) : 0 <= n",
        "(n : Int) : Prime(n) -> Odd(n)",
        "(a b : Int) : Even(a * b) -> Even(a)",
        "(m n d : Int) : 0 < d -> mod(m, d) = mod(n, d) -> m = n",
    ];
    assert_eq!(
        found("divisibility", &statements),
        [
            "a = 2, x = 1, b = 0, y = 0",
            "a = 4, b = 2, c = 2",
            "n = 1",
            "n = -1",
            "n = 2",
            "a = 1, b = 0",
            "d = 1, m = 1, n = 0",
        ]
    );
}

#[test]
fn real_numbers_include_fractions() {
    let statements = [
        "(x : Real) : x <= x * x",
        "(x y : Real) : floor(x + y) = floor(x) + floor(y)",
        "(x : Real) : 0 < x -> 1 <= x",
    ];
    assert_eq!(
        found("reals", &statements),
        ["x = 1/2", "x = 1/2, y = 1/2", "x = 1/2"]
    );
}

#[test]
fn what_is_not_known_is_not_reported() {
    let statements = [
        // True, but only by an argument that small values do not give.
        "(a b c : Int) : Prime(a) -> Divides(a, b * c) -> Divides(a, b) \\/ Divides(a, c)",
        // Nothing is said about division by zero.
        "(x : Real) : x / 0 = 0",
        "(x : Real) : x * x = 2 -> Irrational(x)",
        "(f : Real -> Real) (x : Real) : f(x) = x",
        ": exists x : Real, x * x = 2",
        ": exists n : Nat, n * n = 10000",
        "(P : Prop) (x : Real) : P -> x = 0",
    ];
    assert_eq!(found("reals", &statements), ["", "", "", "", "", "", ""]);
}

#[test]
fn no_theorem_of_the_library_is_refuted() {
    // Theorems that were proved are true, so a value reported for any of
    // them would be a mistake in the search.
    for library in [
        "reals",
        "choose",
        "probability",
        "isomorphism",
        "numbers",
        "prelude",
    ] {
        let result = check(&format!("logic hol\nimport std/{library}.ctea\n"));
        assert!(result.ok());
        let mut count = 0;
        for info in result.env.theorems() {
            let found = arithmetic_countermodel(&result.env, info.thm.concl());
            assert_eq!(found, None, "{}", info.name);
            count += 1;
        }
        assert!(count > 5);
    }
}
