//! Strong induction, recurrences with two earlier terms, and case arms
//! written on one line; and the library files about gcd, functions,
//! relations and programs.

use hol_session::{Options, Session, VirtualFs};

fn check(source: &str) -> hol_session::CheckResult {
    let mut fs = VirtualFs::default();
    let lib = format!("{}/../../lib", env!("CARGO_MANIFEST_DIR"));
    for entry in std::fs::read_dir(lib).unwrap() {
        let path = entry.unwrap().path();
        let name = path.file_name().unwrap().to_string_lossy().to_string();
        fs.add(
            &format!("lib/{name}"),
            &std::fs::read_to_string(&path).unwrap(),
        );
    }
    Session::new(&fs, Options::default()).check(None, source)
}

fn messages(source: &str) -> Vec<String> {
    check(source)
        .diagnostics
        .iter()
        .map(|d| d.render())
        .collect()
}

const FIB: &str = "logic hol\nimport lib/choose.ctea\n
defrec fib (n : Nat) : Nat on n
| 0 => 0
| 1 => 1
| k + 2 => fib(k) + fib(k + 1)
";

#[test]
fn a_recurrence_may_use_two_earlier_terms() {
    let out = messages(&format!(
        "{FIB}
theorem ten : fib(10) = 55 := by
  decide
theorem one : fib(1) = 1 := by
  refl
theorem step (k : Nat) : fib(k + 2) = fib(k) + fib(k + 1) := by
  refl
"
    ));
    assert!(out.is_empty(), "{out:?}");
    let wrong = messages(&format!(
        "{FIB}\ntheorem bad : fib(10) = 54 := by\n  decide\n"
    ));
    assert_eq!(wrong.len(), 1, "{wrong:?}");
}

#[test]
fn a_recurrence_needs_both_starting_values() {
    let out = messages(
        "logic hol\nimport lib/choose.ctea
defrec g (n : Nat) : Nat on n
| 0 => 0
| k + 2 => g(k) + g(k + 1)
",
    );
    assert!(!out.is_empty());
}

#[test]
fn strong_induction_assumes_every_smaller_case() {
    let out = messages(&format!(
        "{FIB}
theorem grows (n : Nat) : 1 <= n -> 1 <= fib(n) := by
  intro h
  strong_induction n with ih
  cases n with
  | zero => arith
  | succ m =>
      cases m with
      | zero => decide
      | succ k =>
          have below : 1 <= fib(k + 1) := by
            apply ih
            arith
            arith
          have step : fib(k + 2) = fib(k) + fib(k + 1) := by
            refl
          show 1 <= fib(k + 2)
          arith
"
    ));
    assert!(out.is_empty(), "{out:?}");
}

#[test]
fn strong_induction_gives_no_more_than_that() {
    let out = messages(
        "logic hol\nimport lib/choose.ctea
theorem circular (n : Nat) : n < 5 := by
  strong_induction n with ih
  apply ih
  arith
",
    );
    assert!(!out.is_empty());
    let out = messages(
        "logic hol\nimport lib/divisibility.ctea
theorem not_nat (x : Int) : x = x := by
  strong_induction x with ih
  refl
",
    );
    assert_eq!(out.len(), 1, "{out:?}");
}

#[test]
fn gcds_are_computed_and_bad_programs_are_refused() {
    let out = messages(
        "logic hol
import lib/gcd.ctea
import lib/hoare.ctea
theorem a : gcd(1071, -462) = 21 := by
  decide
theorem b : Coprime(8, 15) := by
  decide
theorem inc : Triple(fun x : Int => x = 4, assign(fun x : Int => 2 * x), fun x : Int => x = 8) := by
  intro s t before run
  simp at run
  arith
",
    );
    assert!(out.is_empty(), "{out:?}");
    let out = messages(
        "logic hol
import lib/gcd.ctea
import lib/hoare.ctea
theorem inc : Triple(fun x : Int => x = 4, assign(fun x : Int => 2 * x), fun x : Int => x = 9) := by
  intro s t before run
  simp at run
  arith
",
    );
    assert_eq!(out.len(), 1, "{out:?}");
}
