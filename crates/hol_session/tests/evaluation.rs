//! Evaluating closed terms: `decide` and `refl` on real calculations.

use hol_session::{Options, Session, VirtualFs};

fn check(source: &str) -> hol_session::CheckResult {
    let fs = VirtualFs::default();
    Session::new(&fs, Options::default()).check(None, source)
}

/// The messages, from a run with the stack the command line tool uses.
fn errors(source: &str) -> Vec<String> {
    let source = source.to_string();
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(move || {
            let result = check(&source);
            result.diagnostics.iter().map(|d| d.render()).collect()
        })
        .expect("spawn")
        .join()
        .expect("the checker must not overflow its stack")
}

const DEFS: &str = "logic hol
defrec pow (a : Nat) (n : Nat) : Nat on n
| zero => 1
| succ k => pow(a, k) * a
defrec total (n : Nat) : Nat
| zero => 0
| succ k => total(k) + succ(k)
data Suit
| hearts
| spades
data Rank
| ace
| king
| queen
";

#[test]
fn large_calculations_are_quick() {
    let found = errors(&format!(
        "{DEFS}theorem a : pow(26, 5) = 11881376 := by\n  refl\n\
         theorem b : 11 * (pow(26, 4) + pow(26, 5)) = 135721872 := by\n  decide\n\
         theorem c : total(300) = 45150 := by\n  decide\n"
    ));
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn recursion_that_is_too_deep_is_refused_rather_than_overflowing() {
    let found = errors(&format!(
        "{DEFS}theorem c : total(100000) = 5000050000 := by\n  decide\n"
    ));
    assert!(!found.is_empty());
}

#[test]
fn quantifiers_run_over_pairs_of_finite_types() {
    let found = errors(&format!(
        "{DEFS}theorem a : forall c : Prod Suit Rank, exists d : Prod Suit Rank, not (fst(d) = fst(c)) /\\ snd(d) = snd(c) := by\n  decide\n"
    ));
    assert!(found.is_empty(), "{found:?}");
    let wrong = errors(&format!(
        "{DEFS}theorem a : forall c : Prod Suit Rank, fst(c) = hearts := by\n  decide\n"
    ));
    assert!(wrong.iter().any(|e| e.contains("it is false")), "{wrong:?}");
}
