//! `arith`: linear arithmetic over the hypotheses.

use hol_session::{Options, Session, VirtualFs};

fn check(source: &str) -> hol_session::CheckResult {
    let fs = VirtualFs::default();
    Session::new(&fs, Options::default()).check(None, source)
}

fn accepts(statement: &str) {
    let source = format!("logic fol_nat\ntheorem t {statement} := by\n  arith\n");
    let result = check(&source);
    let errors: Vec<String> = result.diagnostics.iter().map(|d| d.render()).collect();
    assert!(result.ok(), "{statement}: {errors:?}");
}

fn rejects(statement: &str) -> String {
    let source = format!("logic fol_nat\ntheorem t {statement} := by\n  arith\n");
    let result = check(&source);
    assert!(!result.ok(), "{statement} should not follow");
    result
        .diagnostics
        .iter()
        .map(|d| d.render())
        .collect::<Vec<_>>()
        .join("\n")
}

#[test]
fn it_multiplies_out_and_collects() {
    accepts("(x y : Nat) : (x + y) * (x + y) = x * x + 2 * x * y + y * y");
    accepts("(a b c : Nat) : (a + b) * c * (a + 1) = a*a*c + b*c + a*c + a*b*c");
    accepts("(x y : Nat) (h : x * y = 12) : 1000 * (x * y) + 1 = 12001");
}

#[test]
fn it_combines_hypotheses() {
    accepts("(x y z : Nat) (h : x + 2 * y = z) (g : z <= 2 * y) : x = 0");
    accepts("(x y : Nat) (h : x < y) : x + 1 <= y /\\ not (y <= x)");
    accepts("(x y : Nat) (h : not (x = y)) (k : x <= y) : x < y");
    accepts("(x y : Nat) : x = y \\/ x < y \\/ y < x");
    accepts("(P : Prop) (x : Nat) (h : x < x) : P");
    accepts("(x y : Nat) (h : x = 3 \\/ x = 5) (g : y = 2 * x) : 6 <= y");
    accepts("(x y : Nat) : 2 * x = 2 * y <-> x = y");
}

#[test]
fn it_uses_that_numbers_are_whole_and_not_negative() {
    accepts("(x y : Nat) (h : 2 * x = 2 * y + 1) : False");
    accepts("(x y : Nat) (h : 3 * x + 5 * y = 7) (k : 1 <= y) (m : 0 < x) : False");
    accepts("(x y : Nat) (h : 5 * x <= 5 * y + 4) : x <= y");
}

#[test]
fn it_knows_that_subtraction_stops_at_zero() {
    accepts("(x y : Nat) (h : y <= x) : (x - y) + y = x");
    accepts("(x y : Nat) (h : x <= y) : x - y = 0");
    accepts("(x : Nat) : x - 1 <= x");
}

#[test]
fn it_refuses_what_does_not_follow() {
    rejects("(x y : Nat) (h : x <= y) : y <= x");
    // True of integers, false of truncated subtraction.
    rejects("(x y : Nat) : (x - y) + y = x");
    let message = rejects("(x y : Nat) (h : x <= y) : x + x = y + 3");
    assert!(message.contains("it asks for `2 * x = y + 3`"), "{message}");
}

#[test]
fn it_takes_extra_facts() {
    let result = check(
        "logic hol\n\
         theorem t (f : Nat -> Nat) (h : forall n : Nat, f(n) <= n) : f(3) + f(4) <= 7 := by\n  arith [h 3, h 4]\n",
    );
    let errors: Vec<String> = result.diagnostics.iter().map(|d| d.render()).collect();
    assert!(result.ok(), "{errors:?}");
}

#[test]
fn it_is_refused_where_arithmetic_is_done_by_hand() {
    let fs = VirtualFs::default();
    let mut opts = Options::default();
    opts.policy.arithmetic_by_hand = true;
    let result = Session::new(&fs, opts).check(
        None,
        "logic fol_nat\ntheorem t (n : Nat) : 0 + n = n := by\n  arith\n",
    );
    assert!(!result.ok());
}
