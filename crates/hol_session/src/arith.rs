//! Arithmetic countermodels: a statement over `Nat` variables is tested
//! on small values by substituting numerals and normalizing with the
//! computation rules plus the decision rules (`x = x <-> True`,
//! propositional simplification). A statement that normalizes to `False`
//! for some assignment has no proof, and the assignment is reported.
//!
//! Numerals are unary, so normalizing `37 * x` at a few hundred points
//! takes seconds. A formula built only from the standard operations is
//! therefore computed with machine integers instead.

use std::collections::BTreeSet;

use hol_elab::Env;
use hol_kernel::{Name, Term, Type};
use hol_tactics::{normal_form, Rules, Subst};

const MAX_VARS: usize = 3;
const MAX_VALUE: u64 = 6;

fn nat() -> Type {
    Type::con("Nat", vec![])
}

/// Small values of a datatype, built from its constructors up to a
/// depth. Type parameters are instantiated at the given types.
fn small_values(env: &Env, ty: &Type, depth: u32) -> Vec<Term> {
    let Type::Con(name, args) = ty else {
        return Vec::new();
    };
    if depth == 0 {
        return Vec::new();
    }
    let Some(info) = env.theory().datatype(name.as_str()).cloned() else {
        return Vec::new();
    };
    let subst: hol_kernel::TypeSubst = info
        .params
        .iter()
        .cloned()
        .zip(args.iter().cloned())
        .collect();
    let mut out = Vec::new();
    for ctor in &info.ctors {
        let arg_types: Vec<Type> = ctor.args.iter().map(|t| t.subst(&subst)).collect();
        let Ok(head) = env
            .theory()
            .constant(ctor.name.clone(), Type::funs(&arg_types, ty.clone()))
        else {
            continue;
        };
        let mut combos: Vec<Vec<Term>> = vec![Vec::new()];
        for arg_ty in &arg_types {
            let values = small_values(env, arg_ty, depth - 1);
            let mut next = Vec::new();
            for combo in &combos {
                for value in &values {
                    let mut extended = combo.clone();
                    extended.push(value.clone());
                    next.push(extended);
                }
            }
            combos = next;
            if combos.len() > 64 {
                combos.truncate(64);
            }
        }
        for combo in combos {
            if let Ok(term) = Term::apps(&head, &combo) {
                out.push(term);
            }
        }
    }
    out
}

fn numeral(env: &Env, n: u64) -> Option<Term> {
    let zero = env.theory().constant("zero", nat()).ok()?;
    let succ = env
        .theory()
        .constant("succ", Type::fun(nat(), nat()))
        .ok()?;
    let mut term = zero;
    for _ in 0..n {
        term = Term::app(&succ, &term).ok()?;
    }
    Some(term)
}

fn has_binders(t: &Term) -> bool {
    t.dest_forall().is_some()
        || t.dest_exists().is_some()
        || t.is_lam()
        || match t.as_app() {
            Some((f, x)) => has_binders(f) || has_binders(x),
            None => false,
        }
}

/// Free variables in order of first occurrence, so reports read the way
/// the statement does.
fn free_vars_in_order(t: &Term) -> Vec<(Name, Type)> {
    fn walk(t: &Term, out: &mut Vec<(Name, Type)>) {
        match t.view() {
            hol_kernel::TermView::Free(name, ty) if !out.iter().any(|(n, _)| n == name) => {
                out.push((name.clone(), ty.clone()));
            }
            hol_kernel::TermView::App(f, x) => {
                walk(f, out);
                walk(x, out);
            }
            hol_kernel::TermView::Lam(_, _, body) => walk(body, out),
            _ => {}
        }
    }
    let mut out = Vec::new();
    walk(t, &mut out);
    out
}

/// The value of a closed instance under the standard reading.
#[derive(Clone, Copy, PartialEq)]
enum Value {
    Number(u64),
    Truth(bool),
}

/// Why a formula was not computed.
#[derive(Clone, Copy, PartialEq)]
enum Unknown {
    /// It mentions something other than the standard operations.
    Symbol,
    /// A number is too large. The rewriting rules would not do better.
    TooLarge,
}

/// Computes formulas over `Nat` directly.
struct Standard {
    /// Whether `pow`, which a file defines for itself, is exponentiation.
    pow: bool,
}

impl Standard {
    fn new(env: &Env) -> Standard {
        // Recursion equations determine the function, so `pow` is the
        // usual one when exponentiation satisfies all of them.
        let assumed = Standard { pow: true };
        let mut equations = env
            .all_equations()
            .filter(|(name, _)| name.as_str() == "pow")
            .peekable();
        let pow = equations.peek().is_some()
            && equations.all(|(_, thm)| assumed.holds_on_small_values(thm.concl()));
        Standard { pow }
    }

    fn holds_on_small_values(&self, equation: &Term) -> bool {
        let mut statement = equation.clone();
        while let Some((_, body)) = statement
            .dest_forall()
            .and_then(|lam| lam.open_fresh(&BTreeSet::new()))
        {
            statement = body;
        }
        let vars = free_vars_in_order(&statement);
        vars.len() <= 2
            && vars.iter().all(|(_, ty)| ty == &nat())
            && (0..16).all(|i| {
                let values: Vec<(&Name, u64)> =
                    vars.iter().map(|(n, _)| n).zip([i % 4, i / 4]).collect();
                self.value(&statement, &values) == Ok(Value::Truth(true))
            })
    }

    fn number(&self, t: &Term, vars: &[(&Name, u64)]) -> Result<u64, Unknown> {
        match self.value(t, vars)? {
            Value::Number(n) => Ok(n),
            Value::Truth(_) => Err(Unknown::Symbol),
        }
    }

    fn truth(&self, t: &Term, vars: &[(&Name, u64)]) -> Result<bool, Unknown> {
        match self.value(t, vars)? {
            Value::Truth(b) => Ok(b),
            Value::Number(_) => Err(Unknown::Symbol),
        }
    }

    fn value(&self, t: &Term, vars: &[(&Name, u64)]) -> Result<Value, Unknown> {
        use Value::{Number, Truth};
        if t.is_true() || t.is_false() {
            return Ok(Truth(t.is_true()));
        }
        if let Some(a) = t.dest_not() {
            return Ok(Truth(!self.truth(a, vars)?));
        }
        if let Some((a, b)) = t.dest_eq() {
            return Ok(Truth(self.value(a, vars)? == self.value(b, vars)?));
        }
        let connectives = [
            (t.dest_and(), (|a, b| a && b) as fn(bool, bool) -> bool),
            (t.dest_or(), |a, b| a || b),
            (t.dest_imp(), |a, b| !a || b),
        ];
        for (parts, connective) in connectives {
            if let Some((a, b)) = parts {
                return Ok(Truth(connective(
                    self.truth(a, vars)?,
                    self.truth(b, vars)?,
                )));
            }
        }
        if let Some((name, _)) = t.as_free() {
            let (_, value) = vars
                .iter()
                .find(|(n, _)| *n == name)
                .ok_or(Unknown::Symbol)?;
            return Ok(Number(*value));
        }
        let small = |n: Option<u64>| n.map(Number).ok_or(Unknown::TooLarge);
        let (head, args) = t.strip_app();
        let (name, _) = head.as_const().ok_or(Unknown::Symbol)?;
        let args = args
            .iter()
            .map(|arg| self.number(arg, vars))
            .collect::<Result<Vec<u64>, _>>()?;
        Ok(match (name.as_str(), args.as_slice()) {
            ("zero", []) => Number(0),
            ("succ", [a]) => small(a.checked_add(1))?,
            ("pred", [a]) => Number(a.saturating_sub(1)),
            ("add", [a, b]) => small(a.checked_add(*b))?,
            ("sub", [a, b]) => Number(a.saturating_sub(*b)),
            ("mul", [a, b]) => small(a.checked_mul(*b))?,
            ("pow", [a, n]) if self.pow => {
                small(u32::try_from(*n).ok().and_then(|n| a.checked_pow(n)))?
            }
            ("le", [a, b]) => Truth(a <= b),
            ("lt", [a, b]) => Truth(a < b),
            _ => return Err(Unknown::Symbol),
        })
    }
}

/// A falsifying assignment of small numbers, described as `n = 2, m = 0`.
pub fn arithmetic_countermodel(env: &Env, statement: &Term) -> Option<String> {
    if env.sort("Nat").is_none() || has_binders(statement) {
        return None;
    }
    let vars = free_vars_in_order(statement);
    if vars.is_empty() || vars.len() > MAX_VARS {
        return None;
    }
    // Candidate values per variable: numerals for Nat, small constructor
    // trees for other datatypes.
    let mut domains: Vec<Vec<Term>> = Vec::new();
    for (_, ty) in &vars {
        let values = if ty == &nat() {
            (0..=MAX_VALUE).filter_map(|n| numeral(env, n)).collect()
        } else {
            small_values(env, ty, 3)
        };
        if values.is_empty() {
            return None;
        }
        domains.push(values);
    }
    let standard = Standard::new(env);
    let all_numbers = vars.iter().all(|(_, ty)| ty == &nat());
    let mut subst = Subst::new();
    let mut rules = Rules::evaluating(env, &mut subst);
    rules.with_decision_rules(&mut subst);
    let total: usize = domains.iter().map(|d| d.len()).product();
    if total > 2000 {
        return None;
    }
    for index in 0..total {
        let mut choice = Vec::new();
        let mut numbers = Vec::new();
        let mut rest = index;
        for ((name, _), domain) in vars.iter().zip(&domains) {
            numbers.push((name, (rest % domain.len()) as u64));
            choice.push(&domain[rest % domain.len()]);
            rest /= domain.len();
        }
        let computed = if all_numbers {
            standard.truth(statement, &numbers)
        } else {
            Err(Unknown::Symbol)
        };
        let verdict = match computed {
            Ok(truth) => truth,
            Err(Unknown::TooLarge) => continue,
            Err(Unknown::Symbol) => {
                let bindings: Vec<(Term, Term)> = vars
                    .iter()
                    .zip(&choice)
                    .map(|((name, ty), value)| {
                        (Term::free(name.clone(), ty.clone()), (*value).clone())
                    })
                    .collect();
                let instance = statement.subst_free(&bindings).ok()?;
                let result = normal_form(&subst, &rules, &instance);
                // The rules may not decide this instance; then say
                // nothing rather than something wrong.
                if !result.is_true() && !result.is_false() {
                    return None;
                }
                result.is_true()
            }
        };
        if !verdict {
            let description = vars
                .iter()
                .zip(&choice)
                .map(|((name, _), value)| format!("{name} = {}", hol_elab::print_term(env, value)))
                .collect::<Vec<_>>()
                .join(", ");
            return Some(description);
        }
    }
    None
}
