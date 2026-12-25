//! Printing kernel terms back in surface syntax: `f(x, y)`, `x in A`,
//! `forall x y : T, P(x)`, `{ x : T | P }`, decimal numerals, and folded
//! definitions.

use std::collections::BTreeSet;

use hol_kernel::{fresh_name, Name, Term, TermView, Type, EXISTS, FORALL, SET_OF};

use crate::env::Env;

const PREC_IMP: u8 = 10;
const PREC_IFF: u8 = 20;
const PREC_OR: u8 = 30;
const PREC_AND: u8 = 40;
const PREC_NOT: u8 = 50;
const PREC_REL: u8 = 60;
const PREC_ADD: u8 = 70;
const PREC_MUL: u8 = 80;
const PREC_POW: u8 = 90;
const PREC_APP: u8 = 100;
const PREC_BINDER: u8 = 5;

pub fn print_term(env: &Env, term: &Term) -> String {
    let free = term.free_var_names();
    let mut printer = Printer {
        env,
        free: &free,
        bound: Vec::new(),
        out: String::new(),
    };
    printer.term(term, 0);
    printer.out
}

pub fn print_type(ty: &Type) -> String {
    ty.to_string()
}

struct Printer<'a> {
    env: &'a Env,
    free: &'a BTreeSet<Name>,
    bound: Vec<Name>,
    out: String,
}

/// `Nat -> Nat -> Nat`: only this `pow` is written `^`, since the name is
/// not reserved.
pub(crate) fn is_nat_operation(ty: &Type) -> bool {
    let nat = Type::con("Nat", vec![]);
    *ty == Type::funs(&[nat.clone(), nat.clone()], nat)
}

/// The symbol for a word or ASCII operator, where they differ.
fn symbol_for(word: &'static str) -> &'static str {
    match word {
        "/\\" => "∧",
        "\\/" => "∨",
        "->" => "→",
        "<->" => "↔",
        "in" => "∈",
        "subset" => "⊆",
        "<=" => "≤",
        "forall" => "∀",
        "exists" => "∃",
        other => other,
    }
}

/// The operations on sets that are written between their operands.
fn set_infix(name: &str) -> Option<&'static str> {
    Some(match name {
        "inter" => "∩",
        "union" => "∪",
        "diff" => "∖",
        "prod" => "×",
        _ => return None,
    })
}

/// `{a, b}` is `union(singleton(a), singleton(b))`: its elements.
fn listed_elements<'t>(t: &'t Term, out: &mut Vec<&'t Term>) -> bool {
    let (head, args) = t.strip_app();
    if head.is_const_named("singleton") && args.len() == 1 {
        out.push(args[0]);
        return true;
    }
    head.is_const_named("union")
        && args.len() == 2
        && args[0].strip_app().0.is_const_named("singleton")
        && listed_elements(args[0], out)
        && listed_elements(args[1], out)
}

/// The elements of `cons(a, cons(b, nil))`, which is written `[a, b]`.
fn list_elements(t: &Term) -> Option<Vec<&Term>> {
    let mut elements = Vec::new();
    let mut rest = t;
    loop {
        let (head, args) = rest.strip_app();
        match args.as_slice() {
            [first, tail] if head.is_const_named("cons") => {
                elements.push(*first);
                rest = tail;
            }
            [] if head.is_const_named("nil") && !elements.is_empty() => return Some(elements),
            _ => return None,
        }
    }
}

fn infix_symbol(name: &str, ty: &Type) -> Option<(&'static str, u8, bool)> {
    // (symbol, precedence, right associative)
    let other_numbers = crate::num::number_operation(name);
    let name = other_numbers.map_or(name, |(_, op)| op);
    Some(match name {
        // Conjunction and disjunction parse right-associatively but print
        // nested groups with explicit parentheses, as textbooks do.
        "and" => ("/\\", PREC_AND, false),
        "or" => ("\\/", PREC_OR, false),
        "imp" => ("->", PREC_IMP, true),
        "eq" => {
            let is_prop = ty.as_fun().map(|(dom, _)| dom.is_prop()).unwrap_or(false);
            if is_prop {
                ("<->", PREC_IFF, true)
            } else {
                ("=", PREC_REL, false)
            }
        }
        "mem" => ("in", PREC_REL, false),
        "subset" => ("subset", PREC_REL, false),
        "add" => ("+", PREC_ADD, false),
        "sub" => ("-", PREC_ADD, false),
        "mul" => ("*", PREC_MUL, false),
        "div" if other_numbers.is_some() => ("/", PREC_MUL, false),
        "pow" if other_numbers.is_some() || is_nat_operation(ty) => ("^", PREC_POW, true),
        "le" => ("<=", PREC_REL, false),
        "lt" => ("<", PREC_REL, false),
        _ => return None,
    })
}

impl Printer<'_> {
    /// Variables and declared predicates, functions, definitions, and
    /// constructors read well on their own; logical constants do not.
    fn is_user_symbol(&self, t: &Term) -> bool {
        if t.as_free().is_some() {
            return true;
        }
        match t.as_const() {
            Some((name, _)) => matches!(
                self.env.constant_by_exact_name(name).map(|c| c.kind),
                Some(
                    crate::env::SymbolKind::Pred
                        | crate::env::SymbolKind::Func
                        | crate::env::SymbolKind::Def
                        | crate::env::SymbolKind::Ctor
                )
            ),
            None => false,
        }
    }

    fn taken(&self, name: &Name) -> bool {
        self.free.contains(name) || self.bound.contains(name)
    }

    fn paren(&mut self, needed: bool, inner: impl FnOnce(&mut Self)) {
        if needed {
            self.out.push('(');
        }
        inner(self);
        if needed {
            self.out.push(')');
        }
    }

    fn term(&mut self, t: &Term, prec: u8) {
        if let Some(n) = crate::num::numeral_value(t) {
            self.out.push_str(&n.to_string());
            return;
        }
        if let Some(lam) = t.dest_forall() {
            return self.quantifier("forall", FORALL, lam, prec);
        }
        if let Some(lam) = t.dest_exists() {
            return self.quantifier("exists", EXISTS, lam, prec);
        }
        if let Some(p) = t.dest_not() {
            if self.env.symbols {
                let relation = p
                    .dest_mem()
                    .map(|sides| (sides, " ∉ "))
                    .or_else(|| p.dest_eq().map(|sides| (sides, " ≠ ")))
                    .filter(|((left, _), _)| !left.ty().is_prop());
                if let Some(((left, right), symbol)) = relation {
                    return self.paren(prec > PREC_REL, |p| {
                        p.term(left, PREC_REL + 1);
                        p.out.push_str(symbol);
                        p.term(right, PREC_REL + 1);
                    });
                }
                return self.paren(prec > PREC_NOT, |p_| {
                    p_.out.push('¬');
                    // `¬P(a)` and `¬(P ∧ Q)`, never `¬A ⊆ B`.
                    p_.term(p, PREC_POW);
                });
            }
            return self.paren(prec > PREC_NOT, |p_| {
                p_.out.push_str("not ");
                p_.term(p, PREC_NOT);
            });
        }
        let (head, args) = t.strip_app();
        if let (Some((name, _)), [arg]) = (head.as_const(), args.as_slice()) {
            let value = crate::num::numeral_value(arg);
            match (name.as_str(), value) {
                ("Int.of" | "Real.of", Some(n)) => {
                    self.out.push_str(&n.to_string());
                    return;
                }
                ("Int.negSucc", Some(n)) => {
                    let n = n + 1u32;
                    return self.paren(prec > PREC_MUL, |p| p.out.push_str(&format!("-{n}")));
                }
                ("Int.neg" | "Real.neg", _) => {
                    return self.paren(prec > PREC_MUL, |p| {
                        p.out.push('-');
                        p.term(arg, PREC_POW);
                    });
                }
                _ => {}
            }
        }
        if let Some((name, ty)) = head.as_const() {
            if let Some(elements) = list_elements(t) {
                self.out.push('[');
                for (i, element) in elements.iter().enumerate() {
                    if i > 0 {
                        self.out.push_str(", ");
                    }
                    self.term(element, 0);
                }
                self.out.push(']');
                return;
            }
            if self.env.symbols && self.set_operation(t, name.as_str(), &args, prec) {
                return;
            }
            if args.len() == 2 {
                if let Some((symbol, own, right_assoc)) = infix_symbol(name.as_str(), ty) {
                    let (left_prec, right_prec) = if right_assoc {
                        (own + 1, own)
                    } else {
                        (own + 1, own + 1)
                    };
                    let right_is_binder = is_binder_form(args[1]);
                    return self.paren(prec > own, |p| {
                        p.term(args[0], left_prec);
                        p.out.push(' ');
                        p.push_word(symbol);
                        p.out.push(' ');
                        p.term(args[1], if right_is_binder { 0 } else { right_prec });
                    });
                }
            }
            if name.as_str() == SET_OF && args.len() == 1 && args[0].is_lam() {
                return self.set_builder(args[0]);
            }
            if (name.as_str() == "empty" || name.as_str() == "univ") && args.is_empty() {
                if let Type::Con(_, targs) = ty {
                    if targs.len() == 1 {
                        self.out.push_str(&format!("{name}({})", targs[0]));
                        return;
                    }
                }
            }
            if args.is_empty() {
                self.out.push_str(name.as_str());
                return;
            }
            return self.application(name.as_str(), &args, prec);
        }
        match t.view() {
            TermView::Free(name, _) => {
                if args.is_empty() {
                    self.out.push_str(name.as_str());
                } else {
                    let name = name.to_string();
                    self.application(&name, &args, prec);
                }
            }
            TermView::Bound(index, _) => {
                let depth = self.bound.len();
                let name = if (index as usize) < depth {
                    self.bound[depth - 1 - index as usize].to_string()
                } else {
                    format!("#{index}")
                };
                if args.is_empty() {
                    self.out.push_str(&name);
                } else {
                    self.application(&name, &args, prec);
                }
            }
            TermView::Const(..) => unreachable!("handled above"),
            TermView::App(..) => {
                // Head is a lambda or another application: print curried.
                self.paren(prec > PREC_APP, |p| {
                    p.term(head, PREC_APP + 1);
                    p.out.push('(');
                    for (i, arg) in args.iter().enumerate() {
                        if i > 0 {
                            p.out.push_str(", ");
                        }
                        p.term(arg, 0);
                    }
                    p.out.push(')');
                });
            }
            TermView::Lam(..) => match eta_contract(t).filter(|c| self.is_user_symbol(c)) {
                Some(contracted) => self.term(&contracted, prec),
                None => self.lambda(t, prec),
            },
        }
    }

    /// A connective, relation or quantifier, in words or as a symbol.
    fn push_word(&mut self, word: &'static str) {
        self.out.push_str(if self.env.symbols {
            symbol_for(word)
        } else {
            word
        });
    }

    /// Writes `A ∩ B`, `Aᶜ`, `⋃F` and the like. An operand that is itself
    /// `A ∩ B` keeps its parentheses, so no one needs to know which of
    /// `∩` and `∪` binds tighter. False if this is something else.
    fn set_operation(&mut self, t: &Term, name: &str, args: &[&Term], prec: u8) -> bool {
        let mut elements = Vec::new();
        if listed_elements(t, &mut elements) {
            self.out.push('{');
            for (i, element) in elements.iter().enumerate() {
                if i > 0 {
                    self.out.push_str(", ");
                }
                self.term(element, 0);
            }
            self.out.push('}');
            return true;
        }
        match (name, args) {
            ("empty", []) => self.out.push('∅'),
            ("pair", [_, _]) => self.application("", args, prec),
            ("compl", [set]) => {
                self.term(set, PREC_APP);
                self.out.push('ᶜ');
            }
            ("powerset", [set]) => self.application("𝒫", &[set], prec),
            ("bigunion" | "biginter", [family]) => self.paren(prec > PREC_POW, |p| {
                p.out.push(if name == "bigunion" { '⋃' } else { '⋂' });
                let braces = listed_elements(family, &mut Vec::new())
                    || family.strip_app().0.is_const_named(SET_OF);
                let atom = braces || family.strip_app().1.is_empty();
                p.paren(!atom, |p| p.term(family, 0));
            }),
            (_, [left, right]) => {
                let Some(symbol) = set_infix(name) else {
                    return false;
                };
                self.paren(prec > PREC_ADD, |p| {
                    p.term(left, PREC_POW);
                    p.out.push_str(&format!(" {symbol} "));
                    p.term(right, PREC_POW);
                });
            }
            _ => return false,
        }
        true
    }

    fn application(&mut self, name: &str, args: &[&Term], _prec: u8) {
        self.out.push_str(name);
        self.out.push('(');
        for (i, arg) in args.iter().enumerate() {
            if i > 0 {
                self.out.push_str(", ");
            }
            self.term(arg, 0);
        }
        self.out.push(')');
    }

    /// Collects a run of nested binders of one kind, pushing fresh names
    /// onto the bound stack. Returns the binders and the innermost body.
    fn collect_binders(
        &mut self,
        lam: &Term,
        next: impl Fn(&Term) -> Option<Term>,
    ) -> (Vec<(Name, Type)>, Term) {
        let mut binders = Vec::new();
        let mut current = lam.clone();
        loop {
            let TermView::Lam(name, ty, body) = current.view() else {
                unreachable!("binder run starts with a lambda");
            };
            let fresh = fresh_name(name, |candidate| self.taken(candidate));
            binders.push((fresh.clone(), ty.clone()));
            self.bound.push(fresh);
            let body = body.clone();
            match next(&body) {
                Some(inner) => current = inner,
                None => return (binders, body),
            }
        }
    }

    /// Writes `x y : T, ` groups, one group per run of equal types, joined
    /// by `sep` (`, forall ` or `, fun `).
    fn binder_groups(&mut self, binders: &[(Name, Type)], keyword: &'static str, terminator: &str) {
        let mut i = 0;
        while i < binders.len() {
            if i > 0 {
                self.out.push_str(", ");
                self.push_word(keyword);
                self.out.push(' ');
            }
            let ty = &binders[i].1;
            let mut j = i;
            while j < binders.len() && &binders[j].1 == ty {
                if j > i {
                    self.out.push(' ');
                }
                self.out.push_str(binders[j].0.as_str());
                j += 1;
            }
            self.out.push_str(&format!(" : {ty}"));
            i = j;
        }
        self.out.push_str(terminator);
    }

    /// Prints `forall x y : T, body`, merging consecutive binders of the
    /// same quantifier and type.
    fn quantifier(&mut self, keyword: &'static str, const_name: &str, lam: &Term, prec: u8) {
        self.paren(prec > PREC_BINDER, |p| {
            p.push_word(keyword);
            p.out.push(' ');
            let (binders, body) = p.collect_binders(lam, |body| quantifier_body(body, const_name));
            p.binder_groups(&binders, keyword, ", ");
            p.term(&body, PREC_BINDER);
            for _ in &binders {
                p.bound.pop();
            }
        });
    }

    fn lambda(&mut self, t: &Term, prec: u8) {
        self.paren(prec > PREC_BINDER, |p| {
            p.out.push_str("fun ");
            let (binders, body) = p.collect_binders(t, |body| body.is_lam().then(|| body.clone()));
            p.binder_groups(&binders, "fun", " => ");
            p.term(&body, PREC_BINDER);
            for _ in &binders {
                p.bound.pop();
            }
        });
    }

    fn set_builder(&mut self, lam: &Term) {
        let TermView::Lam(name, ty, body) = lam.view() else {
            unreachable!();
        };
        let fresh = fresh_name(name, |candidate| self.taken(candidate));
        self.out.push_str(&format!("{{ {fresh} : {ty} | "));
        self.bound.push(fresh);
        let body = body.clone();
        self.term(&body, 0);
        self.bound.pop();
        self.out.push_str(" }");
    }
}

/// `fun x y => f x y` with `x`, `y` not free in `f` is shown as `f`.
fn eta_contract(t: &Term) -> Option<Term> {
    let (var, body) = t.open_fresh(&BTreeSet::new())?;
    let body = if body.is_lam() {
        eta_contract(&body)?
    } else {
        body
    };
    let (f, x) = body.as_app()?;
    if x == &var && !f.contains_var(&var) {
        Some(f.clone())
    } else {
        None
    }
}

fn quantifier_body(body: &Term, const_name: &str) -> Option<Term> {
    let (head, args) = body.strip_app();
    if args.len() == 1 && head.is_const_named(const_name) && args[0].is_lam() {
        Some(args[0].clone())
    } else {
        None
    }
}

fn is_binder_form(t: &Term) -> bool {
    t.dest_forall().is_some() || t.dest_exists().is_some() || t.is_lam()
}

/// A short description of a term's role for error messages.
pub fn describe_term(env: &Env, term: &Term) -> String {
    let text = print_term(env, term);
    if term.ty().is_prop() {
        format!("the proposition `{text}`")
    } else {
        format!("`{text}` of type `{}`", term.ty())
    }
}
