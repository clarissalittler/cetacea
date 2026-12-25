//! Counterexamples about sets, relations and families of sets.
//!
//! The statement is evaluated in worlds with one, two or three objects.
//! There a set of objects is a bit mask, a family of sets is a mask over
//! those masks, and a predicate is the set of things it holds for, so
//! every quantifier can be tried out in full. Anything the evaluator does
//! not interpret, and any search that grows past its limits, gives no
//! answer, which is not evidence that the statement is true.

use hol_elab::Env;
use hol_kernel::{Name, Term, TermView, Type};

const MAX_OBJECTS: u64 = 3;
/// The widest mask, and so the most elements a set can range over.
const MAX_MASK: u64 = 64;
/// The most values a variable can take.
const MAX_VALUES: u64 = 1 << 16;
const MAX_DEPTH: usize = 64;
const MAX_STEPS: u64 = 1_000_000;

/// Whether a type is built from objects alone: declared sorts and type
/// parameters, but no datatype such as `Nat`, which has more values than
/// any small world.
fn is_about_objects(env: &Env, ty: &Type) -> bool {
    match ty {
        _ if ty.is_prop() => true,
        Type::Var(_) => true,
        Type::Con(name, args) => {
            let known = matches!(name.as_str(), hol_kernel::SET | "Prod") || ty.as_fun().is_some();
            let sort = args.is_empty()
                && env.theory().signature().type_arity(name) == Some(0)
                && env.theory().datatype(name.as_str()).is_none();
            (known || sort) && args.iter().all(|arg| is_about_objects(env, arg))
        }
    }
}

/// How many values a type has when there are `objects` objects.
fn size(ty: &Type, objects: u64) -> Option<u64> {
    if ty.is_prop() {
        return Some(2);
    }
    if let Some((domain, result)) = ty.as_fun() {
        let _ = predicate_domain(domain, result, objects)?;
        let bits = mask_width(ty, objects)?;
        return 1u64.checked_shl(bits as u32).filter(|_| bits < 64);
    }
    match ty {
        Type::Con(name, args) => match (name.as_str(), args.as_slice()) {
            (hol_kernel::SET, [element]) => {
                let bits = size(element, objects)?;
                (bits < 64).then(|| 1 << bits)
            }
            ("Prod", [left, right]) => size(left, objects)?.checked_mul(size(right, objects)?),
            // `is_about_objects` has ruled out every other type.
            (_, []) => Some(objects),
            _ => None,
        },
        Type::Var(_) => Some(objects),
    }
}

fn predicate_domain(domain: &Type, result: &Type, objects: u64) -> Option<u64> {
    let width = size(domain, objects)?;
    if result.is_prop() {
        return Some(width);
    }
    let (next, last) = result.as_fun()?;
    width.checked_mul(predicate_domain(next, last, objects)?)
}

/// The number of elements a set type, or a predicate type, ranges over.
fn mask_width(ty: &Type, objects: u64) -> Option<u64> {
    let width = match ty.as_fun() {
        Some((domain, result)) => predicate_domain(domain, result, objects)?,
        None => match ty {
            Type::Con(name, args) if name.as_str() == hol_kernel::SET => size(&args[0], objects)?,
            _ => return None,
        },
    };
    (width <= MAX_MASK).then_some(width)
}

fn all(width: u64) -> u64 {
    if width == 64 {
        u64::MAX
    } else {
        (1 << width) - 1
    }
}

/// A term with the sizes it depends on worked out. Values are numbers:
/// 0 and 1 for propositions, an index for an object or a pair, a mask
/// for a set or a predicate.
enum Node {
    Value(u64),
    Variable(usize),
    Bound(usize),
    And(Box<Node>, Box<Node>),
    Or(Box<Node>, Box<Node>),
    Implies(Box<Node>, Box<Node>),
    Equal(Box<Node>, Box<Node>),
    /// Whether every (`true`) or some (`false`) value makes the body true.
    Quantifier(bool, u64, Box<Node>),
    /// The mask of the values that make the body true.
    Comprehension(u64, Box<Node>),
    /// Whether the mask holds the element.
    Contains(Box<Node>, Box<Node>),
    Subset(Box<Node>, Box<Node>),
    Union(Box<Node>, Box<Node>),
    Intersection(Box<Node>, Box<Node>),
    Difference(Box<Node>, Box<Node>),
    Singleton(Box<Node>),
    /// The masks over `0..width` that lie inside the given one.
    PowerSet(u64, Box<Node>),
    /// The union of the masks in a family.
    BigUnion(Box<Node>),
    /// Their intersection, starting from everything.
    BigIntersection(u64, Box<Node>),
    /// Two values as one, given how many the second can take.
    Pair(Box<Node>, u64, Box<Node>),
    First(u64, Box<Node>),
    Second(u64, Box<Node>),
    Product(Box<Node>, u64, Box<Node>),
}

struct Compiler<'a> {
    env: &'a Env,
    variables: &'a [(Name, Type)],
    objects: u64,
}

impl Compiler<'_> {
    fn compile(&self, t: &Term, depth: usize) -> Option<Node> {
        if depth > MAX_DEPTH || !is_about_objects(self.env, t.ty()) {
            return None;
        }
        let node = |t: &Term| self.compile(t, depth + 1).map(Box::new);
        let (head, args) = t.strip_app();
        match head.view() {
            TermView::Bound(index, _) => {
                self.apply(Node::Bound(index as usize), head, &args, depth)
            }
            TermView::Free(name, ty) => {
                let slot = self
                    .variables
                    .iter()
                    .position(|(n, t)| n == name && t == ty)?;
                self.apply(Node::Variable(slot), head, &args, depth)
            }
            TermView::Const(name, ty) => {
                let result = t.ty();
                Some(match (name.as_str(), args.as_slice()) {
                    (hol_kernel::TRUE, []) => Node::Value(1),
                    (hol_kernel::FALSE, []) => Node::Value(0),
                    ("and", [p, q]) => Node::And(node(p)?, node(q)?),
                    ("or", [p, q]) => Node::Or(node(p)?, node(q)?),
                    ("imp", [p, q]) => Node::Implies(node(p)?, node(q)?),
                    (hol_kernel::EQ, [a, b]) => {
                        size(a.ty(), self.objects)?;
                        Node::Equal(node(a)?, node(b)?)
                    }
                    (hol_kernel::MEM, [x, set]) => Node::Contains(node(set)?, node(x)?),
                    (hol_kernel::FORALL, [p]) => self.quantifier(true, p, depth)?,
                    (hol_kernel::EXISTS, [p]) => self.quantifier(false, p, depth)?,
                    (hol_kernel::SET_OF, [p]) => {
                        let TermView::Lam(_, _, body) = p.view() else {
                            return node(p).map(|p| *p);
                        };
                        Node::Comprehension(mask_width(result, self.objects)?, node(body)?)
                    }
                    ("subset", [a, b]) => Node::Subset(node(a)?, node(b)?),
                    ("empty", []) => Node::Value(0),
                    ("univ", []) => Node::Value(all(mask_width(result, self.objects)?)),
                    ("singleton", [a]) => {
                        mask_width(result, self.objects)?;
                        Node::Singleton(node(a)?)
                    }
                    ("union", [a, b]) => Node::Union(node(a)?, node(b)?),
                    ("inter", [a, b]) => Node::Intersection(node(a)?, node(b)?),
                    ("diff", [a, b]) => Node::Difference(node(a)?, node(b)?),
                    ("compl" | "complement", [a]) => Node::Difference(
                        Box::new(Node::Value(all(mask_width(result, self.objects)?))),
                        node(a)?,
                    ),
                    ("powerset", [a]) => {
                        mask_width(result, self.objects)?;
                        Node::PowerSet(mask_width(a.ty(), self.objects)?, node(a)?)
                    }
                    ("bigunion", [family]) => Node::BigUnion(node(family)?),
                    ("biginter", [family]) => {
                        Node::BigIntersection(all(mask_width(result, self.objects)?), node(family)?)
                    }
                    ("pair", [a, b]) => Node::Pair(node(a)?, size(b.ty(), self.objects)?, node(b)?),
                    ("fst" | "snd", [p]) => {
                        let second = match ty.as_fun()?.0 {
                            Type::Con(_, args) => size(args.get(1)?, self.objects)?,
                            Type::Var(_) => return None,
                        };
                        if name.as_str() == "fst" {
                            Node::First(second, node(p)?)
                        } else {
                            Node::Second(second, node(p)?)
                        }
                    }
                    ("prod", [a, b]) => {
                        mask_width(result, self.objects)?;
                        Node::Product(node(a)?, mask_width(b.ty(), self.objects)?, node(b)?)
                    }
                    _ => return None,
                })
            }
            _ => None,
        }
    }

    fn quantifier(&self, universal: bool, predicate: &Term, depth: usize) -> Option<Node> {
        let TermView::Lam(_, ty, body) = predicate.view() else {
            return None;
        };
        if !is_about_objects(self.env, ty) {
            return None;
        }
        let values = size(ty, self.objects).filter(|n| *n <= MAX_VALUES)?;
        let body = self.compile(body, depth + 1)?;
        Some(Node::Quantifier(universal, values, Box::new(body)))
    }

    /// `P(x, y)` for a variable `P`: whether its mask holds the pair.
    fn apply(&self, head: Node, symbol: &Term, args: &[&Term], depth: usize) -> Option<Node> {
        let Some((first, rest)) = args.split_first() else {
            return Some(head);
        };
        let (domains, result) = symbol.ty().strip_fun();
        if !result.is_prop() || domains.len() != args.len() {
            return None;
        }
        let mut index = self.compile(first, depth + 1)?;
        for arg in rest {
            let next = Box::new(self.compile(arg, depth + 1)?);
            index = Node::Pair(Box::new(index), size(arg.ty(), self.objects)?, next);
        }
        Some(Node::Contains(Box::new(head), Box::new(index)))
    }
}

struct Evaluator<'a> {
    values: &'a [u64],
    bound: Vec<u64>,
    steps: &'a mut u64,
}

impl Evaluator<'_> {
    /// `None` when the step limit is reached.
    fn value(&mut self, node: &Node) -> Option<u64> {
        *self.steps = self.steps.checked_sub(1)?;
        Some(match node {
            Node::Value(value) => *value,
            Node::Variable(slot) => self.values[*slot],
            Node::Bound(index) => *self.bound.get(self.bound.len().checked_sub(index + 1)?)?,
            Node::And(p, q) => (self.value(p)? == 1 && self.value(q)? == 1) as u64,
            Node::Or(p, q) => (self.value(p)? == 1 || self.value(q)? == 1) as u64,
            Node::Implies(p, q) => (self.value(p)? == 0 || self.value(q)? == 1) as u64,
            Node::Equal(a, b) => (self.value(a)? == self.value(b)?) as u64,
            Node::Quantifier(universal, values, body) => {
                for value in 0..*values {
                    if (self.under(value, body)? == 1) != *universal {
                        return Some(!*universal as u64);
                    }
                }
                *universal as u64
            }
            Node::Comprehension(width, body) => {
                let mut mask = 0;
                for value in 0..*width {
                    mask |= self.under(value, body)? << value;
                }
                mask
            }
            Node::Contains(set, element) => (self.value(set)? >> self.value(element)?) & 1,
            Node::Subset(a, b) => (self.value(a)? & !self.value(b)? == 0) as u64,
            Node::Union(a, b) => self.value(a)? | self.value(b)?,
            Node::Intersection(a, b) => self.value(a)? & self.value(b)?,
            Node::Difference(a, b) => self.value(a)? & !self.value(b)?,
            Node::Singleton(a) => 1 << self.value(a)?,
            Node::PowerSet(width, a) => {
                let set = self.value(a)?;
                (0..1u64 << width)
                    .filter(|part| part & !set == 0)
                    .fold(0, |mask, part| mask | 1 << part)
            }
            Node::BigUnion(family) => {
                let family = self.value(family)?;
                members(family).fold(0, |union, set| union | set)
            }
            Node::BigIntersection(everything, family) => {
                let family = self.value(family)?;
                members(family).fold(*everything, |common, set| common & set)
            }
            Node::Pair(a, width, b) => self.value(a)? * width + self.value(b)?,
            Node::First(width, p) => self.value(p)? / width,
            Node::Second(width, p) => self.value(p)? % width,
            Node::Product(a, width, b) => {
                let (a, b) = (self.value(a)?, self.value(b)?);
                members(a).fold(0, |mask, i| mask | b << (i * width))
            }
        })
    }

    fn under(&mut self, value: u64, body: &Node) -> Option<u64> {
        self.bound.push(value);
        let result = self.value(body);
        self.bound.pop();
        result
    }
}

/// The elements of a mask, in order.
fn members(mask: u64) -> impl Iterator<Item = u64> {
    (0..64).filter(move |bit| mask >> bit & 1 == 1)
}

/// `1` for an object, `{1, 2}` for a set, `(1, 2)` for a pair. Numbers,
/// because letters could be the names of variables.
fn show(ty: &Type, value: u64, objects: u64) -> String {
    let list = |element: &Type| {
        members(value)
            .map(|member| show(element, member, objects))
            .collect::<Vec<_>>()
            .join(", ")
    };
    match ty {
        _ if ty.is_prop() => if value == 1 { "true" } else { "false" }.to_string(),
        Type::Con(name, _) if name.as_str() == hol_kernel::SET && value == 0 => "∅".to_string(),
        Type::Con(name, args) if name.as_str() == hol_kernel::SET => {
            format!("{{{}}}", list(&args[0]))
        }
        Type::Con(name, args) if name.as_str() == "Prod" => {
            let second = size(&args[1], objects).unwrap_or(1);
            format!(
                "({}, {})",
                show(&args[0], value / second, objects),
                show(&args[1], value % second, objects)
            )
        }
        _ => (value + 1).to_string(),
    }
}

/// What a variable is in the world: `A = {1}`, or `P holds only for 1`.
fn describe(name: &Name, ty: &Type, value: u64, objects: u64) -> String {
    let (domains, _) = ty.strip_fun();
    if domains.is_empty() {
        return format!("{name} = {}", show(ty, value, objects));
    }
    let tuples: Vec<String> = members(value)
        .map(|index| {
            let mut rest = index;
            let mut tuple: Vec<String> = Vec::new();
            for domain in domains.iter().rev() {
                let width = size(domain, objects).unwrap_or(1);
                tuple.push(show(domain, rest % width, objects));
                rest /= width;
            }
            tuple.reverse();
            match tuple.as_slice() {
                [one] => one.clone(),
                _ => format!("({})", tuple.join(", ")),
            }
        })
        .collect();
    match tuples.len() as u64 {
        0 => format!("{name} holds for nothing"),
        n if Some(n) == mask_width(ty, objects) => format!("{name} holds for everything"),
        _ => format!("{name} holds only for {}", tuples.join(" and ")),
    }
}

/// A world with at most three objects in which the statement is false,
/// described in words that fit after "is false when".
pub fn finite_countermodel(env: &Env, statement: &Term) -> Option<String> {
    let assumes = |(_, thm): (&Name, &hol_kernel::Thm)| !thm.tags().axioms.is_empty();
    if env.theory().theorems().any(assumes) {
        return None;
    }
    let variables: Vec<(Name, Type)> = statement.free_vars().into_iter().collect();
    let mut steps = MAX_STEPS;
    for objects in 1..=MAX_OBJECTS {
        let compiler = Compiler {
            env,
            variables: &variables,
            objects,
        };
        let body = compiler.compile(statement, 0)?;
        let sizes = variables
            .iter()
            .map(|(_, ty)| size(ty, objects).filter(|n| *n <= MAX_VALUES))
            .collect::<Option<Vec<_>>>()?;
        let mut values = vec![0; variables.len()];
        loop {
            let mut evaluator = Evaluator {
                values: &values,
                bound: Vec::new(),
                steps: &mut steps,
            };
            if evaluator.value(&body)? == 0 {
                let things = match objects {
                    1 => "1 is the only object".to_string(),
                    2 => "the objects are 1 and 2".to_string(),
                    _ => "the objects are 1, 2 and 3".to_string(),
                };
                let facts = variables
                    .iter()
                    .zip(&values)
                    .map(|((name, ty), value)| describe(name, ty, *value, objects));
                let parts: Vec<String> = std::iter::once(things).chain(facts).collect();
                return Some(parts.join("; "));
            }
            // The next assignment, like an odometer.
            let Some(position) = (0..values.len()).find(|i| values[*i] + 1 < sizes[*i]) else {
                break;
            };
            values[..position].fill(0);
            values[position] += 1;
        }
    }
    None
}
