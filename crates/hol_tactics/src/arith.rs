//! `arith`: linear arithmetic, proved.
//!
//! The tactic closes goals that follow from the arithmetic in the
//! context by adding up equations and inequalities, after both sides of
//! each have been multiplied out and like terms collected. A product of
//! two unknowns counts as one more unknown.
//!
//! It works in two stages. *Normalizing* rewrites a number expression to
//! a sum `c1 * m1 + (c2 * m2 + (... + k))` with the products `m1 < m2 <
//! ...` in a fixed order and the coefficients positive numerals. A type
//! with subtraction has two such sums `P` and `Q` with `t + Q = P`.
//! *Refuting* takes a list of `L <= R` and looks for a combination that
//! says a number is less than itself: equations are used to eliminate
//! unknowns, then pairs of inequalities (Fourier and Motzkin's method).
//! For whole numbers, `2 * a <= 2 * b + 1` tightens to `a <= b` on the
//! way. The search runs on plain integers and only records which facts
//! to add up; the recorded combination is then replayed through the
//! kernel.
//!
//! The same code serves every number type. The lemmas for a type `T` are
//! the theorems named `T.arith_...`. A theorem `T.arith_fact_f` says
//! something true of every `f(x, y)`; it is added whenever `f` turns up
//! as an unknown, which is how `arith` knows about truncated subtraction.

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;

use hol_elab::num::numeral_value;
use hol_elab::Env;
use hol_kernel::{
    and_intro, and_left, and_right, assume, eq_mp, false_elim, iff_intro, imp_elim, imp_intro,
    or_elim, or_left, or_right, refl, sym, trans, true_intro, KernelError, Result, Term, Thm, Type,
};
use num_bigint::{BigInt, BigUint, Sign};

use crate::conv::{head_unfold, normalize, rhs, Rules};
use crate::eval::is_ground;
use crate::num::{both, under, Lemmas, Num};
use crate::unify::Subst;

/// The most rows the elimination may hold before it gives up.
const MAX_ROWS: usize = 1500;

/// The most case splits one goal may use.
const MAX_SPLITS: u32 = 200;

/// The most facts about subterms, such as `a - b`, that may be added.
const MAX_FACTS: usize = 120;

fn stuck(what: &str) -> KernelError {
    KernelError::new("arith", what.to_string())
}

/// A product of unknowns, sorted. Never empty.
type Mono = Vec<Term>;

/// Products are ordered by degree, then by their factors, so that
/// multiplying a sorted sum by a product leaves it sorted.
fn mono_key(m: &Mono) -> (usize, &Mono) {
    (m.len(), m)
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Poly {
    terms: Vec<(BigUint, Mono)>,
    k: BigUint,
}

impl Poly {
    fn constant(k: BigUint) -> Poly {
        Poly { terms: vec![], k }
    }

    fn is_zero(&self) -> bool {
        self.terms.is_empty() && is_zero(&self.k)
    }
}

fn is_zero(n: &BigUint) -> bool {
    n.bits() == 0
}

fn one() -> BigUint {
    BigUint::from(1u32)
}

/// An expression in normal form.
#[derive(Clone)]
enum Normal {
    /// `|- t = P`.
    Plain(Thm, Poly),
    /// `|- t + Q = P`.
    Difference { thm: Thm, q: Poly, p: Poly },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Rel {
    Eq,
    Le,
    Lt,
}

/// A proved relation between two sums with nothing in common.
#[derive(Clone)]
struct Fact {
    rel: Rel,
    l: Poly,
    r: Poly,
    thm: Thm,
}

/// One type of numbers and its lemmas.
struct Numbers {
    ty: Type,
    lemmas: Lemmas,
    add: Term,
    mul: Term,
    le: Term,
    lt: Option<Term>,
    neg: Option<Term>,
    sub: Option<Term>,
    /// The inclusion of `Nat`, for a type other than `Nat`.
    inject: Option<Term>,
    /// Whole numbers: `a < b` means `a + 1 <= b`.
    discrete: bool,
}

/// The names a number type's operations go by.
struct Names {
    ty: &'static str,
    add: &'static str,
    mul: &'static str,
    le: &'static str,
    lt: &'static str,
    neg: &'static str,
    sub: &'static str,
    inject: &'static str,
    discrete: bool,
}

const TYPES: [Names; 3] = [
    Names {
        ty: "Nat",
        add: "add",
        mul: "mul",
        le: "le",
        lt: "lt",
        neg: "",
        // Subtraction of natural numbers stops at zero, so it is an
        // unknown with a fact about it rather than an operation.
        sub: "",
        inject: "",
        discrete: true,
    },
    Names {
        ty: "Int",
        add: "Int.add",
        mul: "Int.mul",
        le: "Int.le",
        lt: "Int.lt",
        neg: "Int.neg",
        sub: "Int.sub",
        inject: "Int.of",
        discrete: true,
    },
    Names {
        ty: "Real",
        add: "Real.add",
        mul: "Real.mul",
        le: "Real.le",
        lt: "Real.lt",
        neg: "Real.neg",
        sub: "Real.sub",
        inject: "Real.of",
        discrete: false,
    },
];

impl Numbers {
    fn load(env: &Env, names: &Names) -> Option<Numbers> {
        let constant = |name: &str| {
            if name.is_empty() {
                return None;
            }
            env.theory().generic_constant(name).ok()
        };
        let lemmas = Lemmas::collect(env, &format!("{}.arith_", names.ty));
        if !lemmas.has("lt_iff_le") && !lemmas.has("lt_comb") {
            return None;
        }
        Some(Numbers {
            ty: Type::con(names.ty, vec![]),
            lemmas,
            add: constant(names.add)?,
            mul: constant(names.mul)?,
            le: constant(names.le)?,
            lt: constant(names.lt),
            neg: constant(names.neg),
            sub: constant(names.sub),
            inject: constant(names.inject),
            discrete: names.discrete,
        })
    }

    fn sum(&self, a: &Term, b: &Term) -> Result<Term> {
        Term::app(&Term::app(&self.add, a)?, b)
    }

    fn product(&self, a: &Term, b: &Term) -> Result<Term> {
        Term::app(&Term::app(&self.mul, a)?, b)
    }

    fn mono(&self, m: &[Term]) -> Result<Term> {
        let (last, init) = m.split_last().ok_or_else(|| stuck("empty product"))?;
        init.iter()
            .rev()
            .try_fold(last.clone(), |acc, x| self.product(x, &acc))
    }

    fn numeral(&self, num: &Num, n: &BigUint) -> Result<Term> {
        let n = num.lit(n)?;
        match &self.inject {
            Some(f) => Term::app(f, &n),
            None => Ok(n),
        }
    }

    fn poly(&self, num: &Num, p: &Poly) -> Result<Term> {
        p.terms
            .iter()
            .rev()
            .try_fold(self.numeral(num, &p.k)?, |acc, (c, m)| {
                let head = self.product(&self.numeral(num, c)?, &self.mono(m)?)?;
                self.sum(&head, &acc)
            })
    }

    /// `f a b`, for one of this type's constants.
    fn args<'t>(&self, op: Option<&Term>, t: &'t Term) -> Option<(&'t Term, &'t Term)> {
        let (f, b) = t.as_app()?;
        let (g, a) = f.as_app()?;
        (Some(g) == op).then_some((a, b))
    }
}

/// A row of the elimination: `sum of v + k >= 0`, or `> 0`.
#[derive(Clone)]
struct Row {
    v: BTreeMap<usize, BigInt>,
    k: BigInt,
    strict: bool,
    why: Rc<Why>,
}

/// `sum of v + k = 0`, with a reason for each direction.
#[derive(Clone)]
struct Equation {
    v: BTreeMap<usize, BigInt>,
    k: BigInt,
    /// Why the left side is at least zero, and why it is at most zero.
    least: Rc<Why>,
    most: Rc<Why>,
}

/// How a row follows from the facts.
enum Why {
    /// A fact read as `L <= R`, or for an equation as `R <= L`.
    Fact(usize, bool),
    Sum(Vec<(BigUint, Rc<Why>)>),
    /// Divide by the common factor of the coefficients and round.
    Tighten(Rc<Why>),
}

#[derive(Clone, Default)]
struct Facts {
    /// By number type.
    lines: Vec<Vec<Fact>>,
    splits: Vec<Thm>,
    /// A proof of `False`, if a fact was already absurd.
    absurd: Option<Thm>,
    /// The unknowns whose `T.arith_fact_f` has been added.
    explained: BTreeSet<Term>,
}

pub struct Arith<'a> {
    subst: &'a Subst,
    rules: &'a Rules,
    num: Rc<Num>,
    types: Vec<Numbers>,
    normals: RefCell<HashMap<Term, Normal>>,
    /// Unknowns met while normalizing, by number type.
    met: RefCell<Vec<(usize, Term)>>,
    splits: Cell<u32>,
}

fn weigh(p: &Poly, q: &Poly) -> (BTreeMap<Mono, BigInt>, BigInt) {
    let mut v: BTreeMap<Mono, BigInt> = BTreeMap::new();
    for (sign, side) in [(1, q), (-1, p)] {
        for (c, m) in &side.terms {
            *v.entry(m.clone()).or_default() += BigInt::from(c.clone()) * sign;
        }
    }
    (v, BigInt::from(q.k.clone()) - BigInt::from(p.k.clone()))
}

fn gcd(a: &BigUint, b: &BigUint) -> BigUint {
    let (mut a, mut b) = (a.clone(), b.clone());
    while !is_zero(&b) {
        (a, b) = (b.clone(), a % b);
    }
    a
}

fn content<'x>(coefficients: impl Iterator<Item = &'x BigInt>) -> BigUint {
    coefficients.fold(BigUint::default(), |g, c| gcd(&g, c.magnitude()))
}

fn floor_div(a: &BigInt, b: &BigInt) -> BigInt {
    let (q, r) = (a / b, a % b);
    if r.sign() != Sign::NoSign && (r.sign() == Sign::Minus) != (b.sign() == Sign::Minus) {
        q - 1
    } else {
        q
    }
}

fn combine(
    a: (&BTreeMap<usize, BigInt>, &BigInt, &BigUint),
    b: (&BTreeMap<usize, BigInt>, &BigInt, &BigInt),
) -> (BTreeMap<usize, BigInt>, BigInt) {
    let (va, ka, ca) = a;
    let (vb, kb, cb) = b;
    let ca = BigInt::from(ca.clone());
    let mut v: BTreeMap<usize, BigInt> = va.iter().map(|(x, c)| (*x, c * &ca)).collect();
    for (x, c) in vb {
        *v.entry(*x).or_default() += c * cb;
    }
    v.retain(|_, c| c.sign() != Sign::NoSign);
    (v, ka * &ca + kb * cb)
}

impl Row {
    /// Whether the row says something false, or nothing at all.
    fn verdict(&self) -> Option<bool> {
        if !self.v.is_empty() {
            return None;
        }
        Some(match self.k.sign() {
            Sign::Minus => false,
            Sign::NoSign => !self.strict,
            Sign::Plus => true,
        })
    }

    fn tighten(&mut self) {
        let g = content(self.v.values());
        if g <= one() {
            return;
        }
        let g = BigInt::from(g);
        for c in self.v.values_mut() {
            *c = &*c / &g;
        }
        self.k = floor_div(&self.k, &g);
        self.why = Rc::new(Why::Tighten(self.why.clone()));
    }
}

impl<'a> Arith<'a> {
    /// `None` while the prelude that defines arithmetic is being checked.
    pub fn new(env: &'a Env, subst: &'a Subst, rules: &'a Rules) -> Option<Arith<'a>> {
        Some(Arith {
            subst,
            rules,
            num: Num::shared(env)?,
            types: TYPES
                .iter()
                .filter_map(|names| Numbers::load(env, names))
                .collect(),
            normals: RefCell::default(),
            met: RefCell::default(),
            splits: Cell::new(0),
        })
    }

    fn numbers(&self, ty: &Type) -> Option<usize> {
        self.types.iter().position(|n| n.ty == *ty)
    }

    // ---- normalizing ----

    fn poly(&self, t: &Numbers, p: &Poly) -> Result<Term> {
        t.poly(&self.num, p)
    }

    /// `|- a + b = c` for numerals of the type.
    fn add_numerals(&self, t: &Numbers, a: &BigUint, b: &BigUint) -> Result<Thm> {
        let (a, b) = (self.num.lit(a)?, self.num.lit(b)?);
        let sum = self.num.add(&a, &b)?;
        match &t.inject {
            None => Ok(sum),
            Some(f) => trans(&t.lemmas.get("num_add", &[&a, &b])?, &under(f, &sum)?),
        }
    }

    fn mul_numerals(&self, t: &Numbers, a: &BigUint, b: &BigUint) -> Result<Thm> {
        let (a, b) = (self.num.lit(a)?, self.num.lit(b)?);
        let product = self.num.mul(&a, &b)?;
        match &t.inject {
            None => Ok(product),
            Some(f) => trans(&t.lemmas.get("num_mul", &[&a, &b])?, &under(f, &product)?),
        }
    }

    /// `|- P + Q = R`, all in normal form.
    fn add(&self, t: &Numbers, p: &Poly, q: &Poly) -> Result<(Thm, Poly)> {
        // Walk both sums once, remembering the steps, then assemble the
        // proof from the right.
        enum Step {
            Left,
            Right,
            Merge,
        }
        let (mut i, mut j) = (0, 0);
        let mut steps = Vec::new();
        loop {
            let step = match (p.terms.get(i), q.terms.get(j)) {
                (None, None) => break,
                (Some(_), None) => Step::Left,
                (None, Some(_)) => Step::Right,
                (Some((_, m)), Some((_, n))) => match mono_key(m).cmp(&mono_key(n)) {
                    std::cmp::Ordering::Less => Step::Left,
                    std::cmp::Ordering::Greater => Step::Right,
                    std::cmp::Ordering::Equal => Step::Merge,
                },
            };
            match step {
                Step::Left => i += 1,
                Step::Right => j += 1,
                Step::Merge => {
                    i += 1;
                    j += 1;
                }
            }
            steps.push(step);
        }
        let mut thm = self.add_numerals(t, &p.k, &q.k)?;
        let mut terms = Vec::new();
        let mut rest_p = t.numeral(&self.num, &p.k)?;
        let mut rest_q = t.numeral(&self.num, &q.k)?;
        for step in steps.iter().rev() {
            let monomial = |(c, m): &(BigUint, Mono)| -> Result<(Term, Term, Term)> {
                let (c, m) = (t.numeral(&self.num, c)?, t.mono(m)?);
                let whole = t.product(&c, &m)?;
                Ok((c, m, whole))
            };
            match step {
                Step::Left => {
                    i -= 1;
                    let (_, _, head) = monomial(&p.terms[i])?;
                    let shuffle = t.lemmas.get("add_assoc", &[&head, &rest_p, &rest_q])?;
                    thm = trans(&shuffle, &under(&Term::app(&t.add, &head)?, &thm)?)?;
                    rest_p = t.sum(&head, &rest_p)?;
                    terms.push(p.terms[i].clone());
                }
                Step::Right => {
                    j -= 1;
                    let (_, _, head) = monomial(&q.terms[j])?;
                    let shuffle = t.lemmas.get("add_left_comm", &[&rest_p, &head, &rest_q])?;
                    thm = trans(&shuffle, &under(&Term::app(&t.add, &head)?, &thm)?)?;
                    rest_q = t.sum(&head, &rest_q)?;
                    terms.push(q.terms[j].clone());
                }
                Step::Merge => {
                    i -= 1;
                    j -= 1;
                    let (a, m, head_p) = monomial(&p.terms[i])?;
                    let (b, _, head_q) = monomial(&q.terms[j])?;
                    let shuffle = t.lemmas.get("merge", &[&a, &b, &m, &rest_p, &rest_q])?;
                    let sum = self.add_numerals(t, &p.terms[i].0, &q.terms[j].0)?;
                    let head = both(&t.mul, &sum, &refl(&m)?)?;
                    thm = trans(&shuffle, &both(&t.add, &head, &thm)?)?;
                    rest_p = t.sum(&head_p, &rest_p)?;
                    rest_q = t.sum(&head_q, &rest_q)?;
                    terms.push((&p.terms[i].0 + &q.terms[j].0, p.terms[i].1.clone()));
                }
            }
        }
        terms.reverse();
        Ok((
            thm,
            Poly {
                terms,
                k: &p.k + &q.k,
            },
        ))
    }

    /// `|- M * N = MN` for products of unknowns.
    fn mul_monos(&self, t: &Numbers, m: &[Term], n: &[Term]) -> Result<(Thm, Mono)> {
        let whole_n = t.mono(n)?;
        let (x, rest) = m.split_first().ok_or_else(|| stuck("empty product"))?;
        if !rest.is_empty() {
            let whole = t.mono(rest)?;
            let assoc = t.lemmas.get("mul_assoc", &[x, &whole, &whole_n])?;
            let (inner, product) = self.mul_monos(t, rest, n)?;
            let step = trans(&assoc, &under(&Term::app(&t.mul, x)?, &inner)?)?;
            let (insert, product) = self.mul_monos(t, std::slice::from_ref(x), &product)?;
            return Ok((trans(&step, &insert)?, product));
        }
        let (y, tail) = n.split_first().ok_or_else(|| stuck("empty product"))?;
        if x <= y {
            let product: Mono = std::iter::once(x).chain(n).cloned().collect();
            return Ok((refl(&t.mono(&product)?)?, product));
        }
        if tail.is_empty() {
            return Ok((
                t.lemmas.get("mul_comm", &[x, y])?,
                vec![y.clone(), x.clone()],
            ));
        }
        let swap = t.lemmas.get("mul_left_comm", &[x, y, &t.mono(tail)?])?;
        let (inner, product) = self.mul_monos(t, m, tail)?;
        let thm = trans(&swap, &under(&Term::app(&t.mul, y)?, &inner)?)?;
        Ok((thm, std::iter::once(y.clone()).chain(product).collect()))
    }

    /// `|- c * P = R`.
    fn scale(&self, t: &Numbers, c: &BigUint, p: &Poly) -> Result<(Thm, Poly)> {
        if is_zero(c) {
            return Ok((
                t.lemmas.get("zero_mul", &[&self.poly(t, p)?])?,
                Poly::constant(BigUint::default()),
            ));
        }
        let factor = t.numeral(&self.num, c)?;
        let mut thm = self.mul_numerals(t, c, &p.k)?;
        let mut rest = t.numeral(&self.num, &p.k)?;
        for (d, m) in p.terms.iter().rev() {
            let (d_term, m_term) = (t.numeral(&self.num, d)?, t.mono(m)?);
            let step = t.lemmas.get("scale", &[&factor, &d_term, &m_term, &rest])?;
            let head = both(&t.mul, &self.mul_numerals(t, c, d)?, &refl(&m_term)?)?;
            thm = trans(&step, &both(&t.add, &head, &thm)?)?;
            rest = t.sum(&t.product(&d_term, &m_term)?, &rest)?;
        }
        Ok((
            thm,
            Poly {
                terms: p.terms.iter().map(|(d, m)| (c * d, m.clone())).collect(),
                k: c * &p.k,
            },
        ))
    }

    /// `|- (c * M) * P = R`.
    fn mul_by_mono(&self, t: &Numbers, c: &BigUint, m: &Mono, p: &Poly) -> Result<(Thm, Poly)> {
        let (c_term, m_term) = (t.numeral(&self.num, c)?, t.mono(m)?);
        let mut rest = t.numeral(&self.num, &p.k)?;
        let (mut thm, mut terms, k);
        if is_zero(&p.k) {
            // `(c * M) * 0 = 0`.
            let head = t.product(&c_term, &m_term)?;
            thm = trans(
                &t.lemmas.get("mul_comm", &[&head, &rest])?,
                &t.lemmas.get("zero_mul", &[&head])?,
            )?;
            terms = Vec::new();
            k = BigUint::default();
        } else {
            let step = t.lemmas.get("mono_const", &[&c_term, &m_term, &rest])?;
            let head = both(&t.mul, &self.mul_numerals(t, c, &p.k)?, &refl(&m_term)?)?;
            let zero = refl(&t.numeral(&self.num, &BigUint::default())?)?;
            thm = trans(&step, &both(&t.add, &head, &zero)?)?;
            terms = vec![(c * &p.k, m.clone())];
            k = BigUint::default();
        }
        for (d, n) in p.terms.iter().rev() {
            let (d_term, n_term) = (t.numeral(&self.num, d)?, t.mono(n)?);
            let step = t
                .lemmas
                .get("mono_scale", &[&c_term, &m_term, &d_term, &n_term, &rest])?;
            let (product_thm, product) = self.mul_monos(t, m, n)?;
            let head = both(&t.mul, &self.mul_numerals(t, c, d)?, &product_thm)?;
            thm = trans(&step, &both(&t.add, &head, &thm)?)?;
            terms.push((c * d, product));
            rest = t.sum(&t.product(&d_term, &n_term)?, &rest)?;
        }
        terms.reverse();
        let sorted = terms
            .windows(2)
            .all(|w| mono_key(&w[0].1) < mono_key(&w[1].1));
        if sorted {
            return Ok((thm, Poly { terms, k }));
        }
        // `M * P` where `M` itself outranks a product in `P` can leave the
        // linear term `c * k * M` first of its degree; add it separately.
        self.resort(t, thm, terms, k)
    }

    /// Sorts the sum on the right of `thm` by adding its terms one by one.
    fn resort(
        &self,
        t: &Numbers,
        thm: Thm,
        terms: Vec<(BigUint, Mono)>,
        k: BigUint,
    ) -> Result<(Thm, Poly)> {
        let mut sorted = Poly::constant(k);
        let mut proof = refl(&self.poly(t, &sorted)?)?;
        for (c, m) in terms.into_iter().rev() {
            let single = Poly {
                terms: vec![(c, m)],
                k: BigUint::default(),
            };
            let head = {
                let (c, m) = &single.terms[0];
                t.product(&t.numeral(&self.num, c)?, &t.mono(m)?)?
            };
            // `head + rest = head + sorted = (head + 0) + sorted`.
            let step = under(&Term::app(&t.add, &head)?, &proof)?;
            let widen = sym(&t.lemmas.get("add_zero", &[&head])?)?;
            let widened = both(&t.add, &widen, &refl(&self.poly(t, &sorted)?)?)?;
            let (sum, next) = self.add(t, &single, &sorted)?;
            proof = trans(&trans(&step, &widened)?, &sum)?;
            sorted = next;
        }
        Ok((trans(&thm, &proof)?, sorted))
    }

    /// `|- P * Q = R`.
    fn mul(&self, t: &Numbers, p: &Poly, q: &Poly) -> Result<(Thm, Poly)> {
        let q_term = self.poly(t, q)?;
        let (mut thm, mut total) = self.scale(t, &p.k, q)?;
        let mut rest = t.numeral(&self.num, &p.k)?;
        for (c, m) in p.terms.iter().rev() {
            let head = t.product(&t.numeral(&self.num, c)?, &t.mono(m)?)?;
            let step = t.lemmas.get("add_mul", &[&head, &rest, &q_term])?;
            let (part, product) = self.mul_by_mono(t, c, m, q)?;
            let (sum, next) = self.add(t, &product, &total)?;
            thm = trans(&trans(&step, &both(&t.add, &part, &thm)?)?, &sum)?;
            total = next;
            rest = t.sum(&head, &rest)?;
        }
        Ok((thm, total))
    }

    fn normal(&self, index: usize, e: &Term) -> Result<Normal> {
        if let Some(found) = self.normals.borrow().get(e) {
            return Ok(found.clone());
        }
        let result = self.normal_uncached(index, e)?;
        self.normals.borrow_mut().insert(e.clone(), result.clone());
        Ok(result)
    }

    fn normal_uncached(&self, index: usize, e: &Term) -> Result<Normal> {
        let t = &self.types[index];
        if let Some((thm, value)) = self.literal(t, e)? {
            return Ok(Normal::Plain(thm, Poly::constant(value)));
        }
        if let Some((a, b)) = t.args(Some(&t.add), e) {
            return self.binary(
                t,
                "add",
                (a, self.normal(index, a)?),
                (b, self.normal(index, b)?),
            );
        }
        if let Some((a, b)) = t.args(Some(&t.mul), e) {
            return self.binary(
                t,
                "mul",
                (a, self.normal(index, a)?),
                (b, self.normal(index, b)?),
            );
        }
        if let (Some(neg), Some((f, a))) = (&t.neg, e.as_app()) {
            if f == neg {
                let (thm, q, p) = self.difference(t, a, self.normal(index, a)?)?;
                let args = [a, &self.poly(t, &q)?, &self.poly(t, &p)?];
                let thm = t.lemmas.apply("diff_neg", &args, &[&thm])?;
                return Ok(Normal::Difference { thm, q: p, p: q });
            }
        }
        if let Some((a, b)) = t.sub.as_ref().and_then(|sub| t.args(Some(sub), e)) {
            let (ta, qa, pa) = self.difference(t, a, self.normal(index, a)?)?;
            let (tb, qb, pb) = self.difference(t, b, self.normal(index, b)?)?;
            let thm = t.lemmas.apply(
                "diff_sub",
                &[
                    a,
                    &self.poly(t, &qa)?,
                    &self.poly(t, &pa)?,
                    b,
                    &self.poly(t, &qb)?,
                    &self.poly(t, &pb)?,
                ],
                &[&ta, &tb],
            )?;
            return self.settle(t, e, thm, self.add(t, &qa, &pb)?, self.add(t, &pa, &qb)?);
        }
        if let Some((f, a)) = e.as_app() {
            // `succ(a)` is `a + 1`.
            if t.inject.is_none() && f.is_const_named("succ") {
                if let Normal::Plain(inner, p) = self.normal(index, a)? {
                    let step = under(f, &inner)?;
                    let p_term = self.poly(t, &p)?;
                    let as_sum = t.lemmas.get("succ_add", &[&p_term])?;
                    let (sum, p) = self.add(t, &p, &Poly::constant(one()))?;
                    return Ok(Normal::Plain(trans(&trans(&step, &as_sum)?, &sum)?, p));
                }
            }
            // `-(n + 1)`, the way a negative number is stored.
            if f.is_const_named("Int.negSucc") {
                let step = t.lemmas.get("neg_succ", &[a])?;
                return self.after(index, step);
            }
            // Another inclusion, such as of the integers in the reals.
            let (inner, parts) = a.strip_app();
            if let Some((name, _)) = inner.as_const() {
                let lemma = format!("push_{name}");
                if t.lemmas.has(&lemma) {
                    let step = t.lemmas.get(&lemma, &parts)?;
                    if step.concl().dest_eq().is_some_and(|(l, _)| l == e) {
                        return self.after(index, step);
                    }
                }
            }
            // The inclusion of a sum is the sum of the inclusions.
            if t.inject.as_ref() == Some(f) {
                for (op, name) in [(&self.num.add, "num_add"), (&self.num.mul, "num_mul")] {
                    if let Some((x, y)) = t.args(Some(op), a) {
                        let step = sym(&t.lemmas.get(name, &[x, y])?)?;
                        return self.after(index, step);
                    }
                }
                if let Some((s, x)) = a.as_app() {
                    if s.is_const_named("succ") {
                        let sum = self.types[0].lemmas.get("succ_add", &[x])?;
                        return self.after(index, under(f, &sum)?);
                    }
                }
            }
        }
        // An unknown. If computing changes it, look at the result.
        if !self.has_fact(index, e) {
            if let Ok((conv, true)) = normalize(self.subst, self.rules, e) {
                if rhs(&conv) != *e {
                    return self.after(index, conv);
                }
            }
        }
        self.met.borrow_mut().push((index, e.clone()));
        Ok(Normal::Plain(
            t.lemmas.get("atom", &[e])?,
            Poly {
                terms: vec![(one(), vec![e.clone()])],
                k: BigUint::default(),
            },
        ))
    }

    /// Whether `e` is `f(...)` for a defined `f` that has its own
    /// `T.arith_fact_f`. Opening the definition would hide it.
    fn has_fact(&self, index: usize, e: &Term) -> bool {
        e.strip_app().0.as_const().is_some_and(|(name, _)| {
            self.rules.is_def_constant(name)
                && self.types[index].lemmas.has(&format!("fact_{name}"))
        })
    }

    /// Continues from `|- e = next` with the normal form of `next`.
    fn after(&self, index: usize, step: Thm) -> Result<Normal> {
        let t = &self.types[index];
        Ok(match self.normal(index, &rhs(&step))? {
            Normal::Plain(thm, p) => Normal::Plain(trans(&step, &thm)?, p),
            Normal::Difference { thm, q, p } => {
                let shift = both(&t.add, &step, &refl(&self.poly(t, &q)?)?)?;
                Normal::Difference {
                    thm: trans(&shift, &thm)?,
                    q,
                    p,
                }
            }
        })
    }

    /// `|- e = n` when `e` is a number, or a calculation on numbers.
    fn literal(&self, t: &Numbers, e: &Term) -> Result<Option<(Thm, BigUint)>> {
        let inner = match (&t.inject, e.as_app()) {
            (None, _) => e,
            (Some(f), Some((g, x))) if f == g => x,
            _ => return Ok(None),
        };
        let thm = if numeral_value(inner).is_some() {
            self.num.to_binary(inner)?
        } else if is_ground(inner) {
            let Some(thm) = self
                .rules
                .evaluator
                .as_ref()
                .and_then(|ev| ev.evaluate(inner))
            else {
                return Ok(None);
            };
            thm
        } else {
            return Ok(None);
        };
        let Some(value) = numeral_value(&rhs(&thm)) else {
            return Ok(None);
        };
        Ok(Some((
            match &t.inject {
                None => thm,
                Some(f) => under(f, &thm)?,
            },
            value,
        )))
    }

    /// Any normal form as `|- e + Q = P`.
    fn difference(&self, t: &Numbers, e: &Term, n: Normal) -> Result<(Thm, Poly, Poly)> {
        match n {
            Normal::Plain(thm, p) => {
                let zero = t.lemmas.get("add_zero", &[e])?;
                Ok((trans(&zero, &thm)?, Poly::constant(BigUint::default()), p))
            }
            Normal::Difference { thm, q, p } => Ok((thm, q, p)),
        }
    }

    fn binary(
        &self,
        t: &Numbers,
        op: &str,
        (a, na): (&Term, Normal),
        (b, nb): (&Term, Normal),
    ) -> Result<Normal> {
        let head = if op == "add" { &t.add } else { &t.mul };
        if let (Normal::Plain(ta, pa), Normal::Plain(tb, pb)) = (&na, &nb) {
            let step = both(head, ta, tb)?;
            let (thm, p) = if op == "add" {
                self.add(t, pa, pb)?
            } else {
                self.mul(t, pa, pb)?
            };
            return Ok(Normal::Plain(trans(&step, &thm)?, p));
        }
        let (ta, qa, pa) = self.difference(t, a, na)?;
        let (tb, qb, pb) = self.difference(t, b, nb)?;
        let args = [
            a,
            &self.poly(t, &qa)?,
            &self.poly(t, &pa)?,
            b,
            &self.poly(t, &qb)?,
            &self.poly(t, &pb)?,
        ];
        let whole = Term::app(&Term::app(head, a)?, b)?;
        if op == "add" {
            let thm = t.lemmas.apply("diff_add", &args, &[&ta, &tb])?;
            return self.settle(
                t,
                &whole,
                thm,
                self.add(t, &qa, &qb)?,
                self.add(t, &pa, &pb)?,
            );
        }
        let thm = t.lemmas.apply("diff_mul", &args, &[&ta, &tb])?;
        let sum = |x: (Thm, Poly), y: (Thm, Poly)| -> Result<(Thm, Poly)> {
            let (total, p) = self.add(t, &x.1, &y.1)?;
            Ok((trans(&both(&t.add, &x.0, &y.0)?, &total)?, p))
        };
        self.settle(
            t,
            &whole,
            thm,
            sum(self.mul(t, &pa, &qb)?, self.mul(t, &qa, &pb)?)?,
            sum(self.mul(t, &pa, &pb)?, self.mul(t, &qa, &qb)?)?,
        )
    }

    /// From `|- e + q = p` with `|- q = Q` and `|- p = P`, the normal form
    /// of `e` with everything `P` and `Q` share taken out.
    fn settle(
        &self,
        t: &Numbers,
        e: &Term,
        thm: Thm,
        (tq, q): (Thm, Poly),
        (tp, p): (Thm, Poly),
    ) -> Result<Normal> {
        let left = both(&t.add, &refl(e)?, &sym(&tq)?)?;
        let mut thm = trans(&trans(&left, &thm)?, &tp)?;
        let (small_q, small_p, common) = split_common(&q, &p);
        if !common.is_zero() {
            let (join_q, _) = self.add(t, &small_q, &common)?;
            let (join_p, _) = self.add(t, &small_p, &common)?;
            let spread = both(&t.add, &refl(e)?, &join_q)?;
            thm = trans(&trans(&spread, &thm)?, &sym(&join_p)?)?;
            thm = t.lemmas.apply(
                "diff_cancel",
                &[
                    e,
                    &self.poly(t, &small_q)?,
                    &self.poly(t, &small_p)?,
                    &self.poly(t, &common)?,
                ],
                &[&thm],
            )?;
        }
        if small_q.is_zero() {
            let zero = sym(&t.lemmas.get("add_zero", &[e])?)?;
            return Ok(Normal::Plain(trans(&zero, &thm)?, small_p));
        }
        Ok(Normal::Difference {
            thm,
            q: small_q,
            p: small_p,
        })
    }

    // ---- relations ----

    fn rel_term(&self, t: &Numbers, rel: Rel, a: &Term, b: &Term) -> Result<Term> {
        match rel {
            Rel::Eq => Term::eq(a, b),
            Rel::Le => Term::app(&Term::app(&t.le, a)?, b),
            Rel::Lt => {
                let lt = t.lt.as_ref().ok_or_else(|| stuck("no strict order"))?;
                Term::app(&Term::app(lt, a)?, b)
            }
        }
    }

    fn rel_head(&self, whole: &Term) -> Result<Term> {
        let (f, _) = whole.as_app().ok_or_else(|| stuck("not a relation"))?;
        Ok(f.as_app().ok_or_else(|| stuck("not a relation"))?.0.clone())
    }

    /// `|- (a rel b) <-> (L rel R)`, with `L` and `R` in normal form and
    /// nothing in common.
    fn relation(&self, index: usize, rel: Rel, a: &Term, b: &Term) -> Result<(Thm, Poly, Poly)> {
        let t = &self.types[index];
        let whole = self.rel_term(t, rel, a, b)?;
        let head = self.rel_head(&whole)?;
        let (thm, l, r) = match (self.normal(index, a)?, self.normal(index, b)?) {
            (Normal::Plain(ta, pa), Normal::Plain(tb, pb)) => (both(&head, &ta, &tb)?, pa, pb),
            (na, nb) => {
                let (ta, qa, pa) = self.difference(t, a, na)?;
                let (tb, qb, pb) = self.difference(t, b, nb)?;
                let name = match rel {
                    Rel::Eq => "diff_eq",
                    Rel::Le => "diff_le",
                    Rel::Lt => "diff_lt",
                };
                let step = t.lemmas.apply(
                    name,
                    &[
                        a,
                        &self.poly(t, &qa)?,
                        &self.poly(t, &pa)?,
                        b,
                        &self.poly(t, &qb)?,
                        &self.poly(t, &pb)?,
                    ],
                    &[&ta, &tb],
                )?;
                let (tl, l) = self.add(t, &pa, &qb)?;
                let (tr, r) = self.add(t, &pb, &qa)?;
                (trans(&step, &both(&head, &tl, &tr)?)?, l, r)
            }
        };
        let (small_l, small_r, common) = split_common(&l, &r);
        if common.is_zero() {
            return Ok((thm, l, r));
        }
        let (join_l, _) = self.add(t, &small_l, &common)?;
        let (join_r, _) = self.add(t, &small_r, &common)?;
        let spread = both(&head, &sym(&join_l)?, &sym(&join_r)?)?;
        let name = match rel {
            Rel::Eq => "eq_cancel",
            Rel::Le => "le_cancel",
            Rel::Lt => "lt_cancel",
        };
        let cancel = t.lemmas.get(
            name,
            &[
                &self.poly(t, &small_l)?,
                &self.poly(t, &small_r)?,
                &self.poly(t, &common)?,
            ],
        )?;
        Ok((trans(&trans(&thm, &spread)?, &cancel)?, small_l, small_r))
    }

    /// A statement as a relation between numbers.
    fn read<'t>(&self, p: &'t Term) -> Option<(usize, Rel, &'t Term, &'t Term)> {
        let (f, b) = p.as_app()?;
        let (g, a) = f.as_app()?;
        let index = self.numbers(a.ty())?;
        let t = &self.types[index];
        let rel = if p.dest_eq().is_some() {
            Rel::Eq
        } else if *g == t.le {
            Rel::Le
        } else if Some(g) == t.lt.as_ref() {
            Rel::Lt
        } else {
            return None;
        };
        Some((index, rel, a, b))
    }

    /// For whole numbers, `|- (a < b) <-> (a + 1 <= b)`.
    fn without_lt(&self, index: usize, a: &Term, b: &Term) -> Result<Thm> {
        self.types[index].lemmas.get("lt_iff_le", &[a, b])
    }

    // ---- collecting facts ----

    fn line(&self, facts: &mut Facts, index: usize, fact: Fact) -> Result<()> {
        if facts.lines.len() < self.types.len() {
            facts.lines.resize_with(self.types.len(), Vec::new);
        }
        if fact.l.terms.is_empty() && fact.r.terms.is_empty() {
            if let Some(absurd) = self.absurd(index, &fact)? {
                facts.absurd = Some(absurd);
            }
            return Ok(());
        }
        let same = |f: &Fact| f.rel == fact.rel && f.l == fact.l && f.r == fact.r;
        if !facts.lines[index].iter().any(same) {
            facts.lines[index].push(fact);
        }
        Ok(())
    }

    /// `False`, from a relation between two numerals that does not hold.
    fn absurd(&self, index: usize, fact: &Fact) -> Result<Option<Thm>> {
        let t = &self.types[index];
        let holds = match fact.rel {
            Rel::Eq => fact.l.k == fact.r.k,
            Rel::Le => fact.l.k <= fact.r.k,
            Rel::Lt => fact.l.k < fact.r.k,
        };
        if holds {
            return Ok(None);
        }
        let (a, b) = (self.num.lit(&fact.l.k)?, self.num.lit(&fact.r.k)?);
        let mut thm = fact.thm.clone();
        if t.inject.is_some() {
            let name = match fact.rel {
                Rel::Eq => "num_eq",
                Rel::Le => "num_le",
                Rel::Lt => "num_lt",
            };
            thm = eq_mp(&t.lemmas.get(name, &[&a, &b])?, &thm)?;
        }
        let verdict = match fact.rel {
            Rel::Eq => self.num.ne(&a, &b)?,
            Rel::Le => self.num.le(&a, &b)?,
            Rel::Lt => self.num.lt(&a, &b)?,
        };
        Ok(Some(Num::refute(&verdict, &thm)?))
    }

    /// Adds what a proved statement says about numbers. A statement about
    /// something else is passed over.
    fn learn(&self, facts: &mut Facts, thm: &Thm) -> Result<()> {
        self.learn_at(facts, thm, 0)?;
        self.explain(facts)
    }

    fn learn_at(&self, facts: &mut Facts, thm: &Thm, unfolded: u32) -> Result<()> {
        let p = thm.concl();
        if facts.absurd.is_some() || p.is_true() {
            return Ok(());
        }
        if p.is_false() {
            facts.absurd = Some(thm.clone());
            return Ok(());
        }
        if p.dest_and().is_some() {
            self.learn_at(facts, &and_left(thm)?, unfolded)?;
            return self.learn_at(facts, &and_right(thm)?, unfolded);
        }
        if p.dest_or().is_some() {
            facts.splits.push(thm.clone());
            return Ok(());
        }
        if let Some((index, rel, a, b)) = self.read(p) {
            if rel == Rel::Lt && self.types[index].discrete {
                let thm = eq_mp(&self.without_lt(index, a, b)?, thm)?;
                return self.learn_at(facts, &thm, unfolded);
            }
            let (conv, l, r) = self.relation(index, rel, a, b)?;
            let thm = eq_mp(&conv, thm)?;
            return self.line(facts, index, Fact { rel, l, r, thm });
        }
        if let Some(q) = p.dest_not() {
            if let Some((a, b)) = q.dest_or() {
                for (x, thm_or) in [
                    (a, or_left(&assume(a)?, b)?),
                    (b, or_right(a, &assume(b)?)?),
                ] {
                    let negated = imp_intro(x, &imp_elim(thm, &thm_or)?)?;
                    self.learn_at(facts, &negated, unfolded)?;
                }
                return Ok(());
            }
            if let Some((index, rel, a, b)) = self.read(q) {
                let t = &self.types[index];
                if rel == Rel::Eq {
                    let cases = t.lemmas.apply("ne_cases", &[a, b], &[thm])?;
                    facts.splits.push(cases);
                    return Ok(());
                }
                let opposite = self.opposite(index, rel, a, b, thm)?;
                return self.learn_at(facts, &opposite, unfolded);
            }
        }
        if unfolded < 4 && p.dest_imp().is_none() && p.dest_forall().is_none() {
            let conv = head_unfold(self.subst, self.rules, p)?;
            if rhs(&conv) != *p {
                return self.learn_at(facts, &eq_mp(&conv, thm)?, unfolded + 1);
            }
        }
        Ok(())
    }

    /// `|- (a rel b) \/ opposite`.
    fn dichotomy(&self, index: usize, rel: Rel, a: &Term, b: &Term) -> Result<Thm> {
        let t = &self.types[index];
        match rel {
            Rel::Eq => Err(stuck("an equation has no single opposite")),
            Rel::Le => t.lemmas.get("total", &[a, b]),
            Rel::Lt => t.lemmas.get("total_lt", &[a, b]),
        }
    }

    /// From `|- not (a rel b)`, the opposite inequality.
    fn opposite(&self, index: usize, rel: Rel, a: &Term, b: &Term, not: &Thm) -> Result<Thm> {
        let either = self.dichotomy(index, rel, a, b)?;
        let (yes, no) = either
            .concl()
            .dest_or()
            .map(|(p, q)| (p.clone(), q.clone()))
            .ok_or_else(|| stuck("not a disjunction"))?;
        let clash = false_elim(&imp_elim(not, &assume(&yes)?)?, &no)?;
        or_elim(&either, &clash, &assume(&no)?)
    }

    /// Adds `T.arith_fact_f` for every unknown `f(...)` met so far.
    fn explain(&self, facts: &mut Facts) -> Result<()> {
        loop {
            // The unknowns of the facts themselves: normal forms are
            // shared between branches, so `met` alone may miss some.
            let mut next: Vec<(usize, Term)> = std::mem::take(&mut *self.met.borrow_mut());
            for (index, lines) in facts.lines.iter().enumerate() {
                for fact in lines {
                    for (_, m) in fact.l.terms.iter().chain(&fact.r.terms) {
                        next.extend(m.iter().map(|x| (index, x.clone())));
                    }
                }
            }
            next.retain(|(_, x)| !facts.explained.contains(x));
            if next.is_empty() || facts.explained.len() > MAX_FACTS {
                return Ok(());
            }
            for (index, x) in next {
                if !facts.explained.insert(x.clone()) {
                    continue;
                }
                let (head, args) = x.strip_app();
                let Some((name, _)) = head.as_const() else {
                    continue;
                };
                let lemma = format!("fact_{name}");
                if self.types[index].lemmas.has(&lemma) {
                    let thm = self.types[index].lemmas.get(&lemma, &args)?;
                    self.learn_at(facts, &thm, 0)?;
                }
            }
        }
    }

    // ---- refuting ----

    /// `|- False` from the facts alone, splitting cases where needed.
    fn refute(&self, facts: &Facts) -> Result<Option<Thm>> {
        if let Some(thm) = &facts.absurd {
            return Ok(Some(thm.clone()));
        }
        for (index, lines) in facts.lines.iter().enumerate() {
            if let Some(thm) = self.eliminate(index, lines)? {
                return Ok(Some(thm));
            }
        }
        let Some((split, rest)) = facts.splits.split_first() else {
            return Ok(None);
        };
        if self.splits.get() >= MAX_SPLITS {
            return Ok(None);
        }
        self.splits.set(self.splits.get() + 1);
        let (p, q) = split
            .concl()
            .dest_or()
            .ok_or_else(|| stuck("not a disjunction"))?;
        let mut branches = Vec::new();
        for side in [p, q] {
            let mut inner = Facts {
                splits: rest.to_vec(),
                ..facts.clone()
            };
            self.learn(&mut inner, &assume(side)?)?;
            let Some(thm) = self.refute(&inner)? else {
                return Ok(None);
            };
            if !thm.hyps().contains(side) {
                return Ok(Some(thm));
            }
            branches.push(thm);
        }
        or_elim(split, &branches[0], &branches[1]).map(Some)
    }

    /// Looks for a combination of the lines that is absurd.
    fn eliminate(&self, index: usize, lines: &[Fact]) -> Result<Option<Thm>> {
        let t = &self.types[index];
        let mut lines = lines.to_vec();
        let mut unknowns: BTreeSet<Mono> = BTreeSet::new();
        for fact in &lines {
            unknowns.extend(
                fact.l
                    .terms
                    .iter()
                    .chain(&fact.r.terms)
                    .map(|x| x.1.clone()),
            );
        }
        for m in &unknowns {
            let whole = t.mono(m)?;
            let thm = match (&t.inject, m.as_slice()) {
                (None, _) => t.lemmas.get("nonneg", &[&whole])?,
                (Some(f), [x]) => match x.as_app() {
                    Some((g, n)) if g == f => t.lemmas.get("num_nonneg", &[n])?,
                    _ => continue,
                },
                _ => continue,
            };
            lines.push(Fact {
                rel: Rel::Le,
                l: Poly::constant(BigUint::default()),
                r: Poly {
                    terms: vec![(one(), m.clone())],
                    k: BigUint::default(),
                },
                thm: {
                    let zero = t.numeral(&self.num, &BigUint::default())?;
                    eq_mp(&self.relation(index, Rel::Le, &zero, &whole)?.0, &thm)?
                },
            });
        }
        let number: BTreeMap<&Mono, usize> =
            unknowns.iter().enumerate().map(|(i, m)| (m, i)).collect();
        let mut rows = Vec::new();
        let mut equations = Vec::new();
        for (i, fact) in lines.iter().enumerate() {
            let (v, k) = weigh(&fact.l, &fact.r);
            let v: BTreeMap<usize, BigInt> = v.into_iter().map(|(m, c)| (number[&m], c)).collect();
            if fact.rel == Rel::Eq {
                equations.push(Equation {
                    v,
                    k,
                    least: Rc::new(Why::Fact(i, false)),
                    most: Rc::new(Why::Fact(i, true)),
                });
            } else {
                rows.push(Row {
                    v,
                    k,
                    strict: fact.rel == Rel::Lt,
                    why: Rc::new(Why::Fact(i, false)),
                });
            }
        }
        let Some(why) = search(equations, rows, t.discrete) else {
            return Ok(None);
        };
        let mut done = HashMap::new();
        let last = self.replay(index, &lines, &why, &mut done)?;
        self.absurd(index, &last)
    }

    /// Carries out a recorded combination.
    fn replay(
        &self,
        index: usize,
        lines: &[Fact],
        why: &Rc<Why>,
        done: &mut HashMap<*const Why, Fact>,
    ) -> Result<Fact> {
        if let Some(fact) = done.get(&Rc::as_ptr(why)) {
            return Ok(fact.clone());
        }
        let t = &self.types[index];
        let fact = match &**why {
            Why::Fact(i, flipped) => {
                let fact = &lines[*i];
                if fact.rel != Rel::Eq {
                    fact.clone()
                } else {
                    let (l, r) = (self.poly(t, &fact.l)?, self.poly(t, &fact.r)?);
                    let name = if *flipped { "ge_of_eq" } else { "le_of_eq" };
                    let thm = t.lemmas.apply(name, &[&l, &r], &[&fact.thm])?;
                    let (l, r) = if *flipped {
                        (fact.r.clone(), fact.l.clone())
                    } else {
                        (fact.l.clone(), fact.r.clone())
                    };
                    Fact {
                        rel: Rel::Le,
                        l,
                        r,
                        thm,
                    }
                }
            }
            Why::Sum(parts) => {
                let mut total: Option<(Rel, Term, Term, Thm)> = None;
                for (c, part) in parts {
                    let fact = self.replay(index, lines, part, done)?;
                    let (mut l, mut r) = (self.poly(t, &fact.l)?, self.poly(t, &fact.r)?);
                    let mut thm = fact.thm;
                    if *c != one() {
                        let k = self.num.lit(c)?;
                        thm = if fact.rel == Rel::Lt {
                            let positive = Num::is_true(&self.num.lt(&self.num.small(0)?, &k)?)?;
                            t.lemmas
                                .apply("lt_scale", &[&k, &l, &r], &[&positive, &thm])?
                        } else {
                            t.lemmas.apply("le_scale", &[&k, &l, &r], &[&thm])?
                        };
                        let k = t.numeral(&self.num, c)?;
                        l = t.product(&k, &l)?;
                        r = t.product(&k, &r)?;
                    }
                    total = Some(match total {
                        None => (fact.rel, l, r, thm),
                        Some((rel, a, b, sum)) => {
                            let (name, rel) = match (rel, fact.rel) {
                                (Rel::Lt, Rel::Lt) => ("lt_comb", Rel::Lt),
                                (Rel::Lt, _) => ("lt_le_comb", Rel::Lt),
                                (_, Rel::Lt) => ("le_lt_comb", Rel::Lt),
                                _ => ("le_comb", Rel::Le),
                            };
                            let thm = t.lemmas.apply(name, &[&a, &b, &l, &r], &[&sum, &thm])?;
                            (rel, t.sum(&a, &l)?, t.sum(&b, &r)?, thm)
                        }
                    });
                }
                let (rel, a, b, thm) = total.ok_or_else(|| stuck("an empty combination"))?;
                let (conv, l, r) = self.relation(index, rel, &a, &b)?;
                Fact {
                    rel,
                    l,
                    r,
                    thm: eq_mp(&conv, &thm)?,
                }
            }
            Why::Tighten(inner) => {
                let fact = self.replay(index, lines, inner, done)?;
                self.tighten(index, fact)?
            }
        };
        done.insert(Rc::as_ptr(why), fact.clone());
        Ok(fact)
    }

    fn tighten(&self, index: usize, fact: Fact) -> Result<Fact> {
        let t = &self.types[index];
        let g = fact
            .l
            .terms
            .iter()
            .chain(&fact.r.terms)
            .fold(BigUint::default(), |g, (c, _)| gcd(&g, c));
        if g <= one() {
            return Ok(fact);
        }
        // One of the constants is zero. Write `L <= R` as
        // `g * a <= g * b + r` with `r < g`.
        let divided = |p: &Poly, k: BigUint| Poly {
            terms: p.terms.iter().map(|(c, m)| (c / &g, m.clone())).collect(),
            k,
        };
        let mut thm = fact.thm.clone();
        let (a, b, r, right);
        if is_zero(&fact.l.k) {
            r = &fact.r.k % &g;
            a = divided(&fact.l, BigUint::default());
            b = divided(&fact.r, &fact.r.k / &g);
            right = fact.r.clone();
        } else {
            let up = (&fact.l.k + &g - 1u32) / &g;
            r = &up * &g - &fact.l.k;
            a = divided(&fact.l, up);
            b = divided(&fact.r, BigUint::default());
            // Add `r` to both sides.
            let shift = Poly::constant(r.clone());
            let args = [
                &self.poly(t, &fact.l)?,
                &self.poly(t, &fact.r)?,
                &self.poly(t, &shift)?,
            ];
            thm = eq_mp(&sym(&t.lemmas.get("le_cancel", &args)?)?, &thm)?;
            let (tl, _) = self.add(t, &fact.l, &shift)?;
            let (tr, sum) = self.add(t, &fact.r, &shift)?;
            thm = eq_mp(&both(&t.le, &tl, &tr)?, &thm)?;
            right = sum;
        }
        let (ga, _) = self.scale(t, &g, &a)?;
        let (gb, whole) = self.scale(t, &g, &b)?;
        let (plus, total) = self.add(t, &whole, &Poly::constant(r.clone()))?;
        if total != right {
            return Err(stuck("rounding went wrong"));
        }
        let r_term = t.numeral(&self.num, &r)?;
        let split = trans(&both(&t.add, &gb, &refl(&r_term)?)?, &plus)?;
        thm = eq_mp(&sym(&both(&t.le, &ga, &split)?)?, &thm)?;
        let (g_lit, r_lit) = (self.num.lit(&g)?, self.num.lit(&r)?);
        let next = self.num.add(&r_lit, &self.num.small(1)?)?;
        let below = trans(
            &both(&self.num.le, &next, &refl(&g_lit)?)?,
            &self.num.le(&rhs(&next), &g_lit)?,
        )?;
        let (ta, tb) = (self.poly(t, &a)?, self.poly(t, &b)?);
        let thm = t.lemmas.apply(
            "tighten",
            &[&g_lit, &r_lit, &ta, &tb],
            &[&thm, &Num::is_true(&below)?],
        )?;
        // Rounding can leave a constant on both sides.
        let (conv, l, r) = self.relation(index, Rel::Le, &ta, &tb)?;
        Ok(Fact {
            rel: Rel::Le,
            l,
            r,
            thm: eq_mp(&conv, &thm)?,
        })
    }

    // ---- proving ----

    /// Proves `goal` from the given theorems, or `None` if it does not
    /// follow by linear arithmetic.
    pub fn prove(&self, given: &[Thm], goal: &Term) -> Result<Option<Thm>> {
        let mut facts = Facts::default();
        for thm in given {
            self.learn(&mut facts, thm)?;
        }
        self.goal(&facts, goal, 0)
    }

    fn assuming(&self, facts: &Facts, p: &Term) -> Result<Facts> {
        let mut inner = facts.clone();
        self.learn(&mut inner, &assume(p)?)?;
        Ok(inner)
    }

    fn goal(&self, facts: &Facts, goal: &Term, unfolded: u32) -> Result<Option<Thm>> {
        if goal.is_true() {
            return Ok(Some(true_intro()));
        }
        if let Some((p, q)) = goal.dest_and() {
            let Some(left) = self.goal(facts, p, unfolded)? else {
                return Ok(None);
            };
            let Some(right) = self.goal(facts, q, unfolded)? else {
                return Ok(None);
            };
            return and_intro(&left, &right).map(Some);
        }
        if let Some((p, q)) = goal.dest_imp() {
            let inner = self.goal(&self.assuming(facts, p)?, q, unfolded)?;
            return inner.map(|thm| imp_intro(p, &thm)).transpose();
        }
        if let Some((p, q)) = goal.dest_iff() {
            let Some(there) = self.goal(&self.assuming(facts, p)?, q, unfolded)? else {
                return Ok(None);
            };
            let Some(back) = self.goal(&self.assuming(facts, q)?, p, unfolded)? else {
                return Ok(None);
            };
            return iff_intro(&imp_intro(p, &there)?, &imp_intro(q, &back)?).map(Some);
        }
        if let Some((p, q)) = goal.dest_or() {
            return self.either(facts, p, q, unfolded);
        }
        if let Some((index, rel, a, b)) = self.read(goal) {
            return self.relation_goal(facts, goal, index, rel, a, b);
        }
        if !goal.is_false() && unfolded < 4 {
            let conv = head_unfold(self.subst, self.rules, goal)?;
            let next = rhs(&conv);
            if next != *goal {
                let inner = self.goal(facts, &next, unfolded + 1)?;
                return inner.map(|thm| eq_mp(&sym(&conv)?, &thm)).transpose();
            }
        }
        let absurd = self.refute(facts)?;
        absurd.map(|thm| false_elim(&thm, goal)).transpose()
    }

    fn either(&self, facts: &Facts, p: &Term, q: &Term, unfolded: u32) -> Result<Option<Thm>> {
        // One relation can be assumed false while proving the rest.
        for (one, other, first) in [(p, q, true), (q, p, false)] {
            let Some((index, rel, a, b)) = self.read(one) else {
                continue;
            };
            let place = |thm: &Thm| {
                if first {
                    or_left(thm, q)
                } else {
                    or_right(p, thm)
                }
            };
            let place_other = |thm: &Thm| {
                if first {
                    or_right(p, thm)
                } else {
                    or_left(thm, q)
                }
            };
            let either = if rel == Rel::Eq {
                self.types[index].lemmas.get("eq_cases", &[a, b])?
            } else {
                self.dichotomy(index, rel, a, b)?
            };
            let (_, no) = either
                .concl()
                .dest_or()
                .ok_or_else(|| stuck("not a disjunction"))?;
            let Some(rest) = self.goal(&self.assuming(facts, no)?, other, unfolded)? else {
                continue;
            };
            return or_elim(&either, &place(&assume(one)?)?, &place_other(&rest)?).map(Some);
        }
        if let Some(thm) = self.goal(facts, p, unfolded)? {
            return or_left(&thm, q).map(Some);
        }
        let right = self.goal(facts, q, unfolded)?;
        right.map(|thm| or_right(p, &thm)).transpose()
    }

    fn relation_goal(
        &self,
        facts: &Facts,
        goal: &Term,
        index: usize,
        rel: Rel,
        a: &Term,
        b: &Term,
    ) -> Result<Option<Thm>> {
        let t = &self.types[index];
        if rel == Rel::Eq {
            let (conv, l, r) = self.relation(index, rel, a, b)?;
            if l == r {
                let same = refl(&self.poly(t, &l)?)?;
                return eq_mp(&sym(&conv)?, &same).map(Some);
            }
            let up = self.rel_term(t, Rel::Le, a, b)?;
            let Some(up) = self.relation_goal(facts, &up, index, Rel::Le, a, b)? else {
                return Ok(None);
            };
            let down = self.rel_term(t, Rel::Le, b, a)?;
            let Some(down) = self.relation_goal(facts, &down, index, Rel::Le, b, a)? else {
                return Ok(None);
            };
            return t.lemmas.apply("antisymm", &[a, b], &[&up, &down]).map(Some);
        }
        if rel == Rel::Lt && t.discrete {
            let conv = self.without_lt(index, a, b)?;
            let next = rhs(&conv);
            let (_, _, a, b) = self.read(&next).ok_or_else(|| stuck("not an inequality"))?;
            let inner = self.relation_goal(facts, &next, index, Rel::Le, a, b)?;
            return inner.map(|thm| eq_mp(&sym(&conv)?, &thm)).transpose();
        }
        let either = self.dichotomy(index, rel, a, b)?;
        let (yes, no) = either
            .concl()
            .dest_or()
            .ok_or_else(|| stuck("not a disjunction"))?;
        let Some(absurd) = self.refute(&self.assuming(facts, no)?)? else {
            return Ok(None);
        };
        or_elim(&either, &assume(yes)?, &false_elim(&absurd, goal)?).map(Some)
    }

    /// The two sides of an equation between numbers, multiplied out and
    /// with like terms cancelled, to show why it did not close.
    pub fn sides(&self, goal: &Term) -> Option<(Term, Term)> {
        let (index, rel, a, b) = self.read(goal)?;
        let (_, l, r) = self.relation(index, rel, a, b).ok()?;
        let t = &self.types[index];
        Some((self.shown(t, &l)?, self.shown(t, &r)?))
    }

    /// A sum the way a person writes it: no `1 * x`, no `+ 0`.
    fn shown(&self, t: &Numbers, p: &Poly) -> Option<Term> {
        let mut parts = Vec::new();
        for (c, m) in &p.terms {
            let m = t.mono(m).ok()?;
            parts.push(if *c == one() {
                m
            } else {
                t.product(&t.numeral(&self.num, c).ok()?, &m).ok()?
            });
        }
        if parts.is_empty() || !is_zero(&p.k) {
            parts.push(t.numeral(&self.num, &p.k).ok()?);
        }
        parts
            .into_iter()
            .map(Ok)
            .reduce(|a, b| t.sum(&a?, &b?))?
            .ok()
    }
}

/// `p = p' + c` and `q = q' + c` with as much as possible in `c`.
fn split_common(p: &Poly, q: &Poly) -> (Poly, Poly, Poly) {
    let theirs: BTreeMap<&Mono, &BigUint> = q.terms.iter().map(|(c, m)| (m, c)).collect();
    let mut common = Poly::constant(p.k.clone().min(q.k.clone()));
    for (c, m) in &p.terms {
        if let Some(d) = theirs.get(m) {
            common.terms.push((c.min(d).clone(), m.clone()));
        }
    }
    let shared: BTreeMap<&Mono, &BigUint> = common.terms.iter().map(|(c, m)| (m, c)).collect();
    let less = |side: &Poly| Poly {
        terms: side
            .terms
            .iter()
            .filter_map(|(c, m)| match shared.get(m) {
                Some(d) if *d == c => None,
                Some(d) => Some((c - *d, m.clone())),
                None => Some((c.clone(), m.clone())),
            })
            .collect(),
        k: &side.k - &common.k,
    };
    (less(p), less(q), common.clone())
}

/// Finds a combination of the equations and rows that is absurd.
fn search(mut equations: Vec<Equation>, mut rows: Vec<Row>, discrete: bool) -> Option<Rc<Why>> {
    while !equations.is_empty() {
        for eq in &mut equations {
            let g = content(eq.v.values());
            if discrete && g > one() {
                let whole = BigInt::from(g);
                if (&eq.k % &whole).sign() != Sign::NoSign {
                    // `2 * a = 2 * b + 1`: rounding each way disagrees.
                    return Some(Rc::new(Why::Sum(vec![
                        (one(), Rc::new(Why::Tighten(eq.least.clone()))),
                        (one(), Rc::new(Why::Tighten(eq.most.clone()))),
                    ])));
                }
                for c in eq.v.values_mut() {
                    *c = &*c / &whole;
                }
                eq.k = &eq.k / &whole;
                eq.least = Rc::new(Why::Tighten(eq.least.clone()));
                eq.most = Rc::new(Why::Tighten(eq.most.clone()));
            }
            if eq.v.is_empty() {
                match eq.k.sign() {
                    Sign::Minus => return Some(eq.least.clone()),
                    Sign::Plus => return Some(eq.most.clone()),
                    Sign::NoSign => {}
                }
            }
        }
        equations.retain(|eq| !eq.v.is_empty());
        // The equation with the smallest coefficient, preferably 1.
        let Some((i, x)) = equations
            .iter()
            .enumerate()
            .flat_map(|(i, eq)| {
                eq.v.iter()
                    .map(move |(x, c)| (c.magnitude().clone(), i, *x))
            })
            .min()
            .map(|(_, i, x)| (i, x))
        else {
            break;
        };
        let pivot = equations.swap_remove(i);
        let c = &pivot.v[&x];
        let negative = c.sign() == Sign::Minus;
        let scale = c.magnitude().clone();
        // `scale * target + factor * pivot` has no `x`.
        let factor_for = |d: &BigInt| if negative { d.clone() } else { -d };
        let reason = |target: &Rc<Why>, factor: &BigInt, flip: bool| {
            let positive = (factor.sign() == Sign::Plus) != flip;
            let side = if positive { &pivot.least } else { &pivot.most };
            Rc::new(Why::Sum(vec![
                (scale.clone(), target.clone()),
                (factor.magnitude().clone(), side.clone()),
            ]))
        };
        for eq in &mut equations {
            let Some(d) = eq.v.get(&x) else { continue };
            let factor = factor_for(d);
            let (v, k) = combine((&eq.v, &eq.k, &scale), (&pivot.v, &pivot.k, &factor));
            eq.least = reason(&eq.least, &factor, false);
            eq.most = reason(&eq.most, &factor, true);
            eq.v = v;
            eq.k = k;
        }
        for row in &mut rows {
            let Some(d) = row.v.get(&x) else { continue };
            let factor = factor_for(d);
            let (v, k) = combine((&row.v, &row.k, &scale), (&pivot.v, &pivot.k, &factor));
            row.why = reason(&row.why, &factor, false);
            row.v = v;
            row.k = k;
        }
    }
    loop {
        // Keep the strongest row for each combination of unknowns.
        let mut best: BTreeMap<Vec<(usize, BigInt)>, Row> = BTreeMap::new();
        for mut row in rows {
            if discrete {
                row.tighten();
            }
            match row.verdict() {
                Some(false) => return Some(row.why),
                Some(true) => continue,
                None => {}
            }
            let key: Vec<(usize, BigInt)> = row.v.iter().map(|(x, c)| (*x, c.clone())).collect();
            match best.get(&key) {
                Some(old) if (&old.k, !old.strict) <= (&row.k, !row.strict) => {}
                _ => {
                    best.insert(key, row);
                }
            }
        }
        rows = best.into_values().collect();
        if rows.is_empty() || rows.len() > MAX_ROWS {
            return None;
        }
        // Eliminate the unknown that adds the fewest rows.
        let mut signs: BTreeMap<usize, (usize, usize)> = BTreeMap::new();
        for row in &rows {
            for (x, c) in &row.v {
                let entry = signs.entry(*x).or_default();
                if c.sign() == Sign::Plus {
                    entry.0 += 1;
                } else {
                    entry.1 += 1;
                }
            }
        }
        let (&x, _) = signs
            .iter()
            .min_by_key(|(_, (p, n))| (p * n) as i64 - (p + n) as i64)?;
        let (with, mut rest): (Vec<Row>, Vec<Row>) =
            rows.into_iter().partition(|row| row.v.contains_key(&x));
        let (up, down): (Vec<Row>, Vec<Row>) = with
            .into_iter()
            .partition(|row| row.v[&x].sign() == Sign::Plus);
        if rest.len() + up.len() * down.len() > MAX_ROWS {
            return None;
        }
        for p in &up {
            for n in &down {
                let (a, b) = (p.v[&x].magnitude(), n.v[&x].magnitude());
                let g = gcd(a, b);
                let (cp, cn) = (b / &g, a / &g);
                let (v, k) = combine((&p.v, &p.k, &cp), (&n.v, &n.k, &BigInt::from(cn.clone())));
                rest.push(Row {
                    v,
                    k,
                    strict: p.strict || n.strict,
                    why: Rc::new(Why::Sum(vec![(cp, p.why.clone()), (cn, n.why.clone())])),
                });
            }
        }
        rows = rest;
    }
}
