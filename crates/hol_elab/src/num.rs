//! Numerals as terms.
//!
//! A number up to [`MAX_TOWER`] is written with successors, as the
//! course reads it. A larger one is written in binary with the prelude's
//! `Nat.bit0(n) = n + n` and `Nat.bit1(n) = n + n + 1`, ending at `1`.

use hol_kernel::{Term, TermView, Theory};
use num_bigint::BigUint;

pub const BIT0: &str = "Nat.bit0";
pub const BIT1: &str = "Nat.bit1";

/// The largest number written as a successor tower. Every traversal of a
/// term is recursive, so a tower's size is a stack depth; this keeps it
/// within what the browser build's stack can carry.
pub const MAX_TOWER: u32 = 500;

/// The number a term denotes, when it is built from `zero`, `succ` and
/// the binary digits alone.
pub fn numeral_value(term: &Term) -> Option<BigUint> {
    // Outermost first; the innermost must be `zero`.
    let mut digits: Vec<u8> = Vec::new();
    let mut current = term;
    loop {
        match current.view() {
            TermView::Const(name, _) if name.as_str() == "zero" => break,
            TermView::App(f, x) => {
                let (name, _) = f.as_const()?;
                digits.push(match name.as_str() {
                    "succ" => 2,
                    BIT0 => 0,
                    BIT1 => 1,
                    _ => return None,
                });
                current = x;
            }
            _ => return None,
        }
    }
    let mut value = BigUint::from(0u32);
    // A run of successors is added at once.
    let mut run = 0u32;
    for digit in digits.into_iter().rev() {
        if digit == 2 {
            run += 1;
            continue;
        }
        value += std::mem::take(&mut run);
        value = value * 2u32 + u32::from(digit);
    }
    Some(value + run)
}

/// The constants numerals are written with.
#[derive(Clone, Debug)]
pub struct Digits {
    pub zero: Term,
    pub succ: Term,
    /// Absent only while the prelude that defines them is being checked.
    bits: Option<[Term; 2]>,
}

impl Digits {
    pub fn new(theory: &Theory) -> hol_kernel::Result<Digits> {
        let bit = |name: &str| theory.generic_constant(name).ok();
        Ok(Digits {
            zero: theory.generic_constant("zero")?,
            succ: theory.generic_constant("succ")?,
            bits: bit(BIT0).zip(bit(BIT1)).map(|(a, b)| [a, b]),
        })
    }

    /// `Nat.bit0`, or `Nat.bit1` when `one` is set.
    pub fn bit(&self, one: bool) -> hol_kernel::Result<&Term> {
        self.bits
            .as_ref()
            .map(|bits| &bits[usize::from(one)])
            .ok_or_else(|| hol_kernel::KernelError::new("numeral", "binary digits are not defined"))
    }

    /// The successor tower for `n`.
    pub fn tower(&self, n: u32) -> hol_kernel::Result<Term> {
        let mut term = self.zero.clone();
        for _ in 0..n {
            term = Term::app(&self.succ, &term)?;
        }
        Ok(term)
    }

    /// The binary form of `n`, whatever its size.
    pub fn binary(&self, n: &BigUint) -> hol_kernel::Result<Term> {
        let bits = n.bits();
        if bits <= 1 {
            return self.tower(u32::from(bits == 1));
        }
        let mut term = self.tower(1)?;
        for i in (0..bits - 1).rev() {
            term = Term::app(self.bit(n.bit(i))?, &term)?;
        }
        Ok(term)
    }

    /// The form in which `n` is written and shown: a tower while that is
    /// short enough, and binary past that.
    pub fn numeral(&self, n: &BigUint) -> hol_kernel::Result<Term> {
        match u32::try_from(n) {
            Ok(small) if small <= MAX_TOWER => self.tower(small),
            _ => self.binary(n),
        }
    }
}

/// Whether the term's outermost layer is a binary digit.
pub fn is_digit(term: &Term) -> bool {
    term.as_app()
        .is_some_and(|(f, _)| f.is_const_named(BIT0) || f.is_const_named(BIT1))
}

/// The number types other than `Nat`. A library file declares each one,
/// with its operations named `Int.add` and so on, and the ordinary
/// symbols then work on it.
pub const NUMBER_TYPES: [&str; 2] = ["Int", "Real"];

/// `("Int", "add")` for `Int.add`, for the operations that have symbols.
pub fn number_operation(name: &str) -> Option<(&str, &str)> {
    let (ty, op) = name.split_once('.')?;
    let known = NUMBER_TYPES.contains(&ty)
        && matches!(
            op,
            "add" | "sub" | "mul" | "div" | "neg" | "pow" | "le" | "lt"
        );
    known.then_some((ty, op))
}
