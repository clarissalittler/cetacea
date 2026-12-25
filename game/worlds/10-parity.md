# parity: Parity World
needs: multiplication, implication

Even, odd and "divides": the definitions from Module 5, and proofs that follow
the same pattern you use on paper. Unpack the definitions, find the witness, do
the algebra.

## even_four: Four is even
theorem: even_four : Even(4)
tactics: exists, unfold, decide

A number is even if it is twice something:

`Even(n)` means `exists k : Nat, n = 2 * k`

`unfold Even` replaces the word with its meaning. To prove that something
exists, produce it: `exists 5` would say "take k to be 5". (That is not the
right number.) The calculation that is left can be done by `decide`.

### hint
Two times what is four?
### hint
`unfold Even`, `exists 2`, `decide`

## even_add_self: Twice anything is even
theorem: even_add_self (n : Nat) : Even(n + n)

### hint
`n + n` is two times what?
### hint
`unfold Even`, `exists n`, and then you proved `two_mul` in Multiplication
World.

## even_add_even: Even plus even
theorem: even_add_even (a b : Nat) (ha : Even(a)) (hb : Even(b)) : Even(a + b)
tactics: obtain

Now you are *given* that two numbers are even. After `unfold Even at ha`, the
command `obtain x hx := ha` takes out the number that exists, calls it `x`, and
calls the fact about it `hx`.

Use **different names** for the two numbers. Using the same letter twice is
the most common mistake in this proof on paper. Here the checker won't let you.

### hint
Unpack both: you get `a = 2 * x` and `b = 2 * y`. Then what is `a + b`?
### hint
`unfold Even`, `exists x + y`, and rewrite with `hx` and `hy`.
### hint
What is left is `mul_add`.

### done
On paper: "Let a and b be even. Then a = 2x and b = 2y for some x and y, so
a + b = 2x + 2y = 2(x + y), which is even." Line by line, that is what you just
typed.

## odd_succ_even: One more than an even number
theorem: odd_succ_even (n : Nat) (h : Even(n)) : Odd(n + 1)

`Odd(n)` means `exists k : Nat, n = 2 * k + 1`.

### hint
Unpack `h` as `n = 2 * k`. The same `k` works for `n + 1`.

## even_succ_odd: One more than an odd number
theorem: even_succ_odd (n : Nat) (h : Odd(n)) : Even(n + 1)

This time the witness changes.

### hint
If `n = 2 * k + 1`, then `n + 1 = 2 * k + 2`. That is two times what?
### hint
Use `succ(k)`, so that `mul_succ` applies. Then compare `2 * k + 1 + 1` with
`2 * k + 2`: that is `add_assoc`, and `1 + 1 = 2`, which is one `add_succ` and
one `add_zero` away.

## odd_add_odd: Odd plus odd
theorem: odd_add_odd (a b : Nat) (ha : Odd(a)) (hb : Odd(b)) : Even(a + b)

You could unpack everything. Or you could notice that you know something about
"one more than an odd number".

### hint
Unpack only `hb`, as `b = 2 * y + 1`. Then `a + b` is `(a + 2 * y) + 1`.
### hint
Alternatively unpack both, and use `succ(x + y)` as the witness.
### hint
With `succ(x + y)`: `mul_succ` and `mul_add` on the right, and then it is all
moving brackets and swapping terms.

## even_or_odd: Every number is one or the other
theorem: even_or_odd (n : Nat) : Even(n) \/ Odd(n)
tactics: left, right, cases

To prove "P or Q", choose one: `left` or `right`. To *use* an "or" called `h`,
do `cases h`, which gives you one goal for each possibility.

### hint
`induction n`. Zero is even: go `left`.
### hint
In the succ case, `cases ih`. If `k` is even then `succ(k)` is odd, and the
other way round. You proved both, for `k + 1`.
### hint
`rewrite all succ_eq_add_one` turns every `succ(k)` into `k + 1`. Without
`all`, only the first one changes.

### done
You will use this fact as "division into two cases" in Module 6.

## divides_add: Dividing a sum
theorem: divides_add (d a b : Nat) (ha : Divides(d, a)) (hb : Divides(d, b)) : Divides(d, a + b)

`Divides(d, n)` means `exists k : Nat, n = d * k`. So `Even(n)` is the same as
`Divides(2, n)`.

### hint
This is `even_add_even` with `d` in place of `2`.

### done
You just generalized a proof by noticing that it never used anything about the
number 2.

## divides_trans: Dividing is transitive
theorem: divides_trans (a b c : Nat) (hab : Divides(a, b)) (hbc : Divides(b, c)) : Divides(a, c)

### hint
Unpack both: `b = a * x` and `c = b * y`. Substitute the first into the second.
### hint
The witness is `x * y`. Then use `mul_assoc`.

### done
You proved that "divides" is transitive the same way as `<=`: unpack, combine
the witnesses, and use associativity.
