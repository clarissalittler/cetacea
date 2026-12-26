# euclid: Euclid's Algorithm
needs: divides

`gcd(a, b)` is the greatest common divisor of `a` and `b`. Euclid's algorithm
finds it without factoring anything: replace `a` and `b` by `b` and the
remainder of `a` divided by `b`, until the remainder is 0.

## gcd_trace: One line at a time
theorem: gcd_trace : gcd(48, 18) = gcd(18, 12)
tactics: have, apply
theorems: gcd_step

The theorem `gcd_step` is one line of the algorithm:

    gcd_step (a b : Int) : 0 < b -> gcd(a, b) = gcd(b, mod(a, b))

Here `mod(a, b)` is the remainder of `a` divided by `b`, and `arith` can work
it out for particular numbers. Start with what the theorem says about 48 and
18:

    have line : gcd(48, 18) = gcd(18, mod(48, 18))

To prove that, `apply gcd_step`, and then show that 18 is positive.

### hint
Next, work out the remainder: `have r : mod(48, 18) = 12`, which `arith`
proves.
### hint
`rewrite r at line` puts the 12 into the line, and then `arith` finishes.

### done
That was the first row of a trace table.

## gcd_finish: The whole algorithm
theorem: gcd_finish : gcd(30, 12) = 6
theorems: gcd_zero

Now go all the way: from 30 and 12 to 12 and 6, and from there to 6 and 0.
When the second number is 0, the first is the answer. That is

    gcd_zero (a : Int) : 0 <= a -> gcd(a, 0) = a

### hint
You need four claims: the two lines, `gcd(6, 0) = 6`, and one for each
remainder: `mod(30, 12) = 6` and `mod(12, 6) = 0`.
### hint
Put the remainders into the lines with `rewrite ... at ...`. Then the three
equations about `gcd` follow each other, and `arith` puts them together.

## gcd_common_left: What a common divisor divides
theorem: gcd_common_left (d a b q : Int) : Divides(d, a) -> Divides(d, b) -> Divides(d, a - b * q)

Why does the algorithm work? Because no common divisor gets lost. If `d`
divides `a` and `b`, it also divides what is left of `a` after taking away `b`
as often as you like.

### hint
`a - b * q` is `d * j - d * k * q`.

## gcd_common_right: And back again
theorem: gcd_common_right (d a b q : Int) : Divides(d, b) -> Divides(d, a - b * q) -> Divides(d, a)

And none is gained: a common divisor of `b` and the remainder already divided
`a`. So both pairs have exactly the same common divisors, and the greatest one
is the same too.

### hint
From `b = d * j` and `a - b * q = d * k`, solve for `a`.
### hint
Claim it first: `have ha : a = b * q + d * k`.

## gcd_self: A number and itself
theorem: gcd_self (a : Int) : 0 < a -> gcd(a, a) = a
tactics: exact
theorems: divides_iff_mod, divides_refl

One line of the algorithm is enough here. The remainder of `a` divided by
itself is 0, and `gcd_zero` says that `gcd(a, 0) = a` when `0 ≤ a`.

For the remainder, `divides_iff_mod` goes between the two ways of saying that
`d` divides `n`:

    divides_iff_mod (d n : Int) : 0 < d -> (Divides(d, n) <-> mod(n, d) = 0)

### hint
Claim `have r : mod(a, a) = 0` first.
### hint
To prove the claim, `apply (divides_iff_mod h).left` turns it around, and then
`exact divides_refl` finishes it.

## gcd_combination: Working backwards
theorem: gcd_combination : exists x y : Int, 48 * x + 18 * y = 6

The gcd of 48 and 18 is 6, and it can be written as a combination of the two.
Run the algorithm backwards: `6 = 18 - 12`, and `12 = 48 - 2 * 18`.

### hint
`6 = 18 - (48 - 2 * 18)`. How many 48s is that, and how many 18s?

### done
That a combination like this always exists is called *Bézout's identity*.

## gcd_divides_all: Everything you can make
theorem: gcd_divides_all (a b x y : Int) : Divides(gcd(a, b), a * x + b * y)
theorems: gcd_divides_left, gcd_divides_right

Every combination of `a` and `b` is a multiple of their gcd. You have the
theorems `gcd_divides_left` and `gcd_divides_right`, and in Divisibility World
you proved something about combinations.

### hint
`apply int_divides_combination`.

## gcd_neighbours: Neighbours share nothing
theorem: gcd_neighbours (d n : Int) : Divides(d, n) -> Divides(d, n + 1) -> Divides(d, 1)

A common divisor of two consecutive integers divides 1. So the only ones are 1
and -1.

### hint
`1 = (n + 1) - n`.

## tf_gcd_sum: True or false?
theorem: tf_gcd_sum : forall a b c : Int, gcd(a, b) = 1 -> gcd(b, c) = 1 -> gcd(a, c) = 1
disproof: exists a b c : Int, gcd(a, b) = 1 /\ (gcd(b, c) = 1 /\ not gcd(a, c) = 1)
tactics: split, decide

If `a` and `b` have no common divisor above 1, and neither do `b` and `c`,
does the same hold for `a` and `c`?

This time you are asked to decide. Pick a side: prove the claim, or name three
numbers for which it fails. `decide` settles a statement about particular
numbers, and works out a gcd by itself.
