# remainders: Cases and Remainders
needs: divides

Divide an integer `n` by 2, and the remainder is 0 or 1. Divide it by 3, and
the remainder is 0, 1 or 2. When a proof needs to know more about `n`, it can
look at each of these cases in turn.

`mod(n, d)` is the remainder and `div(n, d)` the quotient. `arith` knows that
`n = d * div(n, d) + mod(n, d)` and that the remainder is between 0 and `d`,
when `d` is a particular number such as 3.

## int_even_or_odd: Even or odd
theorem: int_even_or_odd (n : Int) : Even(n) \/ Odd(n)
tactics: have, cases, left, right

Every integer is even or odd. That sounds too obvious to prove, but the
definitions only say what the two words mean. They do not say that one of them
always applies.

First claim something about the remainder:

    have h : mod(n, 2) = 0 \/ mod(n, 2) = 1

You get two goals. The first is the claim itself, which `arith` proves. After
that you can use `h`. Type `cases h` to look at its two sides one after the
other, and `left` or `right` to say which half of the goal you will prove.

### hint
When the remainder is 0, `n` is twice its quotient: `left`, then
`exists div(n, 2)`, then `arith`.
### hint
When the remainder is 1, it is `right`, and then the same number works.

### done
From now on, `cases int_even_or_odd {n := a}` gives you the two cases for
any `a`.

### paper
Divide `n` by 2, with quotient `q` and remainder `r`, so that `n = 2 * q + r`.
The remainder satisfies `0 ≤ r < 2`, so {{`r = 0` or `r = 1`|`r = 1` or `r = 2`|`r = 0`}}.
If `r = 0`, then `n = 2 * q`, so `n` is {{even|odd}}.
If instead `r = 1`, then `n = 2 * q + 1`, so `n` is {{odd|even}}.
In both cases, `n` is even or odd.

## int_parity_sum: One of three
theorem: int_parity_sum (a b : Int) : Even(a) \/ (Even(b) \/ Even(a + b))
tactics: apply, exact

Among `a`, `b` and `a + b`, at least one is even. Look at the cases for `a`
first. You need the cases for `b` only when `a` is odd.

`cases int_even_or_odd {n := a}` starts you off.

### hint
If `a` is even you are done with `left`. Otherwise, take cases for `b`.
### hint
If both are odd, then `a + b` is even. `apply int_odd_add` uses the theorem
you proved in the first world.

## int_three_cases: Remainders of 3
theorem: int_three_cases (n : Int) : exists k : Int, n = 3 * k \/ (n = 3 * k + 1 \/ n = 3 * k + 2)

The same idea with 3 in place of 2. Which `k` works in all three cases?

### hint
The quotient, `div(n, 3)`, works every time.
### hint
After `exists div(n, 3)`, `arith` knows enough to finish.

## int_square_mod_three: Squares and 3
theorem: int_square_mod_three (n : Int) : exists k : Int, n * n = 3 * k \/ n * n = 3 * k + 1

A square never leaves the remainder 2 when you divide it by 3. Check a few:
0, 1, 4, 9, 16, 25.

Start from the three cases for `n` that you just proved, and square each one.
This time the `k` is different in each case, so split into cases *before* you
name it.

### hint
`obtain k hk := int_three_cases {n := n}`, and then `cases hk`.
### hint
If `n = 3 * k + 1`, then `n * n = 3 * (3 * k * k + 2 * k) + 1`.
### hint
If `n = 3 * k + 2`, then `n * n = 9 * k * k + 12 * k + 4`, and the 4 is
`3 + 1`.

### done
So 1,000,001 is not a square: it leaves the remainder 2, and nobody has to
take a square root to see it.

## int_divides_consecutive: Three in a row
theorem: int_divides_consecutive (n : Int) : Divides(3, n) \/ (Divides(3, n + 1) \/ Divides(3, n + 2))

Of any three consecutive integers, one is a multiple of 3.
