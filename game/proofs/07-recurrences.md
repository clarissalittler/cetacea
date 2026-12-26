# recurrences: Sums and Recurrences
needs: even_odd

Here the variables are *natural numbers*: 0, 1, 2, and so on. Their proofs use
**induction**. Show the statement for 0. Then suppose that it holds for `k`,
and show it for the next number, `succ(k)`, which is `k + 1`.

These functions are given by what they are at 0 and how each value comes from
the ones before:

    sumTo(0) = 0        sumTo(k + 1) = sumTo(k) + (k + 1)
    sumOdd(0) = 0       sumOdd(k + 1) = sumOdd(k) + (2 * k + 1)
    sumPow(0) = 0       sumPow(k + 1) = sumPow(k) + 2 ^ k

So `sumTo(4) = 1 + 2 + 3 + 4`, `sumOdd(4) = 1 + 3 + 5 + 7` and
`sumPow(4) = 1 + 2 + 4 + 8`.

## rec_compute: Working one out
theorem: rec_compute : sumTo(10) = 55
tactics: decide, refl, simp

`decide` works out a value from the definition.

### hint
Type `decide`.

## rec_sum_to: One to n
theorem: rec_sum_to (n : Nat) : 2 * sumTo(n) = n * (n + 1)
tactics: induction, rewrite, have

The sum of the numbers from 1 to `n`, without a fraction. Type `induction n`.

In the second case, `ih` is what you may suppose about `k`. Use the
definition to say what the next sum is:

    have step : sumTo(succ(k)) = sumTo(k) + succ(k)

That is true by definition, so `refl` proves it. Rewrite with it, and the rest
is algebra.

### hint
The case for 0 is about particular numbers, so `decide` does it.
### hint
In the other case, after the claim, type `rewrite step` and then `arith`.
`arith` uses `ih` by itself.

### done
The proof says: whatever was true for `k`, adding one more number keeps it
true for `k + 1`.

### paper
We prove `2 * sumTo(n) = n * (n + 1)` by induction on `n`.
For {{`n = 0`|`n = 1`|`n = k`}}, both sides are 0.
Now suppose that {{`2 * sumTo(k) = k * (k + 1)`|`2 * sumTo(n) = n * (n + 1)` for every `n`|`2 * sumTo(k + 1) = (k + 1) * (k + 2)`}}.
By the definition of the sum, `2 * sumTo(k + 1) = 2 * sumTo(k) + 2 * (k + 1)`.
By the induction hypothesis, this is `k * (k + 1) + 2 * (k + 1)`.
That equals `(k + 1) * (k + 2)`, which is the statement for `k + 1`.

## rec_sum_odd: The odd numbers
theorem: rec_sum_odd (n : Nat) : sumOdd(n) = n * n

The first `n` odd numbers add up to a square: `1`, `1 + 3 = 4`,
`1 + 3 + 5 = 9`.

### hint
The same steps: say what `sumOdd(succ(k))` is, rewrite, and use `arith`.

## rec_sum_pow: Powers of two
theorem: rec_sum_pow (n : Nat) : sumPow(n) + 1 = 2 ^ n

`1 + 2 + 4 + 8` is one less than 16.

You will need two facts in the second case: what `sumPow(succ(k))` is, and
that `2 ^ succ(k) = 2 ^ k * 2`. Both are true by definition.

## rec_lt_pow: Slow and fast
theorem: rec_lt_pow (n : Nat) : n < 2 ^ n

An inequality this time. `arith` can handle those too.

## rec_same_pow: Looking back two steps
theorem: rec_same_pow (n : Nat) : jump(n) = 2 ^ n
tactics: strong_induction, cases, apply

This function uses the *two* values before it:

    jump(0) = 1    jump(1) = 2    jump(k + 2) = jump(k + 1) + 2 * jump(k)

Knowing the statement for `k` is not enough now. **Strong induction** lets you
suppose it for *every* smaller number:

    strong_induction n with ih

After that, `cases n with m` splits off 0, and `cases m with k` splits off 1.
What is left is a number of the form `k + 2`.

### hint
For 0 and 1, `decide` is enough.
### hint
In the last case, get the two facts you need:
`have a : jump(k) = 2 ^ k`. To prove it, `apply ih`, and `arith` shows that
`k` is smaller.
### hint
You also need `jump(k + 1) = 2 ^ (k + 1)`, and three facts that hold by
definition: `jump(k + 2) = jump(k + 1) + 2 * jump(k)`,
`2 ^ (k + 1) = 2 ^ k * 2` and `2 ^ (k + 2) = 2 ^ k * 2 * 2`.

### done
There were two starting values, so there were two cases without an induction
hypothesis. That is how you know how many base cases a proof needs.

## rec_fib_pos: Fibonacci
theorem: rec_fib_pos (n : Nat) : 1 <= fib(n + 1)

The Fibonacci numbers are `fib(0) = 0`, `fib(1) = 1` and
`fib(k + 2) = fib(k) + fib(k + 1)`. From the second one on, they are all at
least 1.

Is strong induction needed here?

### hint
No, plain induction is enough: `fib(k + 2) = fib(k) + fib(k + 1)`, and the
second part is already at least 1.

## rec_stamps: Stamps
theorem: rec_stamps (n : Nat) : 8 <= n -> exists a b : Nat, n = 3 * a + 5 * b

With 3-cent and 5-cent stamps you can pay every amount from 8 cents up. If you
can pay `n - 3`, you can pay `n`: add one more 3-cent stamp. That goes three
steps back, so use strong induction, with three amounts to do by hand.

Start with `strong_induction n with ih` *before* the `intro`.

### hint
Claim that `n` is 8, 9 or 10, or that there is an `m` with `n = m + 3` and
`8 ≤ m`. For the last one, name `n - 3`.
### hint
In the last case, `ih m` needs `m < n` and `8 ≤ m`. It gives you `a` and `b`
for `m`; use `a + 1` and `b` for `n`.
