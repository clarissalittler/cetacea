# multiplication: Multiplication World
needs: addition

The same game with a new operation. Multiplication is repeated addition, so
everything you proved about `+` comes back.

## mul_one: Times one
theorem: mul_one (m : Nat) : m * 1 = m
theorems: mul_zero, mul_succ

Multiplication is defined by two equations, again looking at the number on the
right:

`mul_zero (a : Nat) : a * 0 = 0`

`mul_succ (a b : Nat) : a * succ(b) = a * b + a`

### hint
`1` is `succ(0)`, so start with `rewrite mul_succ`.
### hint
Then `rewrite mul_zero`. What is left is something you proved in Addition
World.

## zero_mul: Zero times
theorem: zero_mul (m : Nat) : 0 * m = 0

The zero is on the left, where the definition can't see it. You have been here
before.

### hint
`induction m`.
### hint
In the succ case: `rewrite mul_succ`, `rewrite ih`, `rewrite add_zero`.

### done
This is Exercise 11 in Module 4 of the notes. Compare it with `zero_add`.

## succ_mul: Successor times
theorem: succ_mul (a b : Nat) : succ(a) * b = a * b + b

The partner of `mul_succ`. The succ case takes a few steps, so go slowly and
look at both sides after each one.

### hint
`induction b`. In the succ case, start with `rewrite mul_succ` twice, once for
each side, and then `rewrite ih`.
### hint
`rewrite add_succ` twice brings both `succ`s to the front.
### hint
Now the two sides differ only in the order of the last two terms. That is
`add_right_comm`.

## mul_comm: Multiplication is commutative
theorem: mul_comm (a b : Nat) : a * b = b * a

### hint
`induction b`. The zero case uses `mul_zero` and `zero_mul`.
### hint
In the succ case, `rewrite mul_succ`, `rewrite succ_mul`, and then `ih`.

## one_mul: One times
theorem: one_mul (m : Nat) : 1 * m = m

You can do this without induction.

### hint
Turn it into something you know with `rewrite mul_comm`.

## two_mul: Doubling
theorem: two_mul (m : Nat) : 2 * m = m + m

Remember that `2` is `succ(1)`.

### hint
`rewrite succ_mul` turns `2 * m` into `1 * m + m`.

## mul_add: Multiplying out a bracket
theorem: mul_add (a b c : Nat) : a * (b + c) = a * b + a * c

You may know this as the *distributive law*.

### hint
Any of the three variables works, but `c` is the shortest, because it is on the
right of both `+` and `*`.
### hint
In the succ case: `add_succ`, then `mul_succ`, then `ih`, then `mul_succ`
again. Then compare the brackets.
### hint
`add_assoc` fixes the brackets.

## add_mul: Multiplying out on the other side
theorem: add_mul (a b c : Nat) : (a + b) * c = a * c + b * c

### hint
You have `mul_comm` and `mul_add`, so no induction is needed.
### hint
`rewrite mul_comm`, `rewrite mul_add`, and then turn `c * a` and `c * b` round
with `rewrite mul_comm c a` and `rewrite mul_comm c b`.

## mul_assoc: Multiplication is associative
theorem: mul_assoc (a b c : Nat) : a * b * c = a * (b * c)

### hint
`induction c`.
### hint
In the succ case, after `rewrite mul_succ`, `rewrite ih` and `rewrite mul_succ`
there is a bracket to multiply out with `mul_add`.

### done
That is all of the arithmetic you learned in school, proved from four
equations.
