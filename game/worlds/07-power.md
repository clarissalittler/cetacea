# power: Power World
needs: multiplication

Powers are repeated multiplication. This world is short on new ideas and long on
practice.

## zero_pow_zero: Zero to the zero
theorem: zero_pow_zero : 0 ^ 0 = 1
theorems: pow_zero

You can guess that powers are defined by two equations. Here is the first:

`pow_zero (a : Nat) : a ^ 0 = 1`

### hint
`rewrite pow_zero`

### done
Some calculus books leave 0 to the 0 undefined. For natural numbers there is a
clear answer: multiplying together no numbers at all gives 1.

## zero_pow_succ: Zero to anything else
theorem: zero_pow_succ (m : Nat) : 0 ^ succ(m) = 0
theorems: pow_succ

The second equation:

`pow_succ (a n : Nat) : a ^ succ(n) = a ^ n * a`

### hint
`rewrite pow_succ`, and then look at what you are multiplying by.

## pow_one: To the power one
theorem: pow_one (a : Nat) : a ^ 1 = a

### hint
`1` is `succ(0)`: use `pow_succ`, then `pow_zero`, then `one_mul`.

## one_pow: Powers of one
theorem: one_pow (m : Nat) : 1 ^ m = 1

### hint
`induction m`

## pow_two: Squares
theorem: pow_two (a : Nat) : a ^ 2 = a * a

### hint
`2` is `succ(1)`.

## pow_add: Adding exponents
theorem: pow_add (a m n : Nat) : a ^ (m + n) = a ^ m * a ^ n

### hint
`induction n`. The zero case uses `add_zero`, `pow_zero` and `mul_one`.
### hint
In the succ case: `add_succ`, `pow_succ` twice, `ih`, and then `mul_assoc`.

## mul_pow: A power of a product
theorem: mul_pow (a b n : Nat) : (a * b) ^ n = a ^ n * b ^ n

The hard part is putting four factors in the right order.

### hint
`induction n`. In the succ case, `rewrite pow_succ` three times and then
`rewrite ih`.
### hint
You have `(a ^ k * b ^ k) * (a * b)` and want `(a ^ k * a) * (b ^ k * b)`.
Move all the brackets to the right with `mul_assoc`.
### hint
Now only the middle is wrong: `b ^ k * (a * b)` against `a * (b ^ k * b)`.
Use `rewrite <- mul_assoc (b ^ k) a b`, `rewrite mul_comm (b ^ k) a`, and
`mul_assoc` once more.

## pow_pow: A power of a power
theorem: pow_pow (a m n : Nat) : (a ^ m) ^ n = a ^ (m * n)

### hint
`induction n`. The zero case uses `pow_zero` twice and `mul_zero` once.
### hint
In the succ case you will need `pow_add`, from two levels ago.

## add_sq: The square of a sum
theorem: add_sq (a b : Nat) : (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b

The boss level. Plan it on paper first.

### hint
Write out the squares with `pow_two`, three times, then multiply out the left
side with `mul_add` and `add_mul`.
### hint
On the right, `rewrite two_mul` and `rewrite add_mul` turn `2 * a * b` into
`a * b + a * b`.
### hint
`rewrite mul_comm b a` makes the two middle terms the same. What is left is
adding things in a different order: `add_assoc`, `add_comm` and
`add_right_comm`.

### done
If you came through Algorithm World, you may have let `simp` do the last part.
