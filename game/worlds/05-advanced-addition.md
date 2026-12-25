# advanced_addition: Advanced Addition World
needs: implication

Cancelling, and what it means for a sum to be zero. These combine induction
with implications.

## add_right_cancel: Cancelling on the right
theorem: add_right_cancel (a b n : Nat) : a + n = b + n -> a = b

This is `add_one_inj` for any number, not just 1. The induction hypothesis will
be an **if ... then**, so you can `apply` it.

Do the induction *before* you `intro`, so that `n` is not yet mentioned in an
assumption.

### hint
`induction n`. In the zero case, `intro h` and tidy up `h` with
`rewrite add_zero at h`, twice.
### hint
In the succ case, `intro h`, then `rewrite add_succ at h` twice.
### hint
`apply ih` leaves `a + k = b + k`. Then `apply succ_inj`.

## add_left_cancel: Cancelling on the left
theorem: add_left_cancel (a b n : Nat) : n + a = n + b -> a = b

### hint
No induction is needed. `rewrite add_comm n a` and `rewrite add_comm n b`
turn this into the last level.

## add_left_eq_self: Adding nothing
theorem: add_left_eq_self (x y : Nat) : x + y = y -> x = 0

If adding `x` changes nothing, `x` was zero.

To use `add_right_cancel` you need a `+ y` on both sides, so think of the `y`
on the right as `0 + y`. When a theorem has a variable that the goal doesn't
mention, name it: `apply add_right_cancel x 0 y`.

### hint
`intro h`, then `apply add_right_cancel x 0 y`.
### hint
The goal is `x + y = 0 + y`. `rewrite zero_add` makes it match `h`.

## add_right_eq_self: Adding nothing, the other way
theorem: add_right_eq_self (x y : Nat) : x + y = x -> y = 0

### hint
`rewrite add_comm x y` first. Then compare the goal with the last level.
### hint
`exact add_left_eq_self y x`

## add_right_eq_zero: A sum that is zero
theorem: add_right_eq_zero (a b : Nat) : a + b = 0 -> a = 0
tactics: cases, contradiction

`cases b` is like induction without the induction hypothesis: `b` is either `0`
or `succ(k)`. Use it when you only need to know which.

One of the two cases can't happen. When you have a statement and its negation
among your assumptions, `contradiction` finishes the proof.

### hint
`cases b`. In the zero case, `intro h`, tidy up `h`, and use it.
### hint
In the succ case, `h` becomes `succ(a + k) = 0`. That is impossible, by
`succ_ne_zero`.
### hint
`have h2 := succ_ne_zero (a + k)` gives you the negation of `h`. Then
`contradiction`.

## add_left_eq_zero: The other half
theorem: add_left_eq_zero (a b : Nat) : a + b = 0 -> b = 0

### hint
Use `add_comm` and the last level.
### hint
`rewrite add_comm`, `exact add_right_eq_zero b a`
