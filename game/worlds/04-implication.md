# implication: Implication World
needs: addition

Statements with "if ... then" and "not". These are the same rules as in
Module 3 and Proof Circuits, now used on numbers.

## exact_first: The exact tactic
theorem: exact_first (x y z : Nat) (h1 : x + y = 37) (h2 : 3 * x + z = 42) : x + y = 37
tactics: exact

If an assumption is exactly the goal, say so: `exact h1`.

### hint
`exact h1`

## rewrite_at: Rewriting an assumption
theorem: rewrite_at (x y : Nat) (h : 0 + x = 0 + y + 2) : x = y + 2

You can also change an assumption. `rewrite zero_add at h` rewrites inside `h`
and leaves the goal alone.

### hint
`rewrite zero_add at h` removes one of the zeros. Do it again for the other.
### hint
Now `h` is the goal: `exact h`.

## apply_first: The apply tactic
theorem: apply_first (x y : Nat) (h1 : x = 37) (h2 : x = 37 -> y = 42) : y = 42
tactics: apply

`h2` says that **if** `x = 37`, **then** `y = 42`. The goal is the "then" part.

`apply h2` works backwards from the goal: to prove `y = 42`, it is enough to
prove `x = 37`.

### hint
`apply h2` changes the goal to `x = 37`.

### done
In Proof Circuits this was the block for *modus ponens*. In the notes it is
implication elimination.

## have_first: Working forwards
theorem: have_first (a b c : Nat) (h1 : a = b -> b = c) (h2 : a = b) : a = c
tactics: have

`apply` works backwards from the goal. You can also work forwards from what you
know: `have h3 := h1 h2` gives `h2` to `h1` and names the result `h3`.

### hint
After `have h3 := h1 h2` you have `h3 : b = c`.
### hint
`rewrite h2`, then `exact h3`.

### done
Most proofs on paper are written forwards, and most are *found* backwards. You
can mix the two.

## intro_first: The intro tactic
theorem: intro_first (x : Nat) : x = 37 -> x = 37
tactics: intro

To prove "if P then Q", assume P and prove Q. `intro h` assumes the "if" part
and calls it `h`.

### hint
`intro h`, then look at what you have.

### done
This is *implication introduction*: the subproof that starts with "assume P".

## succ_inj_first: Equal successors
theorem: succ_inj_first (x : Nat) (h : x + 1 = 4) : x = 3
theorems: succ_inj

If two numbers have the same successor, they are the same number:

`succ_inj (a b : Nat) : succ(a) = succ(b) -> a = b`

It is an "if ... then", so you can `apply` it.

### hint
`apply succ_inj` changes the goal to `succ(x) = succ(3)`, displayed as
`succ(x) = 4`.
### hint
`h` says `x + 1` where the goal says `succ(x)`. You proved
`succ_eq_add_one` in Tutorial World.

## add_one_inj: Cancelling a one
theorem: add_one_inj (x y : Nat) : x + 1 = y + 1 -> x = y

Put the last two levels together.

### hint
Start with `intro h`, then `apply succ_inj`.
### hint
Now make the goal look like `h`: `rewrite succ_eq_add_one` works on each side.

## ne_first: Not equal
theorem: ne_first (x y : Nat) (h1 : x = y) (h2 : x ≠ y) : False

`x ≠ y` means `not (x = y)`, and `not P` means `P -> False`. So `h2` is an
implication, and you can use it like one.

### hint
`apply h2` leaves `x = y` to prove.

### done
Having both P and "not P" gives you `False`. In Proof Circuits this was the
*contradiction* block.

## zero_ne_one: Zero is not one
theorem: zero_ne_one : 0 ≠ 1
theorems: zero_ne_succ

How do we know that the numbers don't go round in a circle? Because `0` is not
the successor of anything:

`zero_ne_succ (a : Nat) : 0 ≠ succ(a)`

### hint
`1` is `succ(0)`, so `zero_ne_succ` says exactly this.

## succ_ne_zero: Turning it round
theorem: succ_ne_zero (a : Nat) : succ(a) ≠ 0
theorems: eq_symm

`zero_ne_succ` has the `0` on the left. Here it is on the right, so you need to
turn an equation round:

`eq_symm (a b : Nat) : a = b -> b = a`

A goal with `≠` is an implication, so it starts with `intro`.

### hint
`intro h`. The goal is now `False`, and `h : succ(a) = 0`.
### hint
`have h2 := eq_symm h` gives `h2 : 0 = succ(a)`.
### hint
`exact zero_ne_succ h2`

## two_add_two_ne_five: 2 + 2 is not 5
theorem: two_add_two_ne_five : 2 + 2 ≠ 5

Assume that they are equal, and look for something impossible.

### hint
After `intro h`, work out `2 + 2` inside `h` with `rewrite add_succ at h` and
`rewrite add_zero at h`. You get `4 = 5`.
### hint
`have h2 := succ_inj h` takes one `succ` off each side. Keep going until one
side is `0`.
### hint
When you have `0 = 1`, use `zero_ne_succ` on it.

### done
This is a *proof by contradiction* of a negative statement: assume it, derive
`False`.
