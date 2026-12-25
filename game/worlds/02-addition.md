# addition: Addition World
needs: tutorial

Induction, and the facts about addition that everyone knows but nobody has
proved to you.

## zero_add: Zero on the left
theorem: zero_add (n : Nat) : 0 + n = n
tactics: induction

You know that `n + 0 = n`, because it is part of the definition. But `0 + n`
has the zero on the *other* side, and neither equation for `+` applies to it:
we can't see whether `n` is `0` or a `succ`.

`induction n` splits the proof into those two cases:

- **zero**: prove the statement for `0`.
- **succ k**: prove it for `succ(k)`, given the *induction hypothesis* `ih`,
  which says that it already holds for `k`.

### hint
In the zero case, the goal is `0 + 0 = 0`. You have an equation for `+ 0`.
### hint
In the succ case, use `rewrite add_succ` to move the `succ` outside. Then look
at `ih`.
### hint
`rewrite ih` uses the induction hypothesis. Then `refl`.

### done
This is the first induction proof in Module 4 of the notes. The two cases of
the proof are the two ways to build a natural number.

## succ_add: Successor on the left
theorem: succ_add (a b : Nat) : succ(a) + b = succ(a + b)

`add_succ` moves a `succ` out from the right of a `+`. This does the same for
the left.

You have two variables, so you have to choose which one to do induction on.
Addition is defined by looking at the number on the **right**.

### hint
Do induction on `b`. The equations for `+` look at the right side, so they will
apply in both cases.
### hint
In the zero case `rewrite add_zero` twice. In the succ case, `rewrite add_succ`
twice.
### hint
After the two `rewrite add_succ` steps, `rewrite ih` makes the sides match.

### done
Choosing the variable that the definition recurses on is a good habit. Try the
other one some time to see where it gets stuck.

## add_comm: Addition is commutative
theorem: add_comm (a b : Nat) : a + b = b + a

This is the one from the first page: the order doesn't matter.

You now have equations for `0` and `succ` on both sides of a `+`:
`add_zero`, `zero_add`, `add_succ` and `succ_add`.

### hint
`induction b`. In the zero case you need `add_zero` for one side and
`zero_add` for the other.
### hint
In the succ case, `rewrite add_succ`, then `rewrite succ_add`. Now `ih` fits.

### done
`add_comm` can be applied to anything, so `rewrite add_comm` changes the first
sum it finds. To pick a different one, name the numbers: `rewrite add_comm b c`
turns `b + c` into `c + b`.

## add_assoc: Addition is associative
theorem: add_assoc (a b c : Nat) : a + b + c = a + (b + c)

`a + b + c` means `(a + b) + c`. This level says you may move the brackets.

### hint
Do induction on `c`, the number furthest to the right.
### hint
In the succ case, `rewrite add_succ` until no `+ succ(k)` is left. You need it
three times.

### done
With `add_comm` and `add_assoc` you can put any sum in any order.

## add_right_comm: Swapping the last two
theorem: add_right_comm (a b c : Nat) : a + b + c = a + c + b

You could do this by induction, but you don't have to. You have already done
the hard work.

### hint
Use `rewrite add_assoc` to get `b + c` inside brackets.
### hint
`rewrite add_comm b c` swaps the two inside the brackets.
### hint
`rewrite add_assoc` once more, this time for the right-hand side.

### done
No induction. Theorems you have proved are tools for the next one, the way
functions you have written are.
