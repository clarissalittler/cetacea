# algorithm: Algorithm World
needs: implication

Some proofs are so routine that a program should write them. This world is
about handing work to the computer, and knowing what you handed over.

## add_left_comm: Swapping the first two
theorem: add_left_comm (a b c : Nat) : a + (b + c) = b + (a + c)

This looks minor. Together with `add_assoc` and `add_comm` it is what a program
needs in order to sort any sum.

### hint
`rewrite <- add_assoc` moves the brackets the other way.
### hint
Then `rewrite add_comm a b` and `rewrite add_assoc`.

## shuffle_four: Sorting by hand
theorem: shuffle_four (a b c d : Nat) : a + b + (c + d) = a + c + d + b

Do one of these by hand, so that you know what it takes.

### hint
Move all the brackets to the right first: `rewrite add_assoc` three times.
### hint
Both sides start with `a`. Now move `b` along to the end, with
`rewrite add_left_comm b c d` and then `rewrite add_comm b d`.

## shuffle_eight: Sorting by machine
theorem: shuffle_eight (a b c d e f g h : Nat) : d + f + (h + (a + c)) + (g + e + b) = a + b + c + d + e + f + g + h
tactics: simp

Nobody wants to do this one by hand. `simp [...]` rewrites with a list of
equations, over and over, until none of them applies:

`simp [add_assoc, add_left_comm, add_comm]`

It moves all the brackets to the right, then sorts the terms. Since it does
that to both sides, they end up the same.

### hint
Type the whole line, brackets included. Then `refl`.

### done
`simp` found and used dozens of rewrites. Every one of them was still checked,
exactly as yours were.

## succ_inj_by_pred: Successor is injective, again
theorem: succ_inj_by_pred (a b : Nat) (h : succ(a) = succ(b)) : a = b
theorems: pred_succ
locks: succ_inj, add_one_inj, succ_inj_first

So far `succ_inj` was handed to you. Here is one way to prove it. Define the
*predecessor* of a number, which undoes `succ`:

`pred_succ (a : Nat) : pred(succ(a)) = a`

`succ_inj` is locked in this level.

### hint
Turn `a` into `pred(succ(a))`: `rewrite <- pred_succ a`.
### hint
Now `succ(a)` is in the goal, so `rewrite h` applies.
### hint
`rewrite pred_succ`, then `refl`.

### done
`succ` has an inverse, so it is injective. You will see that argument again for
functions in general.

## succ_ne_succ: Different successors
theorem: succ_ne_succ (m n : Nat) (h : m ≠ n) : succ(m) ≠ succ(n)

A small step that an algorithm needs: to check that `succ(m)` and `succ(n)`
differ, check that `m` and `n` do.

### hint
The goal is an implication: `intro g`.
### hint
`apply h` leaves `m = n`, which follows from `g` by `succ_inj`.

### done
You have proved the *contrapositive* of `succ_inj`.

## twenty_add_twenty: Deciding by computer
theorem: twenty_add_twenty : 20 + 20 = 40
tactics: decide

You could do this with 21 rewrites. Or you could notice that a question with no
variables in it is just a calculation, and hand it over: `decide` works out
both sides and compares them.

### hint
`decide`

## two_add_two_ne_five_again: Deciding that something is false
theorem: two_add_two_ne_five_again : 2 + 2 ≠ 5
locks: two_add_two_ne_five

`decide` can also show that two numbers are different, by taking a `succ` off
each side the way you did. Compare this with the proof you wrote by hand in
Implication World.

### hint
`decide`

### done
`decide` can't help with `a + b = b + a`: there are infinitely many cases to
check. For that you need induction, and that is still your job.
