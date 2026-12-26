# true_or_false: True or False?
needs: divides

Until now, everything you were asked to prove was true. In these levels you
get a *claim*, and it is up to you to find out whether it holds.

- If it is true, prove it.
- If it is false, prove that instead. Usually that means a *counterexample*:
  numbers that fit what the claim supposes, but not what it concludes.

Try small numbers first. Zero, one and negative numbers catch a lot of false
claims.

## tf_even_sum: Even sums
theorem: tf_even_sum : forall a b : Int, Even(a + b) -> Even(a)
disproof: exists a b : Int, Even(a + b) /\ not Even(a)
tactics: split, decide

If a sum is even, does its first part have to be even?

Pick a side. If you say the claim is false, you have to name an `a` and a `b`:
`exists 4` names the first one, and another `exists` names the second. Then
`split` makes two goals out of the `∧`.

`decide` settles a statement about particular numbers by working it out, such
as `Even(6)` or `¬ Even(3)`.

### hint
Find numbers whose sum is even. Then find some more.
### hint
Two odd numbers have an even sum. You proved that.

### done
One counterexample is enough. "Every" is a strong claim, and it takes only one
exception to make it false.

## tf_divides_four: Four and two
theorem: tf_divides_four : forall n : Int, Divides(4, n) -> Even(n)
disproof: exists n : Int, Divides(4, n) /\ not Even(n)

Is every multiple of 4 even?

## tf_even_four: Two and four
theorem: tf_even_four : forall n : Int, Even(n) -> Divides(4, n)
disproof: exists n : Int, Even(n) /\ not Divides(4, n)

This is the last claim turned around. A statement and its *converse* can have
different answers.

## tf_opposite: For every there is
theorem: tf_opposite : forall a : Int, exists b : Int, a + b = 0
disproof: exists a : Int, forall b : Int, not a + b = 0

The order of the words matters: for every `a`, there is some `b`. The `b` may
be different for different `a`.

### hint
What would you add to 5 to get 0? To -3?

## tf_opposite_swapped: There is for every
theorem: tf_opposite_swapped : exists b : Int, forall a : Int, a + b = 0
disproof: forall b : Int, exists a : Int, not a + b = 0

The same words in another order: now one `b` has to work for every `a`.

If you say it is false, you are given a `b` and have to find an `a` that it
fails for.

### hint
Suppose someone claims that `b = 7` works. Which `a` proves them wrong? Now do
it for every `b`.
### hint
`a = 1 - b` never works, because then `a + b = 1`.

### done
"For every `a` there is a `b`" lets `b` depend on `a`. "There is a `b` for
every `a`" does not.

## tf_equal_squares: Equal squares
theorem: tf_equal_squares : forall a b : Int, a * a = b * b -> a = b
disproof: exists a b : Int, a * a = b * b /\ not a = b

If two numbers have the same square, are they equal?

## tf_divide_each_other: Dividing each other
theorem: tf_divide_each_other : forall a b : Int, Divides(a, b) -> Divides(b, a) -> a = b
disproof: exists a b : Int, Divides(a, b) /\ (Divides(b, a) /\ not a = b)

Suppose that `a` divides `b` and that `b` divides `a`. Do they have to be
equal?

## tf_smallest: A smallest integer
theorem: tf_smallest : exists b : Int, forall a : Int, b <= a
disproof: forall b : Int, exists a : Int, a < b

## tf_three_odds: Three odd numbers
theorem: tf_three_odds : forall a b c : Int, Odd(a) -> Odd(b) -> Odd(c) -> Odd(a + b + c)
disproof: exists a b c : Int, Odd(a) /\ (Odd(b) /\ (Odd(c) /\ not Odd(a + b + c)))

### done
If you tried a few numbers and the claim held each time, that was a reason to
look for a proof. It was not a proof.
