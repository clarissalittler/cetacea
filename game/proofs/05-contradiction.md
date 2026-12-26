# impossible: Proof by Contradiction
needs: remainders

To prove that something is *not* so, suppose that it is, and look for a
contradiction. In Cetacea, `¬ P` means `P → False`, so `intro h` supposes `P`
and leaves you to prove `False`.

## int_not_both: Not both
theorem: int_not_both (n : Int) : not (Even(n) /\ Odd(n))
tactics: contradiction, exfalso, split

You proved that every integer is even or odd. Now show that none is both.

After `intro h`, use `h.left` and `h.right` for the two halves, or take them
apart with `obtain he ho := h`.

### hint
You will get `n = 2 * j` and `n = 2 * k + 1`. Can both be true?
### hint
No: `arith` sees that these two equations contradict each other.

### done
`2 * j = 2 * k + 1` would make 1 a multiple of 2.

### paper
Suppose, for a contradiction, that {{`n` is both even and odd|`n` is neither even nor odd|`n` is even}}.
Then `n = 2 * j` and `n = 2 * k + 1` for some integers `j` and `k`.
So `2 * j = 2 * k + 1`, which gives `2 * (j - k) = 1`.
But 1 is not a multiple of 2, which is a contradiction.
So no integer is both even and odd.

## int_no_largest: No largest integer
theorem: int_no_largest : not (exists m : Int, forall n : Int, n <= m)

If there were a largest integer `m`, every integer would be at most `m`.
Which one is not?

When you know that something holds for every `n`, you can use it for the one
you want: `have h2 := h (m + 1)`.

### hint
Suppose that `m` is the largest, and look at `m + 1`.

## int_no_solution: An equation without solutions
theorem: int_no_solution : not (exists x y : Int, 4 * x + 6 * y = 9)

No integers `x` and `y` solve this equation. What do you know about the left
side that is not true of the right side?

### hint
The left side is even.
### hint
Take out `x` and `y`, and `arith` does the rest.

## int_even_of_square: Backwards from the square
theorem: int_even_of_square (n : Int) : Even(n * n) -> Even(n)

If a square is even, so is the number. Going straight at this does not work:
from `n * n = 2 * k` you cannot take a square root.

Look at the two cases for `n` instead. In one of them there is nothing to do.
In the other, `n * n` would be odd, and you have shown that a number cannot be
both.

### hint
`cases int_even_or_odd {n := n}`.
### hint
In the odd case, type `exfalso`: the goal becomes `False`. Then
`apply int_not_both {n := n * n}`, and `split` that into its two halves.

### done
Together with a little more work, this fact shows that the square root of 2 is
irrational.

## int_odd_factors: Odd products
theorem: int_odd_factors (a b : Int) : Odd(a * b) -> Odd(a)

The same shape: the direct way is blocked, so look at the cases.

### done
You proved "if `a * b` is odd then `a` is odd" by showing that an even `a`
makes `a * b` even. That is the *contrapositive*.

## int_no_square_two_more: No square of this kind
theorem: int_no_square_two_more (n k : Int) : not n * n = 3 * k + 2

You showed that a square leaves the remainder 0 or 1 when you divide by 3. Use
that here.

### hint
`obtain j hj := int_square_mod_three {n := n}`, and then `cases hj`.
