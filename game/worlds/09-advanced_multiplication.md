# advanced_multiplication: Advanced Multiplication World
needs: multiplication, inequality

Two facts about multiplication that algebra leans on: if a product is zero then
one of its factors is zero, and you can cancel a factor that isn't zero.

## mul_le_mul_right: Multiplying an inequality
theorem: mul_le_mul_right (a b t : Nat) (h : a <= b) : a * t <= b * t

If `b` is `a` plus something, what is `b * t`?

### hint
Unpack `h`: `rewrite le_def at h`, then `obtain c hc := h`.
### hint
`b * t` is `(a + c) * t`. So how much bigger is it than `a * t`?
### hint
After `exists c * t`, rewrite with `hc`. What is left is `add_mul`.

## mul_left_ne_zero: No zero factor
theorem: mul_left_ne_zero (a b : Nat) (h : a * b ≠ 0) : b ≠ 0

If a product isn't zero, its second factor isn't either.

Remember that `b ≠ 0` means `b = 0 -> False`. So assume that `b` is `0`, and
use `h` to get `False`.

### hint
`intro hb`, and then `apply h`. Now you have to prove `a * b = 0`.

### done
You proved "if `b = 0` then `a * b = 0`", and used it backwards. That is the
*contrapositive*.

## eq_succ_of_ne_zero: Not zero means a successor
theorem: eq_succ_of_ne_zero (a : Nat) (ha : a ≠ 0) : exists n : Nat, a = succ(n)

Every number is `0` or a successor, and `cases a` gives you one goal for each.

### hint
In the first case `ha` says `0 ≠ 0`, which is impossible: `contradiction`.
### hint
In the second case, name the number: `exists k`.

### done
An assumption like `a ≠ 0` says what `a` is *not*. This turns it into something
to compute with, and you will use it for most of this world.

## one_le_of_ne_zero: Not zero means at least one
theorem: one_le_of_ne_zero (a : Nat) (ha : a ≠ 0) : 1 <= a

### hint
`have h := eq_succ_of_ne_zero ha`, and then `obtain n hn := h`.
### hint
If `a` is `succ(n)`, what do you add to `1` to get `a`?
### hint
After `exists n` and `rewrite hn` you need `succ(n) = 1 + n`, which is
`succ_eq_add_one` and then `add_comm`.

## le_mul_right: A product is at least its factor
theorem: le_mul_right (a b : Nat) (h : a * b ≠ 0) : a <= a * b

Plan before you type. `b` isn't zero, so `1 <= b`. Multiply both sides by `a`.

### hint
You have a theorem for each step of the plan: `mul_left_ne_zero`,
`one_le_of_ne_zero` and `mul_le_mul_right`. Use `have` for each one.
### hint
The last one needs its numbers spelled out: if `h1 : 1 <= b`, then
`have h2 := mul_le_mul_right 1 b a h1`.
### hint
That says `1 * a <= b * a`. Tidy it with `rewrite one_mul at h2` and
`rewrite mul_comm at h2`.

## mul_right_eq_one: When a product is one
theorem: mul_right_eq_one (x y : Nat) (h : x * y = 1) : x = 1

You want to use `le_mul_right`, but it needs `x * y ≠ 0`, and you don't have
that yet. You can ask for it:

`have h2 : x * y ≠ 0`

This gives you two goals. First prove the new fact, and then carry on with `h2`
in hand.

### hint
For the first goal, `rewrite h`. Then you need `1 ≠ 0`, and `1` is `succ(0)`:
`exact succ_ne_zero 0`.
### hint
`have h3 := le_mul_right h2` and `rewrite h at h3` give `x <= 1`. Unpack that
as `1 = x + c`.
### hint
Now `cases x`. If `x` is `0`, then `zero_mul` turns `h` into `0 = 1`, and
`have f := zero_ne_one h` is `False`. Finish with `contradiction`.
### hint
If `x` is `succ(k)`, then `1 = succ(k) + c`. Use `succ_add` and `succ_inj` on
it, turn it around with `eq_symm`, and you have `k + c = 0`. That is
`add_right_eq_zero`.

## mul_ne_zero: Two factors that aren't zero
theorem: mul_ne_zero (a b : Nat) (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0

### hint
Both `a` and `b` are successors. Get them with `eq_succ_of_ne_zero`.
### hint
Rewrite the goal until the left side starts with `succ`: `mul_succ`, and then
`add_succ`.
### hint
`exact succ_ne_zero`

## mul_eq_zero: When a product is zero
theorem: mul_eq_zero (a b : Nat) (h : a * b = 0) : a = 0 \/ b = 0

This is why you can solve an equation by factoring it.

### hint
`cases a`, and in the second case `cases b`. That makes three goals. In two of
them one of the numbers is `0`, so choose that side with `left` or `right`.
### hint
When both are successors, `rewrite mul_succ at h` and `rewrite add_succ at h`
make the left side of `h` a successor.
### hint
Now `h` says that a successor is `0`. Use `succ_ne_zero` to get
`False`: `have f := succ_ne_zero (...) h`, with the number inside
the `succ` in the brackets. Then `contradiction`.

### done
This is false in some other number systems. On a clock with 6 hours, 2 times 3
is 0.

## mul_left_cancel: Cancelling a factor
theorem: mul_left_cancel (a b c : Nat) (ha : a ≠ 0) (h : a * b = a * c) : b = c

This needs induction on `b`, but plain `induction b` will not do. Think about
the succ case. You would know that

`a * k = a * c` implies `k = c`

for the one number `c` in the theorem. But what you can show is `a * k = a * m`,
where `c` is `succ(m)`. The induction hypothesis is about the wrong number.

The cure is to prove more: that the statement for `b` holds for *every* `c` at
once. Then the induction hypothesis is about every `c` too, and you can use it
on `m`. Write it like this:

`induction b generalizing c`

In the succ case, `ih` now starts with `∀ c`.

### hint
Zero case: `h` says `a * 0 = a * c`. Get `a * c = 0` out of it and use
`mul_eq_zero`. Then `cases`: one possibility contradicts `ha`, and the other is
what you want.
### hint
Succ case: do `cases c`. If `c` is `0`, then `a * succ(k) = 0`, and `mul_eq_zero`
works again.
### hint
If `c` is `succ(m)`, `rewrite mul_succ at h` twice gives
`a * k + a = a * m + a`. Take the `a` off with `add_right_cancel`.
### hint
That leaves `h2 : a * k = a * m`, and now `have h3 := ih m h2` uses the
induction hypothesis on `m`.

### done
When an induction gets stuck because its hypothesis is about the wrong number,
try to prove something stronger. It sounds like more work, but you also get a
stronger hypothesis to work with.

## mul_right_eq_self: Only one leaves a number alone
theorem: mul_right_eq_self (a b : Nat) (ha : a ≠ 0) (h : a * b = a) : b = 1

No induction this time. If the right side of `h` were a product with `a` too,
you could cancel.

### hint
`a` is `a * 1`. So this is `mul_left_cancel` with `1` in place of `c`.
### hint
`apply mul_left_cancel a b 1 ha` leaves you to prove `a * b = a * 1`.

### done
That finishes multiplication. You now have the facts that people mean when they
say "divide both sides by `a`", without ever having defined division.
