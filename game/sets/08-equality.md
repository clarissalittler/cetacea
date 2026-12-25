# equality: Equal Sets
needs: intersection, union

Two sets are equal when they have the same elements. So `A = B` means that each
is a subset of the other, and that is how you prove it.

## eq_use: Swapping equals
theorem: eq_use (A B : Set Obj) (x : Obj) (h : A = B) (hx : x ∈ A) : x ∈ B
tactics: rewrite, refl

If two sets are equal, you may put one in place of the other. `rewrite h` finds
`A` in the goal and writes `B`, and `rewrite <- h` goes the other way. To change
one of your givens instead of the goal, add its name: `rewrite h at hx`.

### hint
There is no `A` in the goal, but there is a `B`. Or change `hx`.
### hint
`rewrite h at hx`, then `exact hx`.

### done
You will use `rewrite` in nearly every level of Number Worlds.

## inter_swap: Order doesn't matter
theorem: inter_swap (A B : Set Obj) : A ∩ B = B ∩ A

To prove that two sets are equal, type `split`. You get two goals: the left side
is a subset of the right, and the right side is a subset of the left.

### hint
`split`, and then prove each ⊆ as usual.
### hint
Each half is `intro x hx`, `split`, and the two parts of `hx`.

### done
The two halves were the same proof with the letters exchanged. You could have
proved `A ∩ B ⊆ B ∩ A` once and used it twice.

## union_swap: Nor for unions
theorem: union_swap (A B : Set Obj) : A ∪ B = B ∪ A

The same for ∪.

### hint
If you like, use a level you have done: `union_flip A B x hx` is a proof of
`x ∈ B ∪ A`.

### done
Short proofs come from using what you have already proved.

## inter_regroup: Parentheses don't matter
theorem: inter_regroup (A B C : Set Obj) : (A ∩ B) ∩ C = A ∩ (B ∩ C)

Three sets now. `hx.left.right` means the right half of the left half.

### hint
After `split` and `intro x hx`, you have to `split` twice more.
### hint
In the first half, `x ∈ A` is `hx.left.left`.

### done
That is why people write `A ∩ B ∩ C` without parentheses.

## union_regroup: Nor for unions
theorem: union_regroup (A B C : Set Obj) : (A ∪ B) ∪ C = A ∪ (B ∪ C)

A case split inside a case split, in both directions.

### hint
`cases hx`. In one of the goals, what you know is a union again, so use `cases`
on that.
### hint
To show that `x` is in `A ∪ (B ∪ C)` when it is in `B`, go `right` and then
`left`.

### done
The game keeps your open goals in order. If you lose track, look at the givens:
they tell you which case you are in.

## inter_absorb: Nothing lost
theorem: inter_absorb (A B : Set Obj) (h : A ⊆ B) : A ∩ B = A

If `A` is already inside `B`, then cutting it down to `B` does nothing.

### hint
One direction is always true, and you proved it in Intersections. The other one
needs `h`.

### done
The converse is true as well: if `A ∩ B = A` then `A ⊆ B`.

## union_absorb: Nothing gained
theorem: union_absorb (A B : Set Obj) (h : A ⊆ B) : A ∪ B = B

The same idea for unions.

### hint
For the first direction, `cases hx` tells you where the element came from.

### done
So `A ⊆ B`, `A ∩ B = A` and `A ∪ B = B` are three ways to say the same thing.

## inter_over_union: Distributing ∩
theorem: inter_over_union (A B C : Set Obj) : A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C)

This is like `a * (b + c) = a * b + a * c`. You need a case split in each
direction.

### hint
In the first direction you know `hx.right : x ∈ B ∪ C`. Use `cases hx.right`.
### hint
In the second direction, start with `cases hx`. In both cases `x ∈ A`.

### done
You will prove the law for numbers in Number Worlds, and it takes an induction.

## union_over_inter: Distributing ∪
theorem: union_over_inter (A B C : Set Obj) : A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C)

For numbers this would be false: `a + b * c` is not `(a + b) * (a + c)`. For sets
it is true.

### hint
In the second direction, use `cases hx.left` first.
### hint
In the case where `x` is in `B`, you still don't know whether it is in `C`. Use
`cases hx.right` there.

### done
Sets are more symmetric than numbers. Every law about ∩ and ∪ stays true when you
exchange them.

## eq_squeeze: Squeezed
theorem: eq_squeeze (A B C : Set Obj) (h1 : A ∪ C ⊆ B ∪ C) (h2 : A ∩ C ⊆ B ∩ C) : A ⊆ B

You can't cancel the `C` in `A ∪ C ⊆ B ∪ C`, and you can't cancel it in
`A ∩ C ⊆ B ∩ C`. But if you know both, you can.

Before you type anything, try to say in words why it is true.

### hint
Take `x` in `A`. Then `x` is in `A ∪ C`, and `h1` tells you something.
### hint
`have h3 : x ∈ A ∪ C` gives you a new goal, and after that you have `h3`.
### hint
`cases h1 x h3`. If `x` is in `B`, you are finished. If it is in `C`, then `x` is
in `A ∩ C`, and `h2` helps.

### done
`have` with a statement is a way to say "first I will show that…".
