# union: Unions
needs: subsets

`A ∪ B` is the set of the things that are in at least one of the two. So
`x ∈ A ∪ B` means `x ∈ A ∨ x ∈ B`: `left` or `right` to prove it, `cases` to use
it.

## union_mem: One side is enough
theorem: union_mem (A B : Set Obj) (x : Obj) (h : x ∈ B) : x ∈ A ∪ B

To be in the union, being in one of the sets is enough. Say which one.

### hint
`x` is in the second set, so `right`.

### done
If you choose the wrong side, you get a goal that may be false. The game warns
you with an example when it finds one.

## union_flip: Either way
theorem: union_flip (A B : Set Obj) (x : Obj) (h : x ∈ A ∪ B) : x ∈ B ∪ A

You don't know which set `x` came from, so be ready for both.

### hint
`cases h`, and then choose a side in each goal.

### done
The two cases never mix: each goal has its own givens.

## sub_union: Bigger than either
theorem: sub_union (A B : Set Obj) : A ⊆ A ∪ B

Every set sits inside any union it is part of.

### hint
`intro x hx`, then `left`.

### done
Compare `inter_sub` from Intersections. An intersection is smaller than its
parts, and a union is bigger.

## union_sub: Both fit
theorem: union_sub (A B C : Set Obj) (h1 : A ⊆ C) (h2 : B ⊆ C) : A ∪ B ⊆ C

Wherever the element came from, it ends up in `C`.

### hint
`intro x hx`, then `cases hx`.

### done
So `A ∪ B` is the smallest set that contains both.

## inter_sub_union: From both to either
theorem: inter_sub_union (A B : Set Obj) : A ∩ B ⊆ A ∪ B

You have an "and" to use and an "or" to prove.

### hint
Either side will work.

### done
There are two proofs of this one, and neither is better than the other.
