# powerset: Power Sets
needs: equality

Sets can be elements too. The *power set* `𝒫(A)` is the set of all subsets of
`A`. So `B ∈ 𝒫(A)` means `B ⊆ A`.

`𝒫(A)` is a set of sets, which is written `Set (Set Obj)`.

## pow_mem: A subset is an element
theorem: pow_mem (A B : Set Obj) (h : B ⊆ A) : B ∈ 𝒫(A)

The two statements mean the same, so a proof of one is a proof of the other.

### hint
`exact h`

### done
Keep ∈ and ⊆ apart. `B` is an *element* of `𝒫(A)` because it is a *subset* of
`A`.

## pow_self: The biggest one
theorem: pow_self (A : Set Obj) : A ∈ 𝒫(A)

Every set is one of its own subsets.

### hint
The goal means `A ⊆ A`. You can go on with `intro x hx`, or use an earlier level.

### done
The empty set is in there as well. If `A` has 3 elements, then `𝒫(A)` has 8.

## pow_mono: More to choose from
theorem: pow_mono (A B : Set Obj) (h : A ⊆ B) : 𝒫(A) ⊆ 𝒫(B)

Now the arbitrary element is a set. Give it a capital letter so that you
remember: `intro S hS`.

### hint
After `intro S hS`, the goal means `S ⊆ B`. So take an element of `S` with
`intro x hx`.
### hint
`x` goes from `S` to `A` by `hS`, and from `A` to `B` by `h`.

### done
With `sub_trans` it is one line after the `intro`: `exact sub_trans hS h`.

## pow_inter: Subsets of both
theorem: pow_inter (A B : Set Obj) : 𝒫(A ∩ B) = 𝒫(A) ∩ 𝒫(B)

A set fits into `A ∩ B` exactly when it fits into `A` and into `B`.

### hint
`split`, and then `intro S hS` in each half.
### hint
From `hS : S ∈ 𝒫(A ∩ B)` you can't take `hS.left`, because `S ⊆ A ∩ B` isn't an
"and". Go down to an element of `S`.
### hint
`sub_of_sub_inter` and `sub_inter` from Intersections are the two halves of this
proof.

### done
If you used those two levels, your proof talked about sets and never about their
elements.

## pow_union: Not quite the same
theorem: pow_union (A B : Set Obj) : 𝒫(A) ∪ 𝒫(B) ⊆ 𝒫(A ∪ B)

For unions only one direction is true.

### hint
`intro S hS`, `cases hS`, and then `intro x hx`.

### done
A subset of `A ∪ B` may have some elements from `A` and some from `B`. Then it is
not a subset of either one, so the other direction fails.
