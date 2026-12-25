# big_union: Families: In Some of Them
needs: equality, exists

`⋃F` is the set of the objects that are in *at least one* set of the family:

    x ∈ ⋃F   means   ∃ S : Set Obj, S ∈ F ∧ x ∈ S

So to prove `x ∈ ⋃F` you name a set, and to use it you `obtain` one.

## some_subset: Naming a set
theorem: some_subset (A : Set Obj) : ∃ S : Set Obj, S ⊆ A

A warm-up. The witness has to be a set this time.

### hint
There are always at least two subsets you could name: `A` and `∅`. `A` is easier.

### done
Choose the witness that makes the rest of the proof short.

## sub_big_union: Bigger than each one
theorem: sub_big_union (F : Set (Set Obj)) (A : Set Obj) (h : A ∈ F) : A ⊆ ⋃F

If `x` is in one of the sets of the family, then it is in the big union.

### hint
`intro x hx`. Then name the set that `x` is in: `exists A`.
### hint
What is left is an "and", so `split`.

### done
Compare `big_inter_sub`: the big intersection is inside every set, and the big
union contains every set.

## big_union_mono: More sets, more elements
theorem: big_union_mono (F G : Set (Set Obj)) (h : F ⊆ G) : ⋃F ⊆ ⋃G

A bigger family has a bigger union.

### hint
`intro x hx`, then `obtain S hS := hx`. Now `hS.left : S ∈ F` and
`hS.right : x ∈ S`.
### hint
The same set `S` will do as the witness.

### done
Obtain, then name what you obtained. Most proofs in this world go like that.

## big_union_pair: A family of two
theorem: big_union_pair (A B : Set Obj) : ⋃{A, B} = A ∪ B

As before, `S ∈ {A, B}` means `S = A ∨ S = B`.

### hint
In the first direction, take `hx` apart: `obtain S hS := hx`, then
`cases hS.left`.
### hint
If you have `h1 : S = A`, then `rewrite <- h1` puts `S` in place of `A` in the
goal.
### hint
In the second direction, `cases hx` tells you which set to name. To prove
`A ∈ {A, B}`, use `left` and `refl`.

### done
So `⋃` extends `∪`, just as `⋂` extends `∩`.

## big_union_union: Two families together
theorem: big_union_union (F G : Set (Set Obj)) : ⋃(F ∪ G) = ⋃F ∪ ⋃G

In some set of either family.

### hint
First direction: get the set, then ask which family it came from.
### hint
Second direction: ask which side `x` is on, then get the set.

### done
This time the union stayed a union.

## big_union_sub: What contains them all
theorem: big_union_sub (F : Set (Set Obj)) (A : Set Obj) : ⋃F ⊆ A ↔ ∀ S : Set Obj, S ∈ F → S ⊆ A

The big union is inside `A` exactly when each set is.

### hint
First direction: `intro h S hS x hx`, then `apply h`. Now name a set.
### hint
Second direction: `intro h x hx` and `obtain S hS := hx`.

### done
It is `all_to_some` and `some_to_all` from the quantifier worlds, about sets.

## inter_big_union: Distributing over a family
theorem: inter_big_union (F : Set (Set Obj)) (A : Set Obj) : A ∩ ⋃F = ⋃{ S : Set Obj | ∃ T : Set Obj, T ∈ F ∧ S = A ∩ T }

The family on the right has one set `A ∩ T` for each `T` in `F`. So this is
`A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C)` for a whole family at once.

### hint
First direction: `obtain T hT := hx.right`. The set to name is `A ∩ T`.
### hint
Then you have to show that `A ∩ T` is in the family: `exists T`. The equation
`A ∩ T = A ∩ T` is proved by `refl`.
### hint
Second direction: `obtain S hS := hx` and then `obtain T hT := hS.left`. Now
`hT.right : S = A ∩ T`. Use it to rewrite what you know about `S`: first
`have h2 := hS.right`, then `rewrite hT.right at h2`.

### done
You have distributed over a family of any size with one proof.
