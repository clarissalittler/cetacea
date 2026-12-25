# big_intersection: Families: In All of Them
needs: equality, exists

A *family* is a set whose elements are sets. If `F` is a family, then `⋂F` is the
set of the objects that are in *every* set of the family:

    x ∈ ⋂F   means   ∀ S : Set Obj, S ∈ F → x ∈ S

With two sets this is the ∩ you know. A family can have any number of sets,
even infinitely many.

## big_inter_sub: Smaller than each one
theorem: big_inter_sub (F : Set (Set Obj)) (A : Set Obj) (h : A ∈ F) : ⋂F ⊆ A

`A` is one of the sets in the family. If `x` is in all of them, then it is in `A`.

### hint
`intro x hx`. Now `hx` is a machine that takes a set and a proof that the set is
in `F`.
### hint
`exact hx A h`, or shorter `exact hx h`.

### done
This is `inter_sub` for families.

## big_inter_mono: More sets, fewer elements
theorem: big_inter_mono (F G : Set (Set Obj)) (h : F ⊆ G) : ⋂G ⊆ ⋂F

`F ⊆ G` says that every set in `F` is also in `G`. Being in all the sets of the
bigger family is the stronger condition, so the ⊆ turns around.

### hint
`intro x hx`. The goal is a ∀ over sets, so go on with `intro S hS`.
### hint
You need `x ∈ S`. `hx` gives you that once you know `S ∈ G`.

### done
The more conditions you set, the fewer objects meet them all.

## big_inter_pair: A family of two
theorem: big_inter_pair (A B : Set Obj) : ⋂{A, B} = A ∩ B

`{A, B}` is the family with just these two sets. `S ∈ {A, B}` means
`S = A ∨ S = B`.

### hint
In the first direction, you need `A ∈ {A, B}`. That is an "or", so `left`, and
then the goal is `A = A`, which `refl` proves.
### hint
In the second direction, `intro x hx S hS` and then `cases hS`.
### hint
If `h1 : S = A`, then `rewrite h1` puts `A` in place of `S` in the goal.

### done
So `⋂` really does extend `∩`.

## big_inter_union: Two families together
theorem: big_inter_union (F G : Set (Set Obj)) : ⋂(F ∪ G) = ⋂F ∩ ⋂G

In every set of either family means in every set of the first and in every set of
the second.

### hint
First direction: `intro x hx`, `split`, and then `intro S hS` in each goal.
### hint
`apply hx` leaves you with `S ∈ F ∪ G`.
### hint
Second direction: `intro x hx S hS`, and then `cases hS`.

### done
Notice that the union of the families became an intersection.

## sub_big_inter: What fits inside
theorem: sub_big_inter (F : Set (Set Obj)) (A : Set Obj) : A ⊆ ⋂F ↔ ∀ S : Set Obj, S ∈ F → A ⊆ S

`A` is inside the intersection exactly when it is inside each set.

### hint
`split`, because the goal is a `↔`. Each direction is a →, so start with
`intro h`.
### hint
In both directions, keep using `intro` until the goal is `x ∈ S`.

### done
Both sides say the same thing about each `x` in `A` and each `S` in `F`. They only
take them in a different order.

## big_inter_shift: Adding A to each
theorem: big_inter_shift (F G : Set (Set Obj)) (A : Set Obj) (h : ∀ S : Set Obj, S ∈ F → A ∪ S ∈ G) : ⋂G ⊆ A ∪ ⋂F
tactics: by_cases

For each set `S` in `F`, the larger set `A ∪ S` is in `G`. Show that whatever is
in all of `G` is in `A`, or in all of `F`.

`by_cases hA : x ∈ A` makes two goals: one where `x ∈ A` is true and one where it
is false.

### hint
`intro x hx`, then `by_cases hA : x ∈ A`. The first goal is easy.
### hint
If `x` is not in `A`, go `right` and take a set `S` in `F` with `intro S hS`.
### hint
`have h2 := hx (h S hS)` tells you that `x ∈ A ∪ S`. One of the two cases is
impossible.

### done
You can't choose between `left` and `right` before you know whether `x` is in
`A`. That is what `by_cases` is for.
