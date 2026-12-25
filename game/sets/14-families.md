# families: Family Reunion
needs: big_intersection, big_union, complement

This last world has everything in it: families, complements, and both quantifiers.
The levels are longer, so it helps to work out the idea on paper before you type.

## compl_big_union: Out of all of them
theorem: compl_big_union (F : Set (Set Obj)) : (⋃F)ᶜ = ⋂{ S : Set Obj | Sᶜ ∈ F }

De Morgan's law for families. On the right is the family of all sets whose
complement is in `F`.

### hint
First direction: `intro x hx S hS`, where `hS` says that `Sᶜ ∈ F`. Suppose `x` is
not in `S`. Then it is in `Sᶜ`.
### hint
Second direction: `intro x hx hU` and `obtain S hS := hU`. You want to use `hx` on
the set `Sᶜ`.
### hint
For that you need `Sᶜᶜ ∈ F`. State it with `have h2 : Sᶜᶜ ∈ F`, and then
`rewrite compl_twice S`.

### done
Out of the big union means out of every set of the family.

## compl_big_inter: Out of at least one
theorem: compl_big_inter (F : Set (Set Obj)) : (⋂F)ᶜ = ⋃{ S : Set Obj | Sᶜ ∈ F }

The other law. Not being in all of them means being out of some set, and in the
first direction you have to find out which one.

### hint
First direction: `by_contra hn`, and then `apply hx`. Now you have to show that
`x` is in every set of `F`, and `hn` says that there is no exception.
### hint
`intro S hS`, `by_contra hS2`, `apply hn`, `exists Sᶜ`. You need `compl_twice`
again.
### hint
Second direction: `obtain S hS := hx`, `intro hI`. Then `hI hS.left` is a proof of
`x ∈ Sᶜ`.

### done
Compare `not_all` from the quantifier worlds. It is the same argument.

## common_member: A set in both
theorem: common_member (F G : Set (Set Obj)) (h1 : ∀ S : Set Obj, S ∈ F → ∃ T : Set Obj, T ∈ G ∧ S ⊆ T) (h2 : ∃ S : Set Obj, S ∈ F ∧ ∀ T : Set Obj, T ∈ G → T ⊆ S) : ∃ S : Set Obj, S ∈ F ∩ G

Each set in `F` is inside some set in `G`. And one set in `F` contains every set
in `G`. Show that the families have a set in common.

### hint
Take the special set `S` from `h2`, and use `h1` on it to get a set `T` in `G`.
### hint
Then `S ⊆ T` and `T ⊆ S`, so they are the same set.
### hint
State that with `have e : S = T`, and prove it with `split`.

### done
Once you know that two sets are equal, `rewrite` moves everything you know about
one of them to the other.

## three_families: Three families
theorem: three_families (F G H : Set (Set Obj)) (h : ∀ S : Set Obj, S ∈ F → ∃ T : Set Obj, T ∈ G ∧ S ∩ T ∈ H) : ⋃F ∩ ⋂G ⊆ ⋃H

For each set in `F` there is a partner in `G` such that the intersection of the
two is in `H`.

### hint
`x` is in some set of `F`. Find that set's partner. Is `x` in the partner?
### hint
`x` is in *all* the sets of `G`, so yes. Name the intersection of the two.

### done
The ∃ told you which sets to look at, and the ∀ worked for whichever set you got.

## union_minus_union: Only in the first
theorem: union_minus_union (F G : Set (Set Obj)) : ⋃F ∩ (⋃G)ᶜ ⊆ ⋃(F ∩ Gᶜ)

`x` is in some set of `F` and in no set of `G`. So it is in a set that is in `F`
and not in `G`.

### hint
Take the set `S` in `F` that `x` is in. Why can't `S` be in `G`?
### hint
To prove `S ∈ Gᶜ`, `intro hG` and then use `hx.right`.

### done
The converse is false. A set that is in `F` and not in `G` may still share
elements with a set in `G`.

## union_meet_union: When the converse holds
theorem: union_meet_union (F G : Set (Set Obj)) (h : ⋃(F ∩ Gᶜ) ⊆ ⋃F ∩ (⋃G)ᶜ) : ⋃F ∩ ⋃G ⊆ ⋃(F ∩ G)

Here you are given the converse of the last level. Suppose `x` is in a set of `F`
and in a set of `G`. Find one set in both families that has `x` in it.

### hint
Take the set `S` in `F` that `x` is in. Either `S` is in `G` or it isn't:
`by_cases hG : S ∈ G`.
### hint
If `S` is not in `G`, then `x ∈ ⋃(F ∩ Gᶜ)`, and `h` says that `x` is in no set of
`G`. But it is in one.
### hint
State it: `have h2 : x ∈ ⋃(F ∩ Gᶜ)`. After that, `(h h2).right hx.right` is a
proof of `False`. Give it a name with `have` and use `contradiction`.

### done
You never needed to look at the set in `G` that contains `x`. It was enough to
know that there is one.

## union_minus_inter: Differences
theorem: union_minus_inter (F G : Set (Set Obj)) : ⋃F ∩ (⋂G)ᶜ ⊆ ⋃{ S : Set Obj | ∃ A : Set Obj, A ∈ F ∧ ∃ B : Set Obj, B ∈ G ∧ S = A ∖ B }

`x` is in some set of `F`, and it is missing from some set of `G`. The family on
the right has all the differences `A ∖ B` with `A` in `F` and `B` in `G`.

### hint
Getting the set `A` is easy. To get the set `B` that `x` is missing from, use
`compl_big_inter`: rewrite `x ∈ (⋂G)ᶜ` with it.
### hint
`have h2 := hx.right` and `rewrite compl_big_inter G at h2`. Then `obtain C hC :=
h2`. The set you want is `Cᶜ`.
### hint
Now `exists A ∖ Cᶜ`. You have to show that it is in the family and that `x` is
in it.

### done
You could also have argued by contradiction from the start. Using the earlier
theorem puts the classical step where it has already been done.

## only_one: Just one element
theorem: only_one (A : Set Obj) (h : ∀ F : Set (Set Obj), ⋃F = A → A ∈ F) : ∃ x : Obj, A = {x}

The last level. `h` says that however you write `A` as the union of a family, `A`
itself is one of the sets in the family. Show that `A` has exactly one element.

The whole proof is one idea. `h` works for *every* family, so you may choose the
family. Which one would tell you something?

### hint
You want to learn that `A` is a set with one element. So use a family that has
only such sets.
### hint
Take the family of all sets `{x}` with `x` in `A`:
`{ S : Set Obj | ∃ x : Obj, x ∈ A ∧ S = {x} }`. Its union is `A`.
### hint
Start with
`have h2 : A ∈ { S : Set Obj | ∃ x : Obj, x ∈ A ∧ S = {x} }` and `apply h`. Then
prove the equation with `split`.
### hint
`y ∈ {x}` means `y = x`, so `refl` proves `x ∈ {x}`, and you can `rewrite` with
the other ones.

### done
You have finished Logic and Set Worlds. The sets here were always collections of
unknown objects. In Number Worlds the objects are the natural numbers, and there is
one new way to prove a ∀: induction.
