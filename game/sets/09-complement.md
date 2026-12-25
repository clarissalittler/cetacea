# complement: What Is Left Out
needs: equality, negation

`Aᶜ` is everything that is *not* in `A`, and `A ∖ B` is what is in `A` but not in
`B`. The empty set `∅` has nothing in it. All three are about "not", so expect a
lot of `intro` and `False`.

To type a symbol, press its button under the box, or write the word:
`compl(A)`, `A \ B`, `empty(Obj)`.

## diff_sub: Taking away
theorem: diff_sub (A B : Set Obj) : A ∖ B ⊆ A

`x ∈ A ∖ B` means `x ∈ A ∧ x ∉ B`.

### hint
It is an "and", so `hx.left` is a proof of `x ∈ A`.

### done
And `hx.right` would be a proof of `x ∉ B`, which means `x ∈ B → False`.

## empty_sub: Nothing at all
theorem: empty_sub (A : Set Obj) : ∅ ⊆ A

`x ∈ ∅` means `False`. If somebody hands you an element of the empty set, then
something is wrong, and you may conclude anything.

### hint
`intro x hx`, and then `contradiction`.

### done
The empty set is a subset of every set, because there is no element that could be
an exception.

## no_overlap: Inside and outside
theorem: no_overlap (A : Set Obj) : A ∩ Aᶜ ⊆ ∅

`x ∈ Aᶜ` means `x ∉ A`, or `x ∈ A → False`. Nothing is both in `A` and out of it.

### hint
`hx.right` is a machine that turns `x ∈ A` into `False`.
### hint
`exact hx.right hx.left`

### done
To say that a set is empty, it is enough to say that it is a subset of `∅`. The
other direction is the level before this one.

## not_sub: One stray element
theorem: not_sub (A B : Set Obj) (x : Obj) (h1 : x ∈ A) (h2 : x ∉ B) : ¬(A ⊆ B)

One element of `A` that is missing from `B` is enough to show that `A` isn't a
subset of `B`.

### hint
Assume the opposite: `intro h`.
### hint
`h x h1` is a proof of `x ∈ B`.

### done
It is `some_not` again: one exception refutes a ∀.

## disjoint_sub: Sharing nothing
theorem: disjoint_sub (A B : Set Obj) (h : A ∩ B = ∅) : A ⊆ Bᶜ

If `A` and `B` have nothing in common, then all of `A` lies outside `B`.

### hint
`intro x hA hB`. A goal `x ∈ Bᶜ` is an → to `False`, so you can `intro` once more.
### hint
Now `x` is in `A ∩ B`. State that with `have h2 : x ∈ A ∩ B`.
### hint
`rewrite h at h2`, and then `h2` is impossible.

### done
Sets with nothing in common are called *disjoint*.

## diff_union: Taking away two sets
theorem: diff_union (A B C : Set Obj) : A ∖ (B ∪ C) = (A ∖ B) ∩ (A ∖ C)

Taking away a union takes away each part.

### hint
In the first direction, the goals like `x ∉ B` start with `intro hB`. Then use
`hx.right`, which refutes `x ∈ B ∪ C`.
### hint
In the second direction, to show `x ∉ B ∪ C`, `intro hBC` and then `cases hBC`.

### done
Look at where the ∪ became a ∩. The next level shows the same thing with
complements.

## compl_union: De Morgan for ∪
theorem: compl_union (A B : Set Obj) : (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ

Not in either means out of both.

### hint
In the first direction, after `intro x hx` and `split`, type `intro hA`. Then
`apply hx`.
### hint
In the second direction, `intro x hx hAB` and then `cases hAB`.

### done
This is De Morgan's law, written with sets instead of statements.

## compl_inter: De Morgan for ∩
theorem: compl_inter (A B : Set Obj) : (A ∩ B)ᶜ = Aᶜ ∪ Bᶜ

Not in both means out of at least one. In the first direction you have to say
which one, and nothing tells you.

### hint
Ask whether `x` is in `A`: `by_cases hA : x ∈ A`.
### hint
If `x` is in `A`, then it can't be in `B`, so go `right`. If it isn't in `A`, go
`left`.

### done
Of the four halves of De Morgan's laws, only this one needs classical logic.

## compl_twice: There and back
theorem: compl_twice (A : Set Obj) : Aᶜᶜ = A

What is left out of what is left out?

### hint
For `Aᶜᶜ ⊆ A`, you know `hx : x ∈ Aᶜᶜ` and want `x ∈ A`. Try `by_contra hn`.
### hint
For the other direction, `intro x hx hn`. Then `hn` refutes `hx`.

### done
Taking the complement twice changes nothing, so a statement about sets can always
be turned into one about their complements.
