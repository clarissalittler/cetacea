# intersection: Intersections
needs: subsets

`A ∩ B` is the set of the things that are in both. So `x ∈ A ∩ B` means
`x ∈ A ∧ x ∈ B`, and you work with it as you do with any "and": `split` to prove
it, `.left` and `.right` to use it.

## inter_left: In both, so in the first
theorem: inter_left (A B : Set Obj) (x : Obj) (h : x ∈ A ∩ B) : x ∈ A

`h` says that `x` is in both sets.

### hint
`exact h.left`

### done
There is no separate rule for ∩ to remember, because it is an "and".

## inter_flip: The other way round
theorem: inter_flip (A B : Set Obj) (x : Obj) (h : x ∈ A ∩ B) : x ∈ B ∩ A

Now the goal is an intersection too.

### hint
`split` gives you the two halves of the goal.

### done
Take apart, put together again.

## inter_sub: Smaller than either
theorem: inter_sub (A B : Set Obj) : A ∩ B ⊆ A

The goal is a ⊆, so you know the first line.

### hint
`intro x hx`

### done
You may use `inter_sub` later, and `inter_left` too. Anything you have proved is
in the list of theorems.

## sub_inter: Inside both
theorem: sub_inter (A B C : Set Obj) (h1 : C ⊆ A) (h2 : C ⊆ B) : C ⊆ A ∩ B

If `C` fits inside `A` and inside `B`, it fits in the part they share.

### hint
`intro x hx`, then `split`.

### done
So `A ∩ B` is the largest set that fits inside both.

## sub_of_sub_inter: One of the two
theorem: sub_of_sub_inter (A B C : Set Obj) (h : C ⊆ A ∩ B) : C ⊆ A

`h.left` will not work here, because `h` is not an "and". It says something about
*every* element of `C`. Get an element first.

### hint
`intro x hx`. Then `h x hx` is a proof of `x ∈ A ∩ B`.
### hint
`exact (h x hx).left`

### done
A ⊆ is a promise about elements. You always need an element to use it on.

## inter_mono: Pushing one half
theorem: inter_mono (A B C : Set Obj) (h : A ⊆ B) : A ∩ C ⊆ B ∩ C

Only the `A` half has to move. The `C` half stays where it is.

### hint
After `intro x hx` and `split`, you need `x ∈ B`. You have `hx.left : x ∈ A`.

### done
Intersecting both sides with the same set keeps a ⊆ true.
