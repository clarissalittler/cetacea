# subsets: Subsets
needs: forall

A set is a collection of objects, and `x ∈ A` says that `x` is one of them. In
this game `A : Set Obj` means that `A` is a set of objects.

Everything about sets comes down to the question "is `x` in it?". That turns each
statement about sets into a statement with ∀, → and ∧, which you already know how
to prove.

## sub_use: Moving up
theorem: sub_use (A B : Set Obj) (x : Obj) (h : A ⊆ B) (hx : x ∈ A) : x ∈ B

`A ⊆ B` means `∀ x : Obj, x ∈ A → x ∈ B`: everything in `A` is also in `B`.

So `h` is a machine with two inputs, as in For All. Tell it which element you
mean, and then give it the proof that this element is in `A`. It returns a proof
that the same element is in `B`.

### hint
`exact h x hx`

### done
You could also write `apply h` and then `exact hx`.

## sub_two: Twice
theorem: sub_two (A B C : Set Obj) (x : Obj) (h1 : A ⊆ B) (h2 : B ⊆ C) (hx : x ∈ A) : x ∈ C

Follow the element from `A` to `B` to `C`.

### hint
`have hB := h1 x hx` is one step.

### done
In one line it is `exact h2 x (h1 x hx)`.

## sub_refl: A set inside itself
theorem: sub_refl (A : Set Obj) : A ⊆ A

Now you have to *prove* a ⊆. It is a ∀ and an →, so take an arbitrary element of
the left side and show that it is in the right side: `intro x hx`.

### hint
`intro x hx`, and look at what is given.

### done
Almost every proof about subsets starts with that line. On paper it is "Let
`x ∈ A`."

## sub_trans: A chain of subsets
theorem: sub_trans (A B C : Set Obj) (h1 : A ⊆ B) (h2 : B ⊆ C) : A ⊆ C

Take an element of `A` and follow it.

### hint
`intro x hx` first. Then it is the second level of this world again.

### done
From now on you can use `sub_trans` in your own proofs. It is in the list of
theorems. You give it two proofs, as in `sub_trans h1 h2`.

## sub_builder: Sets given by a property
theorem: sub_builder (P Q : Obj → Prop) (h : ∀ x : Obj, P(x) → Q(x)) : { x : Obj | P(x) } ⊆ { x : Obj | Q(x) }

`{ x : Obj | P(x) }` is the set of all objects with the property `P`. So being in
it means having the property, and a proof of one is a proof of the other.

### hint
`intro x hx`. Then `hx` is as good as a proof of `P(x)`.
### hint
`exact h x hx`

### done
"All whales are mammals" and "the set of whales is a subset of the set of mammals"
are the same statement.
