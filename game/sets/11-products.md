# products: Pairs and Products
needs: equality

`(a, b)` is the *ordered pair* of `a` and `b`. The *product* `A × B` is the set of
all pairs whose first part is in `A` and whose second part is in `B`.

## pair_swap: Turning a pair around
theorem: pair_swap (A B : Set Obj) (a b : Obj) (h : (a, b) ∈ A × B) : (b, a) ∈ B × A

`(a, b) ∈ A × B` means `a ∈ A ∧ b ∈ B`, so this is another "and".

### hint
`split`, and look at each goal.

### done
Order matters in a pair: `(a, b)` need not be in `B × A`.

## prod_grow: Both parts
theorem: prod_grow (A B C D : Set Obj) (h1 : A ⊆ C) (h2 : B ⊆ D) : A × B ⊆ C × D

An arbitrary element of `A × B` is a pair, but it comes to you with a single
name: `intro p hp`. Its two parts are written `fst(p)` and `snd(p)`. So
`p ∈ A × B` means `fst(p) ∈ A ∧ snd(p) ∈ B`.

### hint
`intro p hp`, then `split`.
### hint
`hp.left` is a proof of `fst(p) ∈ A`, so `h1 fst(p) hp.left` proves the first half.

### done
On paper you would write "Let `(a, b) ∈ A × B`" and name the two parts right
away.

## prod_over_inter: Distributing ×
theorem: prod_over_inter (A B C : Set Obj) : A × (B ∩ C) = (A × B) ∩ (A × C)

Every membership here is an "and" of "and"s.

### hint
In the first direction, `hp.right` is a proof of `snd(p) ∈ B ∩ C`.
### hint
`p ∈ (A × B) ∩ (A × C)` needs `split` three times in all.

### done
The part `fst(p) ∈ A` was needed twice in one direction, and came up twice in the
other.

## prod_over_union: And over ∪
theorem: prod_over_union (A B C : Set Obj) : A × (B ∪ C) = (A × B) ∪ (A × C)

The same law for unions.

### hint
In the first direction, use `cases hp.right`.

### done
If you count elements, this is `a * (b + c) = a * b + a * c`, at least when `B` and
`C` have nothing in common.

## prod_empty: Nothing to pair with
theorem: prod_empty (A : Set Obj) : A × ∅ = ∅

To make a pair you need a second part, and there isn't one.

### hint
From `hp : p ∈ A × ∅` you get `hp.right : snd(p) ∈ ∅`, which is impossible.
### hint
In the second direction, `hp` itself is impossible.

### done
Compare `a * 0 = 0`, which is the first of the two equations that define
multiplication in Number Worlds.
