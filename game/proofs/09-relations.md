# relations: Relations
needs: functions, remainders

A relation `R` on a type says of any two elements whether they are related. It
is

    Reflexive(R):      forall x, R(x, x)
    Symmetric(R):      forall x y, R(x, y) -> R(y, x)
    Transitive(R):     forall x y z, R(x, y) -> R(y, z) -> R(x, z)
    Antisymmetric(R):  forall x y, R(x, y) -> R(y, x) -> x = y

A relation with the first three is an **equivalence relation**. One that is
reflexive, antisymmetric and transitive is a **partial order**.

Several levels here are about the relation "`x + y` is even", written
`fun x y : Int => Even(x + y)`.

## rel_even_refl: Reflexive
theorem: rel_even_refl : Reflexive(fun x y : Int => Even(x + y))
tactics: show

Every integer has to be related to itself. After `intro x`, the goal says what
that means for this relation.

### hint
`x + x` is twice `x`.

## rel_even_symm: Symmetric
theorem: rel_even_symm : Symmetric(fun x y : Int => Even(x + y))

### hint
`intro x y h`, and take the number out of `h`. The same number works.

## rel_even_trans: Transitive
theorem: rel_even_trans : Transitive(fun x y : Int => Even(x + y))

You know that `x + y` and `y + z` are even, and have to show it for `x + z`.

### hint
Add the two equations. You get `x + 2 * y + z`.
### hint
If the numbers are `j` and `k`, name `j + k - y`.

### done
You have shown the three properties. The next level puts them together.

### paper
Let `x`, `y` and `z` be integers, and suppose that {{`x + y` and `y + z` are even|`x + z` is even|`x`, `y` and `z` are even}}.
Then `x + y = 2 * j` and `y + z = 2 * k` for some integers `j` and `k`.
Adding these, `x + z = 2 * j + 2 * k - 2 * y = 2 * (j + k - y)`.
So `x + z` is even, and the relation is {{transitive|symmetric|reflexive}}.

## rel_even_equiv: An equivalence relation
theorem: rel_even_equiv : Equivalence(fun x y : Int => Even(x + y))

`Equivalence(R)` means `Reflexive(R) ∧ (Symmetric(R) ∧ Transitive(R))`. You
have proved each part.

### hint
`split`, and then `exact rel_even_refl`.

## rel_class_member: An equivalence class
theorem: rel_class_member : 7 in Class(fun x y : Int => Even(x + y), 1)

The *equivalence class* of `a` is the set of everything related to `a`:
`x ∈ Class(R, a)` means `R(x, a)`.

Which integers are in the class of 1?

### hint
`show Even(7 + 1)` writes the goal out.

### done
The class of 1 holds the odd numbers, and the class of 0 the even ones. There
is no third class.

## rel_class_sub: Related elements
theorem: rel_class_sub (A : Type) (R : A -> A -> Prop) (a b : A) : Transitive(R) -> R(a, b) -> Class(R, a) ⊆ Class(R, b)

For any transitive relation: if `a` is related to `b`, everything in the class
of `a` is in the class of `b`. To show that one set is inside another, take an
element with `intro x hx`.

### hint
`hx` says `R(x, a)`, and you want `R(x, b)`. What connects them?
### hint
After `intro ht hab x hx`, `exact ht x a b hx hab` finishes it.

### done
If the relation is symmetric as well, it works both ways, and the two classes
are the same set.

## rel_le_antisymm: An order
theorem: rel_le_antisymm : Antisymmetric(fun x y : Int => x <= y)

The other kind of relation puts things in order. If `x ≤ y` and `y ≤ x`, then
`x` and `y` are the same number.

## rel_inter_trans: Two at once
theorem: rel_inter_trans (A : Type) (R S : A -> A -> Prop) : Transitive(R) -> Transitive(S) -> Transitive(fun x y : A => R(x, y) /\ S(x, y))

If `R` and `S` are transitive, so is "related by both".

### hint
Prove the two halves of the goal separately. `hR x y z` is an implication with
two assumptions, and `h.left` and `k.left` are what it needs.

## tf_rel_divides: True or false?
theorem: tf_rel_divides : Antisymmetric(fun x y : Int => Divides(x, y))
disproof: exists x y : Int, Divides(x, y) /\ (Divides(y, x) /\ not x = y)

Is "divides" an antisymmetric relation on the integers? You may have met this
question before.

## tf_rel_symm_trans: True or false?
theorem: tf_rel_symm_trans : forall R : Int -> Int -> Prop, Symmetric(R) -> Transitive(R) -> Reflexive(R)
disproof: exists R : Int -> Int -> Prop, Symmetric(R) /\ (Transitive(R) /\ not Reflexive(R))

Here is an argument: "Suppose that `x` is related to `y`. By symmetry, `y` is
related to `x`. By transitivity, `x` is related to `x`. So `R` is reflexive."

Is it right?

### hint
The argument starts with an `x` that is related to some `y`. What if there is
none?
### hint
A relation can be false for every pair: `fun x y : Int => False`.
