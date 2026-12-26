# set_claims: Claims about Sets
needs: true_or_false

More claims to settle, now about sets of integers. If you know Logic and Set
Worlds, you have all the moves: `intro x hx` takes an element of a set.

For a counterexample, write out small sets, such as `{1, 2}` or `∅`. `decide`
tells whether a particular number is in such a set. To show that two sets are
*not* equal, suppose that they are, and find an element that one of them has
and the other does not:

    have h1 : (1 : Int) ∈ {1, 2}

(Without `: Int`, a number by itself is taken to be a natural number.) Then `rewrite h at h1`, where `h` is the equation, puts it in the wrong set.

## tf_set_union_cancel: Cancelling a union
theorem: tf_set_union_cancel : forall A B C : Set Int, A ∪ B = A ∪ C -> B = C
disproof: exists A B C : Set Int, A ∪ B = A ∪ C /\ not B = C
tactics: exact, apply, have, cases, left, right, rewrite, contradiction

With numbers, `a + b = a + c` gives `b = c`. Does a union work like that?

### hint
What if everything in `B` and `C` is in `A` already?

## tf_set_diff_union: Taking away and putting back
theorem: tf_set_diff_union : forall A B : Set Int, (A ∖ B) ∪ B = A
disproof: exists A B : Set Int, not (A ∖ B) ∪ B = A

Take `B` out of `A`, and then put it back.

### hint
Is anything in `B` that was not in `A` to begin with?
### hint
If you suppose an equation `h` that is wrong, claim something absurd such as
`have bad : (1 : Int) ∈ ∅`, and prove it with `rewrite <- h`.

## tf_set_subset_total: One inside the other
theorem: tf_set_subset_total : forall A B : Set Int, A ⊆ B \/ B ⊆ A
disproof: exists A B : Set Int, not (A ⊆ B \/ B ⊆ A)

For numbers, `a ≤ b` or `b ≤ a`. For sets?

### hint
If the claim fails for `A` and `B`, each has an element that the other does
not have.

## tf_set_inter_diff: Apart
theorem: tf_set_inter_diff : forall A B : Set Int, (A ∩ B) ∩ (A ∖ B) = ∅
disproof: exists A B : Set Int, not (A ∩ B) ∩ (A ∖ B) = ∅

What is in both of these sets?

### done
Counterexamples about sets rarely need more than two elements.
