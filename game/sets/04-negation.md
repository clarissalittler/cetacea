# negation: Quantifiers and Not
needs: exists

"Nobody came" and "everybody stayed away" say the same thing. This world proves
the rules for moving a ¬ past a quantifier. All of them follow from `¬P` meaning
`P → False`, except for the last two levels, which need something more.

## not_some: Nobody has it
theorem: not_some (P : Obj → Prop) (h : ¬(∃ x : Obj, P(x))) : ∀ x : Obj, ¬P(x)

No object has the property, so each object lacks it.

### hint
`intro x hx`. The goal is now `False`.
### hint
`h` turns a proof of `∃ x : Obj, P(x)` into `False`, so `apply h`.

### done
You assumed that `x` had the property, and that was enough to break `h`.

## all_not: Everybody lacks it
theorem: all_not (P : Obj → Prop) (h : ∀ x : Obj, ¬P(x)) : ¬(∃ x : Obj, P(x))

The other direction. The goal starts with `¬`, so assume the opposite.

### hint
`intro hE`, where `hE` says that some object has the property.
### hint
`obtain w hw := hE`. What does `h` say about `w`?
### hint
`exact h w hw`

### done
Together these two levels say that `¬∃` and `∀ ¬` mean the same.

## some_not: One exception
theorem: some_not (P : Obj → Prop) (h : ∃ x : Obj, ¬P(x)) : ¬(∀ x : Obj, P(x))

One counterexample is enough to refute a ∀ statement.

### hint
Assume the ∀ with `intro hA`, and then find the object that breaks it.

### done
This is how you show that a claim about everything is wrong: you find one
exception.

## all_to_some: If anyone does
theorem: all_to_some (P : Obj → Prop) (Q : Prop) (h : ∀ x : Obj, P(x) → Q) : (∃ x : Obj, P(x)) → Q

`Q` is a plain statement here, with no `x` in it. If each object with the
property would be enough to make `Q` true, then the existence of one is enough.

### hint
`intro hE` and take it apart.

### done
"If anyone calls, I'll wake up" can be read either way, because the two readings
mean the same. The next level is the converse.

## some_to_all: If someone does
theorem: some_to_all (P : Obj → Prop) (Q : Prop) (h : (∃ x : Obj, P(x)) → Q) : ∀ x : Obj, P(x) → Q

And back again.

### hint
`intro x hx`, then `apply h`.
### hint
You need a witness, and you have one: `x`.

### done
Take `Q` to be `False` and you get `not_some` again. A ¬ is an → in disguise.

## not_all: Not everybody has it
theorem: not_all (P : Obj → Prop) (h : ¬(∀ x : Obj, P(x))) : ∃ x : Obj, ¬P(x)
tactics: by_contra

This is the difficult one. You know that not every object has the property, and
you must show that some object lacks it. But `h` doesn't hand you an object.

So argue by contradiction. `by_contra hn` assumes that the goal is false and asks
you for `False`.

### hint
`by_contra hn`, then `apply h`. Now you have to prove that every `x` has the
property.
### hint
`intro x`, and then `by_contra hx`. Now `x` is an object without the property,
and `hn` says there is none.
### hint
Finish with `apply hn`, `exists x`, `exact hx`.

### done
You proved that an exception exists without finding out which object it is. A
proof like that is called *classical*, and some logicians won't accept it.

## drinker: The drinker paradox
theorem: drinker (P : Obj → Prop) (a : Obj) : ∃ x : Obj, P(x) → ∀ y : Obj, P(y)
tactics: by_cases

In every bar that isn't empty, there is somebody such that, if *they* are
drinking, then everybody is.

It sounds wrong, but it is true. `by_cases h : ∀ y : Obj, P(y)` makes two goals:
one where everybody drinks and one where that is false.

### hint
If everybody drinks, anyone will do as the witness. Take `a`.
### hint
If not everybody drinks, then someone doesn't. An earlier level says so: `have
h2 := not_all P h`.
### hint
Take that person as the witness. "If they are drinking" is then false, so
`contradiction` finishes it.

### done
The → doesn't say that one person's drinking causes the others to drink. It only
rules out that they drink while someone else doesn't.
