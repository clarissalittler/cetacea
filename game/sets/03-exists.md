# exists: There Exists
needs: forall

`∃ x : Obj, P(x)` says that at least one object has the property `P`. It doesn't
say which one, and that changes how you use it.

## some_one: Naming a witness
theorem: some_one (P : Obj → Prop) (a : Obj) (h : P(a)) : ∃ x : Obj, P(x)
tactics: exists

To prove that there is an object with some property, name one. It is called a
*witness*. `exists a` says that your witness is `a`, and what is left is to prove
that `a` does the job.

### hint
`exists a`, then look at the goal.

### done
Naming the witness is the hard part of most ∃ proofs. The rest is checking.

## some_same: One object, two jobs
theorem: some_same (R : Obj → Obj → Prop) (a : Obj) (h : R(a, a)) : (∃ x : Obj, R(x, a)) ∧ ∃ x : Obj, R(x, x)

The same fact proves both halves. When you pick the witness, you also pick which
of the `a`s become `x`.

### hint
`split`, and then `exists a` in each goal.

### done
"Something is related to `a`" and "something is related to itself" say
different things, even when the same object is the reason for both.

## some_from_all: From every to some
theorem: some_from_all (P : Obj → Prop) (a : Obj) (h : ∀ x : Obj, P(x)) : ∃ x : Obj, P(x)

If everything has the property, then something does, as long as there is at
least one object. That is why you are given an `a`.

### hint
There is only one object you can name.

### done
"Every unicorn is pink" can be true when "some unicorn is pink" is false. The
object `a` rules that out here.

## some_left: Using an ∃
theorem: some_left (P Q : Obj → Prop) (h : ∃ x : Obj, P(x) ∧ Q(x)) : ∃ x : Obj, P(x)
tactics: obtain

`h` says there is an object with both properties, but not which one. You may give
it a name: `obtain w hw := h` says "call it `w`, and let `hw` be what we know
about it".

The object `w` is somebody new. The only thing you know about it is `hw`.

### hint
`obtain w hw := h`
### hint
Then `exists w`. The half you need is `hw.left`.

### done
`cases h with w hw` does the same thing.

## some_imp: Through the machine again
theorem: some_imp (P Q : Obj → Prop) (h : ∀ x : Obj, P(x) → Q(x)) (hP : ∃ x : Obj, P(x)) : ∃ x : Obj, Q(x)

You have an ∃ to use and an ∃ to prove. Which one first?

### hint
You can't name a witness until you have an object. So use `hP` first.
### hint
`obtain w hw := hP`, then `exists w`, then `exact h w hw`.

### done
If you start with `exists`, there is nothing you could name. Take apart the ∃s
you are given before you prove the one in the goal.

## some_or: One or the other
theorem: some_or (P Q : Obj → Prop) (h : (∃ x : Obj, P(x)) ∨ ∃ x : Obj, Q(x)) : ∃ x : Obj, P(x) ∨ Q(x)

Something is a `P`, or something is a `Q`. So something is one of the two.

### hint
Start with `cases h`.
### hint
In each goal, `obtain` the object and use it as the witness.
### hint
After `exists w`, the goal is an "or". Choose `left` or `right`.

### done
With "and" in place of "or" this would be false: something is even and
something is odd, but nothing is both.

## some_swap: ∃ then ∀
theorem: some_swap (R : Obj → Obj → Prop) (h : ∃ x : Obj, ∀ y : Obj, R(x, y)) : ∀ y : Obj, ∃ x : Obj, R(x, y)

`h` says that one single object is related to everything. The goal only asks for
each `y` to have some object related to it, and that object could be a
different one each time.

### hint
Prove the ∀ with `intro y` and take `h` apart. Either order works.
### hint
The witness is the object you got from `h`, whatever `y` is.

### done
The converse is false. If everyone has a mother, it doesn't follow that someone
is everyone's mother. In a proof of the converse you would get stuck, because the
witness has to be named before `y` is known.
