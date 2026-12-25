# forall: For All
needs: wires

From here on there are objects to talk about. `a : Obj` means that `a` is an
object, `P(a)` means that `a` has the property `P`, and `R(a, b)` means that `a`
and `b` are related by `R`. We never say what the objects are, so whatever you
prove is true of anything at all.

## all_one: Using a ∀
theorem: all_one (P : Obj → Prop) (a : Obj) (h : ∀ x : Obj, P(x)) : P(a)

`h` says that *every* object has the property `P`. Give `h` an object and it
tells you about that object: `h a` is a proof of `P(a)`.

It is the same way of writing as for `→`. A `→` takes a proof as its input, and a
`∀` takes an object.

### hint
`exact h a`

### done
Every object, so in particular `a`.

## all_imp_one: Every P is a Q
theorem: all_imp_one (P Q : Obj → Prop) (a : Obj) (h : ∀ x : Obj, P(x) → Q(x)) (ha : P(a)) : Q(a)

Most useful ∀ statements have an `→` inside. "All whales are mammals" says: for
every `x`, *if* `x` is a whale *then* `x` is a mammal.

Give `h` the object first and then the proof: `h a ha`.

### hint
`h a` is a proof of `P(a) → Q(a)`.
### hint
`exact h a ha`

### done
You may leave the object out and write `h ha`. The proof `ha` is about `a`, so
Cetacea can tell which object you mean. `apply h` works too.

## all_twice: Two at once
theorem: all_twice (R : Obj → Obj → Prop) (a b : Obj) (h : ∀ x y : Obj, R(x, y)) : R(a, b) ∧ R(b, a)

`∀ x y : Obj` is short for one ∀ after another, so `h` takes two objects. Order
matters: the first one goes in for `x`.

### hint
Start with `split`, because the goal is an "and".
### hint
`exact h a b`, then `exact h b a`.

### done
You used the same assumption twice with different objects. That is always
allowed.

## all_intro: Proving a ∀
theorem: all_intro (P : Obj → Prop) : ∀ x : Obj, P(x) → P(x)

To prove something about every object, take *one* object and assume nothing about
it. `intro x` does that. It is the "Let x be arbitrary" of a written proof.

After that the goal is an `→`, and you know what to do with those.

### hint
`intro x` and then `intro hx`.

### done
You can put both on one line: `intro x hx`.

## all_left: Half of it
theorem: all_left (P Q : Obj → Prop) (h : ∀ x : Obj, P(x) ∧ Q(x)) : ∀ x : Obj, P(x)

If everything is both, then everything is the first one.

### hint
`intro x`. Now what does `h` say about this `x`?
### hint
`h x` is a proof of `P(x) ∧ Q(x)`, so `(h x).left` is a proof of `P(x)`.

### done
Since you assumed nothing about `x`, it works for all of them.

## all_imp_all: Through the machine
theorem: all_imp_all (P Q : Obj → Prop) (h : ∀ x : Obj, P(x) → Q(x)) (hP : ∀ x : Obj, P(x)) : ∀ x : Obj, Q(x)

Two ∀ statements to use, and one to prove.

### hint
Prove the ∀ first, with `intro x`. You need an object before you can use `h`
and `hP`.
### hint
`exact h x (hP x)`

### done
Prove the ∀ in the goal first, then use the ones you are given. That order nearly
always works, because the `intro` gives you the object to use them on.

## all_swap: Changing the order
theorem: all_swap (R : Obj → Obj → Prop) (h : ∀ x y : Obj, R(x, y)) : ∀ y x : Obj, R(x, y)

Two ∀s next to each other can be swapped. Watch the names here: the goal takes
`y` first.

### hint
`intro y x`
### hint
`exact h x y`

### done
Two neighbors of the same kind can always trade places. In the next world you
will see what happens with a ∀ next to an ∃.
