# functions: Functions
needs: true_or_false

A function `f` from `A` to `B` is

    OneToOne(f):  forall x y : A, f(x) = f(y) -> x = y
    Onto(f):      forall y : B, exists x : A, f(x) = y

*One-to-one* says that different inputs never share an output. *Onto* says
that every element of `B` is an output.

Here a function is written with its rule: `fun x : Int => x + 7` is the
function that adds 7.

## fn_shift_one_to_one: Never the same output
theorem: fn_shift_one_to_one : OneToOne(fun x : Int => x + 7)

`OneToOne` starts with "for every `x` and `y`", so start with `intro x y h`.
Then `h` says that the two outputs are equal.

### hint
From `x + 7 = y + 7` you get `x = y`. That is algebra.

## fn_shift_onto: Every output
theorem: fn_shift_onto : Onto(fun x : Int => x + 7)

Now `intro y` gives you an output, and you have to say which input it comes
from.

### hint
Solve `x + 7 = y` for `x`.

### done
To show that a function is onto, solve for `x`. To show that it is one-to-one,
suppose that two outputs are equal.

## fn_line_not_onto: Some outputs are missing
theorem: fn_line_not_onto : not Onto(fun x : Int => 5 * x + 2)

To show that a function is *not* onto, find something that is never an output.
Suppose that the function is onto, and use that for your number.

### hint
The outputs are 2, 7, 12, 17, and so on. Is 0 one of them?
### hint
`intro h`, then `obtain x hx := h 0`.

## fn_square_not_one_to_one: Two inputs, one output
theorem: fn_square_not_one_to_one : not OneToOne(fun x : Int => x * x)
tactics: have, apply, exact

If the function were one-to-one, two inputs with the same square would be
equal. Which two inputs show that it is not?

### hint
`have bad := h 1 (-1)`.
### hint
What `bad` says is an implication. Its first part is true and `decide` can
prove it, and its second part is false.

## fn_compose_one_to_one: One after the other
theorem: fn_compose_one_to_one (A B C : Type) (f : A -> B) (g : B -> C) : OneToOne(f) -> OneToOne(g) -> OneToOne(compose(g, f))

`compose(g, f)` does `f` first and then `g`, so `compose(g, f)(x)` is
`g(f(x))`. These functions could be anything, so there is no algebra: use what
you know about `f` and `g`.

### hint
After `intro hf hg` and `intro x y h`, you have to show `x = y`. `apply hf`
says that it is enough to show `f(x) = f(y)`.
### hint
Now `apply hg`, and `exact h`.

### done
You worked from the outside in: `g` is one-to-one, so the inputs of `g` agree;
`f` is one-to-one, so the inputs of `f` agree.

### paper
Suppose that `f` and `g` are one-to-one, and that `g(f(x)) = g(f(y))`.
Since {{`g`|`f`|the composition}} is one-to-one, `f(x) = f(y)`.
Since {{`f`|`g`|the composition}} is one-to-one, `x = y`.
So the composition is one-to-one.

## fn_compose_onto: Reaching everything
theorem: fn_compose_onto (A B C : Type) (f : A -> B) (g : B -> C) : Onto(f) -> Onto(g) -> Onto(compose(g, f))
tactics: show, rewrite

You are given a `z` in `C`. Go back to `B` first, and from there to `A`.

### hint
`obtain y hy := hg z`, and then `obtain x hx := hf y`.
### hint
After `exists x`, `show g(f(x)) = z` writes the goal without `compose`. Then
rewrite.

## fn_inverse_one_to_one: Undoing a function
theorem: fn_inverse_one_to_one (A B : Type) (f : A -> B) (g : B -> A) : (forall x : A, g(f(x)) = x) -> OneToOne(f)

If some `g` undoes `f`, then `f` is one-to-one: two inputs with the same
output would come back as the same thing.

### hint
You know `g(f(x)) = x` and `g(f(y)) = y`, and also `f(x) = f(y)`.
### hint
`rewrite <- h x` turns `x` into `g(f(x))`.

## tf_fn_one_to_one_onto: True or false?
theorem: tf_fn_one_to_one_onto : forall f : Int -> Int, OneToOne(f) -> Onto(f)
disproof: exists f : Int -> Int, OneToOne(f) /\ not Onto(f)

On a finite set, a function to itself that is one-to-one is also onto. Does
that hold for the integers?

To name a function, write it out, as in `exists fun x : Int => x + 1`.
