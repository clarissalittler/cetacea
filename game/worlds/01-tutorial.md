# tutorial: Tutorial World
needs:

The tools of the game: `refl` and `rewrite`. By the end you will have proved
that 2 + 2 = 4 from the definition of addition.

## refl_first: The refl tactic
theorem: refl_first (x q : Nat) : 37 * x + q = 37 * x + q
tactics: refl

The box marked **Goal** shows what you have to prove. Here both sides of the
`=` are the same expression. The notes call this *reflexivity*: a thing is
always equal to itself.

Type `refl` in the box and press Enter.

### hint
Type `refl`, all lower case, and press Enter.

### done
`refl` only looks at how the two sides are written. It does no arithmetic, so
anything else has to be rewritten first until the sides match.

## rewrite_first: The rewrite tactic
theorem: rewrite_first (x y : Nat) (h : y = x + 7) : 2 * y = 2 * (x + 7)
tactics: rewrite

Now you are given something. Under **Given** there is an assumption named `h`,
which says `y = x + 7`.

If you know that two things are equal, you can replace one with the other.
`rewrite h` finds the left side of `h` in the goal and puts the right side in
its place.

### hint
Try `rewrite h`. Watch what happens to `y` in the goal.
### hint
Now both sides are the same, so `refl` finishes it.

### done
Most proofs in this game have that shape: rewrite until the sides match, then
`refl`.

## rewrite_back: Rewriting backwards
theorem: rewrite_back (a b c : Nat) (h : a = b + c) : 3 * (b + c) = 3 * a

An equation can be used in both directions. `rewrite <- h` looks for the
**right** side of `h` and replaces it with the left side. (Type the arrow as a
less-than sign and a minus sign.)

Try it here.

### hint
`rewrite <- h` turns `b + c` into `a`.

### done
`rewrite h` would have worked too, turning `a` into `b + c`. When you get
stuck, ask which direction makes the goal simpler.

## rewrite_chain: Two rewrites
theorem: rewrite_chain (a b c : Nat) (h1 : a = b) (h2 : b = c) : a = c

This time there are two assumptions, and you need both. This is the
*transitivity* of equality.

### hint
Start with `rewrite h1`. The goal becomes `b = c`.
### hint
Then `rewrite h2`, then `refl`.

### done
On paper you would write a = b = c and give a reason for each step. Each
`rewrite` is one of those steps.

## two_is_succ_succ: What a number is
theorem: two_is_succ_succ : 2 = succ(succ(0))

In the notes, a natural number is either `0` or `succ(n)`, the *successor* of
another natural number. That is the whole definition. The numerals are
abbreviations: `1` means `succ(0)`, `2` means `succ(1)`, and so on.

So the two sides here are already the same expression, written in two ways.

### hint
`refl` is enough.

### done
From here on you may see `succ(0)` displayed as `1`. They are the same number.

## drop_zeros: Adding zero
theorem: drop_zeros (a b c : Nat) : a + (b + 0) + (c + 0) = a + b + c
theorems: add_zero

Addition is defined by two equations. Here is the first:

`add_zero (a : Nat) : a + 0 = a`

It is now in your list of theorems. A theorem that states an equation can be
used with `rewrite`, just like an assumption. `rewrite add_zero` finds
something of the form `? + 0` and removes the `+ 0`.

### hint
`rewrite add_zero` handles one zero. There are two.
### hint
`rewrite add_zero`, `rewrite add_zero`, `refl`.

### done
If you want a particular zero, say which one: `rewrite add_zero c` only
matches `c + 0`.

## succ_eq_add_one: Successor is plus one
theorem: succ_eq_add_one (n : Nat) : succ(n) = n + 1
theorems: add_succ

Here is the second equation that defines addition:

`add_succ (a b : Nat) : a + succ(b) = succ(a + b)`

Together, `add_zero` and `add_succ` say how to add any number **on the
right**: peel off one `succ` at a time until you reach `0`.

Remember that `1` is `succ(0)`, so `n + 1` has a `succ` on the right.

### hint
`rewrite add_succ` turns `n + 1` into `succ(n + 0)`.
### hint
Then `rewrite add_zero` and `refl`.

### done
This is Exercise 9 in Module 4 of the notes. No induction was needed, only the
definition of `+`.

## two_add_two: 2 + 2 = 4
theorem: two_add_two : 2 + 2 = 4

Use the two equations for addition to work out `2 + 2`.

### hint
The `2` on the right is `succ(1)`, so `rewrite add_succ` applies.
### hint
`rewrite add_succ` again, because `1` is `succ(0)`. What is left on the right
of the `+` now?
### hint
`rewrite add_succ`, `rewrite add_succ`, `rewrite add_zero`, `refl`.

### done
You proved that from the definition of addition and nothing else. Next comes
the one idea that lets you prove things about *every* number at once.
