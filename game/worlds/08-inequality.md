# inequality: Inequality World
needs: advanced_addition

What `<=` means, and the proof that it is an *order*: reflexive, transitive and
antisymmetric.

## le_refl: Reflexive
theorem: le_refl (x : Nat) : x <= x
theorems: le_def
tactics: exists

`a <= b` means that you can add something to `a` and get `b`:

`le_def (a b : Nat) : a <= b <-> exists c : Nat, b = a + c`

`rewrite le_def` replaces a `<=` with its meaning. To prove that something
exists, produce it: `exists 0` says "take c to be 0", and leaves you to prove
that it works.

### hint
`rewrite le_def`, then ask yourself what you add to `x` to get `x`.
### hint
`exists 0`, and then it is a fact about addition.

### done
This is *existential introduction* from Module 4: a witness, and a proof that
it works.

## zero_le: Zero is the smallest
theorem: zero_le (x : Nat) : 0 <= x

### hint
What do you add to `0` to get `x`?
### hint
`rewrite le_def`, `exists x`, `rewrite zero_add`, `refl`

## le_succ_self: One more is bigger
theorem: le_succ_self (x : Nat) : x <= succ(x)

### hint
What do you add to `x` to get `succ(x)`?
### hint
After `exists 1`, you need `succ_eq_add_one`.

## le_trans: Transitive
theorem: le_trans (x y z : Nat) (hxy : x <= y) (hyz : y <= z) : x <= z
tactics: obtain

This time you are *given* two inequalities. After `rewrite le_def at hxy`, the
assumption says that some number exists. `obtain a ha := hxy` takes that number
out, calls it `a`, and calls the fact about it `ha`.

### hint
Unpack both assumptions: `rewrite le_def at hxy`, `obtain a ha := hxy`, and the
same for `hyz` with `b` and `hb`.
### hint
`x` plus `a` is `y`, and `y` plus `b` is `z`. So what do you add to `x` to get
`z`?
### hint
`rewrite le_def`, `exists a + b`, `rewrite hb`, `rewrite ha`. What is left is
`add_assoc`.

### done
This is *existential elimination*: name the thing you know exists, and use only
what you were told about it.

## le_zero: Nothing is below zero
theorem: le_zero (x : Nat) (hx : x <= 0) : x = 0

### hint
Unpack `hx`. You get `0 = x + c`, which is the wrong way round for
`add_right_eq_zero`.
### hint
`have h2 := eq_symm hc`, then `exact add_right_eq_zero h2`

## le_antisymm: Antisymmetric
theorem: le_antisymm (x y : Nat) (hxy : x <= y) (hyx : y <= x) : x = y

If each is at most the other, they are equal.

### hint
Unpack both, as `y = x + a` and `x = y + b`. If you can show that `a` is `0`,
you are done.
### hint
`rewrite ha at hb` puts them together: `x = x + a + b`. With `add_assoc` and
`eq_symm` that fits `add_right_eq_self`, so `a + b = 0`.
### hint
Once you have `h : a + b = 0`, `have h0 := add_right_eq_zero h` gives `a = 0`.
Rewrite `ha` with it.

### done
Reflexive, antisymmetric and transitive: `<=` is a *partial order*.

## or_symm_first: Either way round
theorem: or_symm_first (x y : Nat) (h : x = 37 \/ y = 42) : y = 42 \/ x = 37
tactics: left, right

To prove "P or Q", choose one: `left` or `right`. To *use* an "or", consider
both possibilities: `cases h` gives you one goal for each.

### hint
`cases h`. In the first case you know `x = 37`, which is the right-hand side of
the goal.

## le_total: Any two can be compared
theorem: le_total (x y : Nat) : x <= y \/ y <= x

A longer one. Do induction on `y`, and then use `cases` on the induction
hypothesis.

### hint
Zero case: `right`, and then `zero_le`.
### hint
Succ case, when `x <= k`: go `left`. You have `x <= k` and `k <= succ(k)`, and
you proved `le_trans`.
### hint
Succ case, when `k <= x`: unpack it as `x = k + c`, and then do `cases c`. If
`c` is `0` then `x` is `k`, so `x <= succ(k)`: go `left`. If `c` is `succ(m)`,
go `right` with witness `m`.
### hint
In that last part you need `k + succ(m) = succ(k) + m`: `rewrite add_succ` and
`rewrite succ_add`.

### done
So `<=` is a *total order*. That makes sorting possible.

## le_of_succ_le_succ: Taking one off each side
theorem: le_of_succ_le_succ (x y : Nat) (h : succ(x) <= succ(y)) : x <= y

### hint
Unpack `h`, and use the same number as the witness.
### hint
You have `succ(y) = succ(x) + c`. `rewrite succ_add` at it, and then
`succ_inj`.
