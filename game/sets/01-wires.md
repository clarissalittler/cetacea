# wires: From Wires to Words
needs:

In Proof Circuits you drew a proof by connecting blocks. In this game you type
the same proofs, one step at a time. Each step is called a *tactic*, and each
one does the job of a block you already know.

You always work backwards from the goal. A tactic either finishes the goal or
replaces it with something simpler to prove.

## wire_exact: A wire from given to goal
theorem: wire_exact (P : Prop) (h : P) : P
tactics: exact

Under **Given** there is an assumption `P`, and its name is `h`. The box marked
**Goal** shows what you have to prove, which is also `P`.

In a circuit you would draw one wire. Here you type `exact h`, which says "`h`
is exactly the goal".

### hint
Type `exact h` in the box and press Enter.

### done
Every assumption has a name, and you use an assumption by saying its name. The
name `h` is short for *hypothesis*.

## wire_apply: The → machine
theorem: wire_apply (P Q : Prop) (h : P → Q) (hP : P) : Q

`h : P → Q` is a machine that turns a proof of `P` into a proof of `Q`. To run
it, write the input after its name: `h hP`.

So `h hP` is a proof of `Q`, and that is the goal.

### hint
`exact h hP`

### done
This is the block with inputs `P → Q` and `P` and output `Q`. Writing `h hP`
connects both wires at once.

## wire_backwards: Asking what is left
theorem: wire_backwards (P Q R : Prop) (h1 : P → Q) (h2 : Q → R) (hP : P) : R
tactics: apply

Now there are two machines in a row. You can write the whole thing at once, or
you can work backwards.

`apply h2` says "I will get `R` out of `h2`". The goal becomes what `h2` still
needs, which is `Q`.

### hint
Start with `apply h2`.
### hint
Then `apply h1`, and then `exact hP`.

### done
`exact h2 (h1 hP)` does it in one line. The parentheses say that `h1 hP` is the
input of `h2`.

## wire_forwards: Naming a new fact
theorem: wire_forwards (P Q R : Prop) (h1 : P → Q) (h2 : Q → R) (hP : P) : R
tactics: have

The same statement again, but this time forwards, in the order a written proof
would go.

`have hQ := h1 hP` works out a new fact from the ones you have, and gives it the
name `hQ`. You can choose any name you like.

### hint
`have hQ := h1 hP` adds `hQ : Q` to the givens.
### hint
Then `exact h2 hQ`.

### done
Use `have` whenever you would write "so we know that…" on paper.

## wire_intro: Borrowing an assumption
theorem: wire_intro (P Q : Prop) (h : P → Q) (R : Prop) (hR : Q → R) : P → R
tactics: intro

To prove `P → R`, you assume `P` and then prove `R`. In a circuit, the
→ intro block lends you the assumption. Here you type `intro hP`: it moves `P`
to the givens under the name `hP`, and the goal becomes `R`.

### hint
`intro hP`
### hint
Now it is the same puzzle as the last level.

### done
On paper this is "Assume P." The name after `intro` is up to you.

## wire_split: Proving an "and"
theorem: wire_split (P Q : Prop) (h : P ∧ Q) : Q ∧ P
tactics: split

Two new things.

To prove `Q ∧ P`, type `split`. You get two goals, one for each half, and you
prove them one after the other.

To use `h : P ∧ Q`, write `h.left` for the proof of `P` and `h.right` for the
proof of `Q`.

### hint
After `split`, the first goal is `Q`. Which half of `h` is that?
### hint
`split`, `exact h.right`, `exact h.left`

### done
`split` also works on `↔`, where the two halves are the two directions.

## wire_or: Proving an "or"
theorem: wire_or (P Q R : Prop) (h : P) : Q ∨ (P ∨ R)
tactics: left, right

To prove an "or" you choose a side. `left` says you will prove the left side,
and `right` says you will prove the right one.

Choose well. If you pick a side that can't be proved, the game will tell you
when it notices, and you can press **Undo**.

### hint
`P` is inside the right-hand side, so start with `right`.

### done
If you want to see the warning, press **Start over** and type `left`.

## wire_cases: Using an "or"
theorem: wire_cases (P Q : Prop) (h : P ∨ Q) : Q ∨ P
tactics: cases

If you are given `P ∨ Q`, you don't know which one is true, so you have to be
ready for both. `cases h` gives you two goals: in one of them you know `P`, and
in the other you know `Q`.

### hint
`cases h`, and look at what is given in each goal.
### hint
In the first goal you know `P`, so you want `right`. In the second you want
`left`.

### done
This is the ∨ block with two branches that have to reach the same statement.

## wire_not: Proving a "not"
theorem: wire_not (P Q : Prop) (h : P → Q) (hQ : ¬Q) : ¬P

`¬P` means `P → False`: if `P` were true, something impossible would follow. So
you prove `¬P` the way you prove any `→`, starting with `intro hP`. Then the
goal is `False`.

You use `hQ : ¬Q` as a machine too. Give it a proof of `Q` and it returns
`False`.

### hint
`intro hP`
### hint
`apply hQ` leaves you with `Q` to prove.
### hint
Or in one step: `exact hQ (h hP)`.

### done
In a circuit this was the block that collides a statement with its negation.

## wire_contradiction: Out of an impossible case
theorem: wire_contradiction (P Q : Prop) (h : P ∨ Q) (hP : ¬P) : Q
tactics: contradiction

Sometimes one of the cases can't happen. If what you are given includes both a
statement and its negation, `contradiction` finishes the goal, whatever the goal
is.

### hint
`cases h`. In the first goal you know both `P` and `¬P`.

### done
You now have a tactic for every block of Proof Circuits. Next come statements
about *every* object, and about *some* object.
