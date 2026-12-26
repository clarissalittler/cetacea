# Proof Worlds

Proof Worlds is the third game on `web2/game.html`. It has the proofs of the
courses themselves, about integers, functions and relations. Unlike in
[Number Worlds](NUMBER_WORLDS.md), algebra is one tactic, `arith`, so the
levels are about the shape of an argument.

| World | Levels | What it is about | Course |
| --- | --- | --- | --- |
| `even_odd` | 9 | definitions as "there is a k", naming a witness | CS 250, Module 5 |
| `divides` | 7 | divisibility | CS 250, Module 5 |
| `true_or_false` | 9 | prove a claim or find a counterexample | CS 250, Modules 5 and 6 |
| `remainders` | 5 | cases by remainder | CS 250, Module 6 |
| `impossible` | 6 | contradiction and contrapositive | CS 250, Modules 6 and 7 |
| `euclid` | 9 | Euclid's algorithm, combinations | CS 250, Module 7 |
| `recurrences` | 8 | sums, induction, strong induction | CS 250, Modules 8 and 9 |
| `functions` | 8 | one-to-one, onto, composition | CS 251 |
| `relations` | 10 | equivalence relations and classes, orders | CS 251 |
| `set_claims` | 4 | claims about sets, true or false | CS 251 |

## True or false?

Some levels give a claim and ask whether it is true. The player picks a side
and proves it: the claim, or a statement that contradicts it, usually that a
counterexample exists. They can change sides at any time, and each side keeps
its own draft. The game does not say when a player is on the wrong side. No
later level can use such a claim.

In a level file, `disproof:` after the `theorem:` line makes such a level:

```text
## tf_even_four: Two and four
theorem: tf_even_four : forall n : Int, Even(n) -> Divides(4, n)
disproof: exists n : Int, Even(n) /\ not Divides(4, n)
```

In saved files and in solutions files, a proof of the other side is a theorem
called `tf_even_four_is_false`. `build_game.py` cannot tell which side is
true. A solutions file settles that, with one side for each level.

## Written proofs

A finished level can show the player's own proof in paragraphs. This works in
all three games, and in the editor under **Explain**.

Some levels go on to **Write it on paper**: the sentences of a written proof
are there out of order, with blanks to fill in. It is practice and is not
graded. In a level file, give the sentences in order, one on each line. The
first choice in a blank is the right one:

```text
### paper
Suppose that `a` is even.
Then `a = 2 * k` for some {{integer `k`|real number `k`}}.
So `a * b = 2 * (k * b)`, which is even.
```

The player's order has to match exactly, so no two sentences should be
interchangeable. A level file is public, so write this section only where the
hints already give the whole proof.

## Grading and editing

Grading works as for the other games, with the file `proof-worlds.ctea`:

```sh
python3 scripts/grade_game.py submissions.zip --worlds even_odd,divides --csv grades.csv
```

The levels are in `game/proofs`, in the format that
[NUMBER_WORLDS.md](NUMBER_WORLDS.md#changing-the-levels) describes. Solutions
must not be committed here, and neither should levels that are homework
problems of CS 250 or CS 251.
