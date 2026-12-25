# Logic and Set Worlds

Logic and Set Worlds is the first of the two games on `web2/game.html`. It
starts from the wire-diagram circuit games, moves their proofs into typed
tactics, and ends where [Number Worlds](NUMBER_WORLDS.md) begins. The buttons
at the top of the page switch between the two games. Each keeps its own
progress and saves its own file.

| World | Levels | What it is about |
| --- | --- | --- |
| `wires` | 10 | a tactic for each block of Proof Circuits |
| `forall` | 7 | using and proving ∀ |
| `exists` | 7 | witnesses, `obtain`, ∃∀ against ∀∃ |
| `negation` | 7 | moving ¬ past a quantifier, the drinker paradox |
| `subsets` | 5 | ⊆ as a ∀ and an → |
| `intersection` | 6 | ∩ as "and" |
| `union` | 5 | ∪ as "or" |
| `equality` | 10 | two inclusions, `rewrite`, distributive laws |
| `complement` | 9 | ∖, ᶜ, ∅, De Morgan |
| `powerset` | 5 | 𝒫 |
| `products` | 5 | ordered pairs and × |
| `big_intersection` | 6 | ⋂ of a family |
| `big_union` | 7 | ⋃ of a family |
| `families` | 8 | both, with complements |

Every theorem of Quantifier Circuits and Set Circuits has a level here.

The worlds from `subsets` on cover the ground of the
[Set Theory Game](https://github.com/djvelleman/STG4) by Daniel J. Velleman,
and many of the theorems about families come from it. That game is under the
GPL. No text or code was taken from it: the explanations, hints and the
checker's definitions are written for this one.

## Differences from the Set Theory Game

- `x ∈ A ∩ B` can be used as an "and" directly. There are no theorems such as
  `mem_inter_iff` to rewrite with first.
- `split` proves an equation between sets by two inclusions.
- A hypothesis `h : A ⊆ B` is a ∀, so it takes the element first: `h x hx`.
  *Proofs, Checked* teaches it the same way.
- When a step leads to a false goal, the game shows a small example, such as
  "1 is the only object; A = ∅; B = {1}; x = 1". It searches worlds with up to
  three objects, so silence is not a promise.
- That `A ⊆ B` gives `Bᶜ ⊆ Aᶜ`, and the level built on it, are left out. They
  and three related statements are homework in CS 251, so please don't add
  them: `A ∪ C ⊆ B ∪ C` from `A ⊆ B`, `(A ∖ B) ∩ (A ∖ C) = ∅` from
  `B ∪ C ⊆ A`, and `A ∩ Bᶜ = ∅` from `A ⊆ B`.

## Grading and editing

Grading works as for Number Worlds, with the file `set-worlds.ctea`:

```sh
python3 scripts/grade_game.py submissions.zip --worlds forall,exists,negation --csv grades.csv
```

The levels are in `game/sets`, in the format that
[NUMBER_WORLDS.md](NUMBER_WORLDS.md#changing-the-levels) describes, and
`scripts/build_game.py` writes them to `web2/sets-data.js`. Solutions must not
be committed here.

`crates/hol_session/tests/sets.rs` tests what the checker knows about sets.
