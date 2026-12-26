# Number Worlds

Number Worlds (`web2/game.html`) is a proof game in the style of the
[Natural Number Game](https://github.com/leanprover-community/NNG4) (NNG).
It runs in the browser with Cetacea as its checker. It needs no account
and no server. The same page has [Proof Worlds](PROOF_WORLDS.md) and [Logic and Set Worlds](SET_WORLDS.md), which
comes before it.

| World | Levels | What it is about | Nearest NNG world |
| --- | --- | --- | --- |
| `tutorial` | 8 | `refl`, `rewrite`, 2 + 2 = 4 | Tutorial |
| `addition` | 5 | induction; associativity and commutativity of `+` | Addition |
| `multiplication` | 9 | the same for `*`, and distributivity | Multiplication |
| `implication` | 11 | `exact`, `apply`, `intro`, `have`; 0 ≠ 1 | Implication |
| `advanced_addition` | 6 | cancellation, sums that are 0 | Advanced Addition |
| `algorithm` | 7 | `simp` with chosen equations, `decide` | Algorithm |
| `power` | 9 | laws of exponents | Power |
| `inequality` | 9 | `≤` as an existential; `cases`, `obtain` | LessOrEqual |
| `advanced_multiplication` | 10 | products that are 0 or 1, cancelling a factor; induction with a stronger hypothesis | Advanced Multiplication |
| `parity` | 9 | even, odd and divides, by unfolding definitions | none |

The level texts are written for this game. The order of the worlds and
many of the theorems follow the NNG, which is under the Apache 2.0
license.

## How it differs from the NNG

- Definitions and names follow the CS 250 notes. `+` and `*` recurse on
  the second argument, and `succ` is written `succ(n)`.
- `induction n` and `cases h` write out their cases, so a finished proof
  reads like the proofs in the notes. A finished level can also show the
  proof as paragraphs of a written proof.
- When a step makes a goal false, the game says so and gives numbers that
  show it. The search is limited, so silence is not a promise.
- Finished proofs download as a file that can be graded again (below).
- Parity World is new, and some NNG levels were left out or replaced.

Progress is kept in the browser's storage. "Save proofs" downloads it, and
"Open proofs" loads such a file on another computer.

## Trying it locally

```sh
cargo build -p hol_wasm --target wasm32-unknown-unknown --release
python3 -m http.server 8000
```

Then open <http://localhost:8000/web2/game.html#numbers>. A link can go straight to
a level: `game.html#zero_add`.

## Grading

Students use "Save proofs" and hand in `number-worlds.ctea`. Put the files
in a folder, or use the .zip that the course site gives you:

```sh
python3 scripts/grade_game.py submissions.zip --worlds tutorial,addition --csv grades.csv
```

This prints one line per file and writes a table with the number of levels
finished in each world. `--details` says why a proof was rejected.

The grader checks every proof again under the rules of its level. It takes
the statement from `game/worlds`, not from the student's file, so a changed
statement, an added axiom, a `sorry` or a tactic from a later level earns
nothing. It cannot tell who wrote a proof. The name in the file is whatever
was typed, and short proofs of the same theorem are often identical.

A proof may cite an earlier level that was skipped, and still counts.

## Changing the levels

The levels are the Markdown files in `game/worlds`. After editing one, run

```sh
python3 scripts/build_game.py
```

which has the checker read every statement and writes `web2/game-data.js`.
CI fails if that file is out of date.

A file starts with `# id: Title`, the worlds it `needs:`, and an
introduction. Then, for each level:

```text
## level_id: Title
theorem: level_id (a b : Nat) : a + b = b + a
tactics: induction          (tactics unlocked here)
theorems: add_zero          (from lib/numbers.ctea, unlocked here)
locks: add_right_comm       (a theorem not allowed on this level)

What the player reads.

### hint
One hint. Repeat the heading for more.

### done
Shown when the level is finished.
```

Two more things a level can have, a `disproof:` and a `### paper` section, are
described in [PROOF_WORLDS.md](PROOF_WORLDS.md).

A level may use everything unlocked before it and in the worlds its world
builds on. The level id is the theorem's name. Saved progress and submitted
files are keyed by it, so do not rename a level while a class is playing.

To check that every level can still be done with what it allows, keep a file
of solutions and run `scripts/build_game.py --solutions FILE`. In that file
each `@level_id` line is followed by the lines of a proof. **Do not commit
it:** this repository is public.

## Tests

`scripts/test_game.mjs` tests the rules of play against the browser checker,
`scripts/test_grade_game.py` tests the grader, and
`crates/hol_session/tests/by_hand.rs` tests the checker's
[by-hand mode](CETACEA2.md#arithmetic-by-hand).
