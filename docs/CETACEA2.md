# Cetacea 2: using the new checker

This is the short guide to the HOL-based rewrite. The language guide in
`docs/USAGE.md` still describes the surface syntax, which is unchanged
except for the items in section 9 of `docs/HOL_REWRITE_PLAN.md`.

## Tiers

A file declares its logic tier on its first line, or inherits the
default from the CLI (`--tier`) or the browser's Logic menu.

```text
logic fol        -- propositional and first-order logic, sets (default)
logic fol_nat    -- adds Nat, numerals, + * - <= <, induction, calc
logic hol        -- adds data types, functions as values, funext
```

A tier-1 file is a valid tier-3 file. Features from a higher tier are
rejected with a message naming the line to add.

## Command line

```sh
cargo run -p hol_cli -- FILE.ctea
cargo run -p hol_cli -- --tier fol_nat FILE.ctea
cargo run -p hol_cli -- --strict --json FILE.ctea
```

Flags: `--strict` (no `sorry`, no root axioms), `--deny-sorry`,
`--deny-axioms`, `--deny-classical`, `--deny-tactics simp,calc`,
`--json`, `--tier`, `--std DIR` (where `std/` imports resolve; defaults
to `lib/`), and the course flags described below. `--help` lists them
all.

Status lines are the familiar ones:

```text
accepted theorem and_comm (constructive)
incomplete theorem hw2 (constructive; uses sorry)
accepted theorem sub_self (constructive; axioms: modeq_zero_to_divides)
trusted axiom modeq_zero_to_divides
failed theorem converse_error
```

Every status is computed from kernel tags, so a proof cannot hide a
`sorry`, an axiom, or a classical step.

## Course sections: allowed tactics and theorems

A course file names the sections of a class and says, for each one,
which tactics and which library theorems students may use. The checker
then reports anything outside the section's rules at the line where it
was written:

```text
error: hw2.ctea:5: the theorem `and_comm` is not available in the section `Chapter 2: Natural deduction`
  note: a theorem you prove in this file may always be used, so you can state and prove this fact yourself first
error: hw2.ctea:17: `simp` is not available in the section `Chapter 2: Natural deduction`
  note: tactics available here: intro, exact, apply, split, trivial, assumption, show, left, right, cases, contradiction, exfalso, have
```

These are course rules, not logic. The proof is still checked by the
kernel and still shows as `accepted theorem`; the file as a whole does
not pass, and the exit status is 1.

```sh
cargo run -p hol_cli -- --course courses/proofs-checked.json --section ch02 hw2.ctea
cargo run -p hol_cli -- --course courses/proofs-checked.json --list-sections
```

`courses/proofs-checked.json` has one section per book chapter and is
the place to start; copy it and edit. A section looks like this:

```json
{
  "id": "ch04",
  "title": "Chapter 4: Quantifiers",
  "description": "Shown to students next to the editor.",
  "extends": "ch03",
  "tier": "fol",
  "allow_tactics": ["exists", "obtain"],
  "allow_theorems": ["forall_*", "exists_*", "not_exists_to_forall_not"]
}
```

- `extends` builds on another section: its allow lists are added to, so
  a later section normally only lists what it unlocks. The tier is
  inherited unless the section sets one.
- `allow_tactics`, when present anywhere in the chain, makes the list
  exhaustive: any other tactic is refused. `show_goal` and `sorry` are
  always available (`sorry` is governed by `deny_sorry`).
- `deny_tactics` refuses specific tactics and wins over an allow list.
  Use it alone for "everything except `simp`".
- `allow_theorems` restricts which **imported** theorems may be cited.
  Entries are names or `*` patterns, matched against the full name and
  against the part after an import alias, so `add_*` covers
  `nat.add_comm`. An empty list means no library at all.
  `deny_theorems` refuses specific ones.
- Theorems proved in the submitted file are always usable. Closing the
  library therefore asks students to prove what they need, which is
  usually the point.
- `deny_sorry`, `deny_axioms`, `deny_classical` work as on the command
  line. `"advisory": true` turns the tactic and theorem rules into
  warnings for practice files.

A course file is validated when it is loaded: an unknown tactic name, a
missing parent, a cycle, or an unknown tier is an error, not a rule that
silently never fires.

What counts as using a theorem is what the proof actually resolved: a
hypothesis that happens to share a library theorem's name is not a
citation, and a proof that fails halfway still reports what it used up
to that point. The JSON report lists each theorem's `tactics` and cited
`theorems`.

To calibrate a section against material you already have, ask what a
set of files uses:

```sh
python3 scripts/section_usage.py docs/book/code/ch04-solutions.ctea
```

`scripts/check_course.sh` (run in CI) checks that every chapter's
examples and solutions pass under that chapter's section, so the sample
course cannot drift from the book.

The same rules are available without a course file: `--allow-tactics`,
`--deny-tactics`, `--allow-theorems` (`none` for an empty list),
`--deny-theorems`, and `--advisory`. When a section, command-line flags,
and a manifest each supply an allow list, a citation must match an entry
in every list. For example, `and_comm` satisfies both `and_*` and
`*_comm`. This differs from extending a section, where a child adds to
its parent's list. A denial takes precedence in either case.

In the browser, click the logic name in the bottom bar. The
**Section** menu there applies a section of the bundled
course (`web2/course.js`, generated from the course file by
`scripts/build_web_course.py`). A Section rules panel shows what is
available, suggested tactics never include anything the section
forbids, and the theorem library marks entries that are out of bounds.
Share links carry the section.

## Checking many files

`cetacea2 --batch` reads requests from standard input, one JSON object
per line, and prints one report per line. A request has a `source` and may
have a `tier`, a `policy`, an `assignment` and `symbols`. It keeps the
library between requests, which makes it much faster than a run for each
file, and a request can import only library files. The graders use it.

## What the kernel did: recorded derivations

The kernel is LCF style: only its primitive rules can build a theorem,
and no proof object is kept. It can still record what it did. While a
proof is checked, each tactic's primitive rule applications are logged,
together with the step at which `classical`, `sorry`, or an axiom first
entered the proof. The log is write-only for the kernel (no rule reads
it), so it adds nothing to what must be trusted.

```sh
cargo run -p hol_cli -- --derivation FILE.ctea
```

```text
derivation of lem:
  line  13  by_cases h : P      excluded_middle, or_elim   [introduces classical]
  line  14  left                or_left (+3 equality steps)
  line  15  exact h             3 equality steps
```

The introduction and elimination rules are listed by name, because they
are the rule table the course teaches; equational bookkeeping (`sym`,
`eq_mp`, instantiation) is counted. Rules a tactic tried on the way are
included, so this shows what the tactic did, not a minimal proof. With
`--json` the same data appears under `derivations`, and the browser shows it
under **Explain** → **Kernel details** in a finished proof.

The recording also makes three diagnostics point at a line instead of
at a whole theorem:

- under `--deny-classical`, the step that applied excluded middle or
  cited a classically proved theorem;
- under `--deny-sorry`, the step that left a goal open or cited a
  theorem whose own proof is unfinished;
- in a constructive file, the step where classical reasoning entered.

## Assignments

Write the skeleton you hand out, with `sorry` bodies, then generate a
manifest:

```sh
cargo run -p hol_cli -- --make-assignment "Homework 3" hw3_skeleton.ctea > hw3.json
```

Each theorem has a readable `statement` and a machine-generated
`signature` that records its parameters and the elaborated proposition.
Renaming a parameter or a bound variable is fine. Replacing an arbitrary
type with `Nat` changes the signature even if both statements print as
`x = x`. Regenerate the manifest when you change the skeleton. Older
manifests without signatures still compare the printed statements.

The skeleton's direct imports become the `allowed_imports` list.
Mapped standard library paths use names such as `std/prelude.ctea`.
Other paths must match exactly after simplifying `.` and `..`.
An empty list now forbids all imports. If an older manifest used
`[]` to allow any import, remove the field to keep that behavior.

The default policy forbids `sorry` and root axioms. Add `--course FILE
--section ID` when generating the manifest to include that section's
rules, or edit the policy by hand. To grade a submission, run

```sh
cargo run -p hol_cli -- --assignment hw3.json --json submission.ctea
```

The JSON `assignment` object gives the status of each required theorem.
Both `assignment.complete` and the top-level `ok` are true only when
all required theorems are accepted, the imports are allowed, and the
whole file passes checking under the policy. The CLI exits successfully
under the same conditions.

The manifest also holds the skeleton's own definitions, since changing
one changes what the theorems say. Students may add definitions and
theorems of their own.

To grade a whole class, give the skeleton (or a manifest) and the folder
or .zip that the course site gives you:

```sh
python3 scripts/grade_assignment.py hw3_skeleton.ctea submissions.zip --csv grades.csv
```

`--course FILE --section ID` grades under a section's rules, and
`--details` says what became of each theorem. A file that adds an axiom,
changes a definition or imports something else gets no credit, and the
table says why.

To hand the assignment out through the browser, open the skeleton in
the web UI, and share it: the link carries the source, and if you add
the manifest as `#assignment=...` (see `scripts/`), the UI shows an
Assignment panel with each required theorem's status.

## Browser

The editor (`web2/index.html`) runs entirely in the browser. It checks
as you type, shows the goal at the cursor, marks errors inline, explains each step, searches
the library, and checks each tactic suggestion before displaying it.
For each hint request, the checker processes the preceding declarations
once and retries only the active theorem with each proposed insertion.
On a `sorry` or `admit` line the goal pane shows what that placeholder
stands for. Choosing a suggestion replaces the placeholder, leaving a
fresh `sorry` for each new subgoal. Elsewhere suggestions insert after
the selected line. Expand the count to see other goals. **Explain**
describes the current step, and can show the full proof or retell a
finished one as paragraphs of a written proof.

**Reference** opens the tactic guide and searchable theorem library.
**Share** copies a link to the file. **Save** downloads it. The logic
name in the bottom bar opens the default tier and section settings.

The **Open** menu offers examples and the book's companion files
(`web2/book.js`, generated from `docs/book/code` by
`scripts/build_web_book.py`, and checked for staleness in CI). Opening
one selects that chapter's section, and a student's work on each file
is kept separately in the browser's storage; "Start ... over" in the
same menu returns the open file to the book's version.

The editor's **Tutorial** button opens `web2/tutorial.html`, which
walks a newcomer through the editor: the screen, a first proof, reading
errors, `sorry`, the help panels, the library and the menus. Each of
its examples has a link that opens it in the editor, and
`scripts/check_tutorial.py` (run in CI) checks every example and every
quoted error against the checker.

### The games

`web2/game.html` has three games in the style of the Natural Number Game. The
player types one tactic at a time. Logic and Set Worlds has 97 levels on
quantifiers, sets and families of sets; see [SET_WORLDS.md](SET_WORLDS.md).
Number Worlds has 83 levels that build arithmetic from `0`, `succ` and the equations for `+`
and `*`; see [NUMBER_WORLDS.md](NUMBER_WORLDS.md) for how to assign, grade
and extend them. Proof Worlds has 75 levels on the proofs of the courses:
parity, divisibility, recurrences, functions and relations, with claims that
may be true or false; see [PROOF_WORLDS.md](PROOF_WORLDS.md).

### Practice problems

`web2/practice.html` has problems on the topics that are computations rather
than proofs: truth tables, Euclid's algorithm with a trace, adjacency
matrices and counting walks, minimum spanning trees by Kruskal's or Prim's
algorithm, and expected value. It makes a new problem each time, checks the
steps as well as the answer, and says where the first mistake is.

A link such as `practice.html#euclid/1234` always leads to the same problem.
Students cannot enter a problem of their own, so the page will not do their
homework. Nothing is graded or sent anywhere.

The problems and the checks are in `web2/practice-core.js`, and
`scripts/test_practice.mjs` tests them on many problems of each kind.

## Sets in symbols

Sets can be typed in words or in symbols: `inter(A, B)` or `A ∩ B`,
`union(A, B)` or `A ∪ B`, `diff(A, B)`, `A ∖ B` or `A \ B`, `compl(A)` or `Aᶜ`,
`empty(T)` or `∅`, `powerset(A)` or `𝒫(A)`, `prod(A, B)` or `A × B`,
`pair(a, b)` or `(a, b)`, `not (x in A)` or `x ∉ A`. For a family `F : Set (Set T)`,
`bigunion(F)` or `⋃F` is the union of its members and `biginter(F)` or `⋂F` is
their intersection.

The checker answers in words unless it is run with `--symbols` (in the
browser's options, `"symbols": true`).

- `split` on `A = B` leaves `A ⊆ B` and `B ⊆ A`.
- With `h : A ⊆ B` and `hx : x ∈ A`, `h x hx` proves `x ∈ B`.
- `x ∈ {a, b}` unfolds to `x = a ∨ x = b`, and `rewrite` accepts `x ∈ {a}` as
  the equation it stands for.

## Arithmetic by hand

Normally `refl` and `simp` compute, so `0 + n = n` is proved by `refl`.
With `--arithmetic-by-hand` (or `"arithmetic_by_hand": true` in a course
section or an assignment policy) they do not: `refl` compares the two
sides as written, and a proof cites the equations it uses, as in `rewrite
add_succ`. `std/numbers.ctea` states those equations the way the CS 250
notes do. `decide` still evaluates closed statements.

In this mode `rewrite` changes the first match in reading order.

```sh
cargo run -p hol_cli -- --arithmetic-by-hand FILE.ctea
```

## Countermodel feedback

When a proof fails, the new checker can search small first-order worlds.
Try **Quantifier order: a counterexample** in the browser's example menu:

```text
sort Person
theorem quantifier_swap (R : Person -> Person -> Prop)
  : (forall y : Person, exists x : Person, R(x, y))
    -> exists x : Person, forall y : Person, R(x, y) := by
  show_goal
```

A two-element world refutes this implication: for example, with
`R = {(a, b), (b, a)}`, every `y` has a witness `x`, but no single `x`
works for every `y`. The diagnostic lists domains, constant assignments,
true predicate tuples (all others are false), and total function tables.
An open-goal counterexample instead satisfies every current hypothesis
and falsifies the goal; it is labeled as a wrong proof step, not a false
original statement. Feedback appears in CLI text, JSON, and the browser.

The search supports abstract sorts, type parameters, equality, ordinary
connectives, quantifiers over objects, and uninterpreted constants,
predicates, and functions. Different sorts can have different nonempty
domains. It tries domains of one to three elements for up to three sorts,
with limits of 12 symbols, three arguments per symbol, 16 table cells,
32,768 candidate interpretations, and 250,000 evaluation steps per search.
Compilation is also bounded (512 nodes, depth 64).

This is diagnostic search, not a proof rule or a decision procedure.
No countermodel found means **unknown**, not valid. Definitions, sets,
datatypes, arithmetic, and higher-order binders are deliberately declined
by this search. Arithmetic has its own: natural numbers, integers and real
numbers (at a few fractions), with up to eight variables to choose. It
computes a variable that a hypothesis gives, as in `a = 2 * x`, and looks
inside definitions such as `Even` and `Divides`. Sets have one too:
statements about sets, families, relations and products are evaluated in
full with one, two and three objects, up to a million steps, unless the file has an axiom.
Supported declared axioms constrain candidate worlds. Any unsupported
axiom, including a polymorphic axiom, disables first-order search rather
than being ignored. In particular, the full prelude currently imports an
arithmetic axiom: use a standalone file or only the axiom-free `prop`,
`fol`, and `eq` libraries for these quantifier exercises.

## Libraries

`lib/` is the standard library: `prop`, `fol`, `eq`, `set`, `nat`,
`modular`, `fun`, `list` (polymorphic `List A`), `finite`, `card`. Import
all of them with `import ../std/prelude.ctea` from a file next to the
repo, or `import std/prelude.ctea` in the browser.

`numbers` is separate from the rest: it holds only the defining equations
of arithmetic, for proving everything else by hand, and defines `pow`,
which `a ^ n` stands for. Import it on its own.

Besides the connectives, `≠` (or `!=`), `≤`, `·` and `←` are accepted for
`not a = b`, `<=`, `*` and `<-`.

### Counting

`HasCard(S, n)` says the set `S` has exactly `n` elements: some list
without repeats holds exactly the members of `S` and has length `n`.
To prove it for a concrete set, give the list. `card` proves what
counting arguments cite:

| Theorem | Says |
|---|---|
| `card_unique` | a set has one size |
| `card_subset_le` | a subset is no larger |
| `card_union_disjoint` | sizes of sets with no common element add |
| `card_le_of_injective` | an injection cannot land in a smaller set |
| `card_of_bijection` | a bijection carries the size across |
| `pigeonhole` | a function into a strictly smaller set is not injective |
| `pigeonhole_collision` | so two different inputs share an output (classical) |

Functions here are real functions `f : A -> B` with `MapsTo(f, S, T)`,
`InjectiveOn(f, S)` and `SurjectiveOn(f, S, T)`, so these need
`logic hol`. Everything except `pigeonhole_collision` is constructive.
`examples/counting.ctea` counts two small types and applies pigeonhole
to them.

`std/count.ctea` goes further. `sumList(f, l)` adds `f(x)` over a list
(`sum_add`, `sum_const`, `sum_scale`, `sum_le`, `sum_append`), and:

| Theorem | Says |
|---|---|
| `card_prod` | `S` has `n` elements and `T` has `m`, so `prod(S, T)` has `n * m` |
| `card_fibers` | a set is counted by sorting it: add up how many elements `f` sends to each value |
| `card_insert`, `card_remove` | one element more, one element less |
| `card_diff`, `card_union` | sizes of a difference, and of a union that may overlap (classical) |
| `card_subset_exists` | a subset of a finite set has a size (classical) |

To count a concrete set, list it: `card_by_list {l := [...]}` leaves one
goal, which `decide` checks when the elements come from types with
finitely many values.

`std/choose.ctea` counts sequences and selections. It defines `a ^ n`,
`fact(n)`, `perm(n, k)`, `choose(n, k)` (by Pascal's formula) and the sum
`sumUpTo(f, n)` of `f(0)` to `f(n)`.

| Theorem | Says |
|---|---|
| `product_rule` | `n` first choices, then `m` second choices after each, make `n * m` pairs; what the second choices are may depend on the first |
| `card_sequences` | `Sequences(S, k)`, the lists of length `k` over `n` things, number `n ^ k` |
| `card_arrangements` | `Arrangements(S, k)`, those without repeats, number `perm(n, k)` |
| `card_selections` | `Selections(S, k)`, the subsets of size `k`, number `choose(n, k)` (classical) |
| `card_selections_two` | choosing `i` from one group and `j` from another (classical) |
| `card_subsets` | a set of `n` things has `2 ^ n` subsets (classical) |
| `card_distributions` | `Distributions(s + 1, n)`, the ways to share `n` like things among `s + 1` kinds, number `choose(n + s, s)` |
| `pascal`, `choose_symm`, `choose_fact`, `perm_choose` | the usual formulas, written without division |
| `binomial`, `row_sum` | the binomial theorem, and the sum of a row of Pascal's triangle |

`std/probability.ctea` is for outcomes that are equally likely.
`HasProb(S, F, a, b)` says the event `F` in the sample space `S` has
probability `a/b`; there are no fractions, so it multiplies across.
`prob_count` gives a probability from two sizes, `prob_same` reduces the
fraction, and `prob_complement`, `prob_union` and `prob_union_disjoint`
combine events. `examples/combinatorics.ctea` uses all of this.

### Integers

`std/integers.ctea` has the type `Int`, and `std/divisibility.ctea` adds
divisibility, remainders and primes. With either one imported, `+`, `-`,
`*`, `^`, `<=`, `<`, numerals and `-x` work on integers as well as on
natural numbers. The other numbers nearby say which is meant, so in
`x + 1 = -3` everything is an integer when `x` is. Where nothing says,
as in `0 < 1`, it is a `Nat`; write `0 < (1 : Int)` for the other.
`Int.of(n)` is the natural number `n` as an integer.

`arith` and `auto` work on integers too, and there a difference is a real
difference: `x - y + y = x`. Products of unknowns need a lemma, such as
`Int.mul_pos`, `Int.mul_nonneg`, `Int.mul_le_mul` or `Int.mul_eq_zero`.

`Divides(d, n)`, `Even(n)` and `Odd(n)` are `exists` statements, opened
with `obtain` and proved by naming a witness. `div(n, d)` and `mod(n, d)`
are the quotient and remainder for `0 < d`, with `0 <= mod(n, d) < d` even
when `n` is negative, and `arith` knows that. `divides_iff_mod` goes
between the two views. `Cong(d, x, y)` says that `d` divides `x - y`. `Remainders(d)` is the set of possible remainders,
and `card_remainders` counts them.

`Prime(p)` says that `1 < p` and the only positive divisors are `1` and
`p`. `prime_divisor` gives every integer above 1 a prime divisor.
`examples/integers.ctea` ends with Euclid's proof that there is always a
larger prime.

### Greatest common divisors

`std/gcd.ctea` has `gcd(a, b)` for integers, found by the Euclidean
algorithm, so `decide` works out `gcd(84, 30) = 6`.

| Name | Says |
| --- | --- |
| `gcd_step` | one line of the algorithm: `gcd(a, b) = gcd(b, mod(a, b))` when `0 < b` |
| `gcd_divides_left`, `gcd_divides_right`, `gcd_greatest` | it divides both numbers, and every common divisor divides it |
| `gcd_unique` | whatever satisfies `IsGcd(d, a, b)` is `gcd(a, b)` |
| `bezout` | `gcd(a, b)` is `a * x + b * y` for some integers `x` and `y` |
| `Coprime(a, b)`, `coprime_combination`, `coprime_divides` | no common divisor above 1 |
| `prime_divides_mul` | Euclid's lemma: a prime that divides a product divides one of the factors |

### Functions and relations

`std/function.ctea` is about functions as values, `f : A -> B`:
`OneToOne(f)`, `Onto(f)`, `Bijection(f)`, `Inverse(f, g)` and
`compose(g, f)`, which does `f` first. (`std/fun.ctea` treats a function
as a relation, and `InjectiveOn` in `std/card.ctea` is about a set.)

`std/relation.ctea` is about relations on a type, `R : A -> A -> Prop`:
`Reflexive`, `Symmetric`, `Transitive`, `Antisymmetric`, `Equivalence`,
`PartialOrder` and `TotalOrder`. `Class(R, a)` is an equivalence class
and `Classes(R)` the set of them all. `class_eq` says that related
elements have the same class, `classes_partition` that the classes
divide the type into parts that do not overlap, and
`same_part_equivalence` goes back from the parts to a relation.
`Least(R, S, a)` and `Minimal(R, S, a)` are about an order.
`examples/relations.ctea` uses all three files.

### Programs and Hoare logic

`std/hoare.ctea` has the small programming language of the CS 250 notes.
`Triple(P, c, Q)` is `{P} c {Q}`: if `P` holds before and `c` finishes,
`Q` holds after. The state is any type: `Int` for a program with one
variable, or a data type with a field for each. An assignment is the
function that makes the new state, so `x := x - 1` is
`assign(fun x : Int => x - 1)`; the rest is `skip`, `seq(c, d)`,
`ifThen(b, c, d)` and `while(b, c)`. The rules `hoare_assign`,
`hoare_seq`, `hoare_if`, `hoare_while` (with the loop invariant) and
`hoare_consequence` are theorems, proved from what running a program
means. `examples/programs.ctea` checks a loop and a swap.

### Real numbers

`std/reals.ctea` has the type `Real`, with the same symbols and also `/`.
There is no construction of the reals behind it. The file assumes the
properties a textbook lists (an ordered field where every nonempty set
with an upper bound has a least one, and that `floor` rounds down) and
proves everything else, so a theorem about real numbers is reported as
`accepted theorem t (constructive; axioms: the real numbers)`.

`arith` works on real numbers, including division by a number that is
known not to be zero: `x / 2 + x / 2 = x`. For a quotient of unknowns,
`Real.div_spec` says that `y * (x / y) = x` when `y` is not 0.
`decide` cannot compute with real numbers; use `arith` for `1 / 2 < 1`.

| Name | Meaning |
| --- | --- |
| `Real.ofInt(n)`, `Real.of(n)` | an integer or a natural number as a real number |
| `floor(x)`, `ceiling(x)` | integers; prove what they are with `floor_unique` and `ceiling_unique` |
| `Rational(x)`, `Irrational(x)` | whether `x` is a quotient of integers |
| `Real.sqrt_exists` | a nonnegative number has a square root |
| `irrational_exists` | there is a number whose square is 2, and it is irrational |
| `Real.mul_pos`, `Real.le_mul_left`, `Real.square_nonneg` | the order and products |

`examples/reals.ctea` has examples of each.

### Languages and regular expressions

In `std/language.ctea` a string over an alphabet `A` is a `List A`, so
`[a, b, b]` is abb and `[]` is the empty string, and a language is a
`Set (List A)`.

| Name | Meaning |
| --- | --- |
| `Strings(n)` | the strings of length `n` |
| `Concat(L, M)`, `Power(L, n)`, `Star(L)` | concatenation, `n` pieces, any number of pieces |
| `Regex A` | `nothing`, `lambda`, `char(a)`, `seq(r, s)`, `alt(r, s)`, `star(r)` |
| `plus(r)`, `optional(r)`, `times(r, n)` | `r+`, `r?`, `r{n}` |
| `oneOf([a, b])`, `text([a, b])` | a character class, a fixed string |
| `anyOf([r, s, t])`, `inOrder([r, s, t])` | several alternatives, several parts in a row |
| `Language(r)`, `Matches(r, w)` | the language of `r`, and `w in Language(r)` |

`decide` settles `w in Language(r)` either way for a particular string
and expression. To prove something about every string of one length, use
`rewrite -> every_string` (or `every_string_up_to`) and then `decide`;
`every_listed` does the same for the strings on a list. The laws of
concatenation and star are there as equations between languages
(`concat_assoc`, `concat_union_left`, `star_unfold`, `star_star`).
`examples/languages.ctea` shows all of this.

### Graphs

There are two versions. `graph` is the light one, where a graph is only
a relation between vertices. `multigraph` gives edges names; see
[Graphs whose edges have names](#graphs-whose-edges-have-names).

`graph` is not part of the prelude; add `import std/graph.ctea` (it
needs `logic hol`). A graph on a type `V` of vertices is a relation
`E : V -> V -> Prop`, so everything in the relations chapter applies.

| Name | Says |
|---|---|
| `Undirected(E)`, `Loopless(E)` | every edge goes both ways; no vertex has an edge to itself |
| `Walk(E, x, p, y)` | starting at `x`, the vertices of the list `p` follow edges and end at `y` |
| `Reachable(E, x, y)` | some walk leads from `x` to `y` |
| `Connected(E)` | every vertex reaches every other |
| `Subgraph(E, F)` | every edge of `E` is an edge of `F` |
| `Closed(E, S)` | no edge leaves the set `S` |
| `ProperColoring(E, c)` | the ends of every edge get different colours under `c` |

The theorems: walks join (`walk_append`) and, in an undirected graph,
reverse (`walk_reverse`); reachability is reflexive, transitive, and
symmetric in an undirected graph (`reachable_refl`, `reachable_trans`,
`reachable_symm`), so it is an equivalence relation there;
`connected_from_hub` reduces connectedness to reaching everything from
one vertex; adding edges preserves walks, reachability and
connectedness (`walk_mono`, `reachable_mono`, `connected_mono`); a
walk that starts in a closed set stays in it, which is how to prove a
vertex is *not* reachable (`not_reachable_of_closed`); and a proper
colouring forbids loops and survives removing edges
(`coloring_loopless`, `coloring_subgraph`). Everything is
constructive.

`examples/graphs.ctea` (also in the browser's example menu) defines a
six-vertex graph as a `data` type and a `def`, and uses `decide` for
every question about it that is a finite check: that it is undirected,
that a given list is a walk, that a set is closed, that a colouring is
proper.

### Graphs whose edges have names

`std/multigraph.ctea`, `std/degree.ctea` and `std/isomorphism.ctea` build
on each other (importing the last brings in all three). A graph is
`graph(V, E, f)`: a set of vertices, a set of edges, and a function that
gives each edge its two ends. Two edges may join the same vertices, and
an edge may be a loop.

| Name | Says |
|---|---|
| `verts(G)`, `edges(G)`, `ends(G, e)` | the parts of a graph |
| `IsGraph(G)` | the ends of every edge are vertices |
| `Joins(G, e, x, y)` | the edge `e` joins `x` and `y`, in either order |
| `Walk(G, x, p, y)` | `p` is a walk from `x` to `y`, written as its steps: `[(e, v), (d, w)]` takes `e` to `v`, then `d` to `w` |
| `Trail`, `Path` | a walk that repeats no edge; no vertex either |
| `Circuit(G, x, p)`, `SimpleCircuit` | a trail with an edge in it that comes back to `x` |
| `Reachable`, `Connected`, `CircuitFree`, `Tree` | as in the course |
| `Subgraph(H, G)`, `SpanningTree(T, G)`, `removeEdge(G, e)` | parts of a graph |
| `HasDegree(G, v, k)` | `k` ends of edges sit at `v`, so a loop counts twice |
| `Simple(G)`, `Complete(G)` | no loops or parallel edges; and every two vertices are joined |
| `IsIsomorphism(G, H, g, h)`, `Isomorphic(G, H)` | `g` and `h` rename the vertices and edges of `G` to those of `H` |

The main theorems:

| Theorem | Says |
|---|---|
| `walk_to_path` | a walk can be cut down to a path |
| `remove_circuit_edge` | removing an edge of a circuit leaves a connected graph connected |
| `connected_vertices_le` | a connected graph with `n` edges has at most `n + 1` vertices |
| `tree_vertices`, `connected_is_tree` | a tree with `m` vertices has `m - 1` edges, and a connected graph with so few is a tree |
| `spanning_tree_exists` | every finite connected graph has a spanning tree |
| `handshake`, `total_degree_even` | the degrees add up to twice the number of edges |
| `degree_by_list` | a degree from the list of ends at a vertex, for `decide` to check |
| `degree_counts_edges` | a degree is the number of edges at the vertex plus the number of loops |
| `tree_has_leaf` | a tree with at least two vertices has one of degree 1 |
| `complete_edges` | twice the edges of a complete graph on `n` vertices is `n * (n - 1)` |
| `iso_vertex_count`, `iso_edge_count`, `iso_degree`, `iso_connected`, `iso_circuit` | what isomorphic graphs share |

`examples/multigraphs.ctea` has a small graph with parallel edges and a
loop.

### Recurrences and strong induction

A recursive definition may use the two values before the one it defines:

```
defrec fib (n : Nat) : Nat on n
| 0 => 0
| 1 => 1
| k + 2 => fib(k) + fib(k + 1)
```

`refl` proves each line as written, and `decide` computes with it.
`0`, `1`, `k + 1` and `k + 2` can stand for `zero` and `succ(k)` in any
definition by recursion on a natural number.

`strong_induction n with ih` replaces the goal by the same goal with `ih`,
which is the statement for every `m < n`. Hypotheses about `n` become
conditions of `ih`. There is no base case to write, so the proof usually
goes on with `cases n with`. A case that takes one tactic can go on the
line of its name, as in `| zero => refl`. See `examples/recurrences.ctea`.

### `arith`

`arith` proves equations and inequalities between natural numbers that
follow from the ones in the context by adding, subtracting, scaling and
multiplying out. It takes `=`, `<=`, `<`, their negations, and `/\` and
`\/` between them, and it knows that a difference stops at zero.
`arith [h1, thm x]` gives it more facts to use. A product of two unknowns
is one more unknown to it, so it proves
`(a + b) * (a + b) = a * a + 2 * a * b + b * b` but needs help with
`a <= a * a`.

### `auto`

`auto` takes the steps a reader would call routine. It takes hypotheses
apart, substitutes equals for equals, uses each `forall` and `->` on the
facts at hand, splits cases, looks inside definitions, and calls `arith`
for goals about numbers. It never guesses an induction, its search is
bounded, and its proofs are constructive. `auto [lemma, ...]` adds
lemmas.

A course section that lists its tactics gets neither `arith` nor `auto`
until it adds them to `allow_tactics`. Where a section does arithmetic by
hand, `arith` is refused and `auto` does no arithmetic.

### Lists and long facts

`[a, b, c]` is the list with those members, and `[]` is the empty one.
`obtain x y hxy := h` takes as many names as the fact has parts, so one
line opens `exists x y, P /\ Q`.

### `decide`

`decide` closes a goal that has no unknowns by evaluating it. It
computes definitions and arithmetic, compares data constructors,
simplifies with `True` and `False`, and runs a quantifier over an
enumeration type (a `data` type whose constructors take no arguments)
through each of its values:

```text
theorem three_colors : HasCard(univ(Color), 3) := by
  unfold HasCard
  exists cons(red, cons(green, cons(blue, nil)))
  decide
```

Every step is a kernel rewrite, so the result is an ordinary
constructive proof, and `decide` adds nothing to what is trusted. When
the goal is false it says so and points at the false part:

```text
error: hw.ctea:4: theorem `t` failed: `decide` evaluated the goal, and it is false
  note: this part is false: `blue = red \/ blue = green`
  note: it fails when c = blue
```

A definition with a quantifier over all of `Nat` or `Int` cannot be run
as it stands. A library can say how to compute it with a theorem named
`decide_` and then the name of the definition. `decide_Prime` proves that
`Prime(p)` is the same as finding no divisor by trial, and because of it
`decide` proves `Prime(97)` and `not Divides(17, 222)`. For a set `S`, a
theorem named `decide_in_S` says how to compute `x in S`.

When it cannot evaluate the goal it says why: a quantifier over a type
with no fixed list of values (`Nat`, `List A`), or a variable whose
value is unknown. It does not use hypotheses.

`decide` is a tactic name like any other in a course file. The sample
course's sections do not list it, so it is refused there until a section
adds it to `allow_tactics`. To do the same job by hand, `simp` takes the
`True`/`False` lemmas from `prop` as rules:
`simp [or_false_left, or_false_right, and_true_right, not_false]`.

## Checking the corpus

```sh
scripts/check_hol.sh
```

Every `.ctea` file under `lib/`, `examples/`, `docs/cs250/code`, and
`docs/book/code` is checked; negative files must reject every theorem.
