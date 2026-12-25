// Examples offered by the load menu. Each is a complete file.

export const EXAMPLES = [
  {
    name: "Getting started: conjunction",
    source: `-- Worked example
theorem and_comm (P Q : Prop) : P /\\ Q -> Q /\\ P := by
  intro h
  split
  exact h.right
  exact h.left

-- Your turn. Replace sorry with a proof.
theorem and_intro (P Q : Prop) : P -> Q -> P /\\ Q := by
  intro hp
  intro hq
  sorry
`,
  },
  {
    name: "Natural deduction: implication and disjunction",
    source: `import ../std/prelude.ctea

theorem imp_trans (P Q R : Prop) : (P -> Q) -> (Q -> R) -> P -> R := by
  intro hpq
  intro hqr
  intro hp
  apply hqr
  apply hpq
  exact hp

theorem or_comm (P Q : Prop) : P \\/ Q -> Q \\/ P := by
  intro h
  cases h with
  | left hp =>
      right
      exact hp
  | right hq =>
      left
      exact hq

-- Negation is implication to False.
theorem modus_tollens (P Q : Prop) : (P -> Q) -> not Q -> not P := by
  intro hpq
  intro hnq
  intro hp
  apply hnq
  apply hpq
  exact hp
`,
  },
  {
    name: "A fallacy, caught",
    source: `-- Affirming the consequent is not valid. The checker says why.

theorem affirming_the_consequent (P Q : Prop) : (P -> Q) -> Q -> P := by
  intro hpq
  intro hq
  exact hq
`,
  },
  {
    name: "Quantifier order: a counterexample",
    source: `-- Each person can have an admirer without one person admiring everyone.
sort Person

theorem quantifier_swap (Admires : Person -> Person -> Prop)
  : (forall y : Person, exists x : Person, Admires(x, y))
    -> exists x : Person, forall y : Person, Admires(x, y) := by
  intro h
  show_goal

-- Read the finite world in the diagnostic:
-- every column has a true entry, but no row is true everywhere.
-- Reversing the implication gives a valid theorem. Try proving it!
`,
  },
  {
    name: "Quantifiers",
    source: `import ../std/prelude.ctea

sort Person

const alice : Person
pred Happy(Person)
pred Rich(Person)

theorem everyone_alice : (forall x : Person, Happy(x)) -> Happy(alice) := by
  intro h
  exact h alice

theorem someone_happy : Happy(alice) -> exists x : Person, Happy(x) := by
  intro h
  exists alice
  exact h

theorem exists_weaken
  : (exists x : Person, Happy(x) /\\ Rich(x)) -> exists x : Person, Happy(x) := by
  intro h
  obtain w hw := h
  exists w
  exact hw.left

theorem use_the_library
  : (forall x : Person, Happy(x) -> Rich(x))
    -> (forall x : Person, Happy(x))
    -> forall x : Person, Rich(x) := by
  exact forall_mono {A := Person; P := Happy; Q := Rich}
`,
  },
  {
    name: "Sets",
    source: `import ../std/prelude.ctea

sort Student

pred TakesCS(Student)
pred TakesMath(Student)

def CS : Set Student := { x : Student | TakesCS(x) }
def Math : Set Student := { x : Student | TakesMath(x) }

theorem cs_in_union : CS subset union(CS, Math) := by
  intro x
  intro hx
  left
  exact hx

theorem inter_comm_here (T : Type) (A B : Set T) : inter(A, B) = inter(B, A) := by
  apply set_ext
  intro x
  simp
  split
  intro hx
  split
  exact hx.right
  exact hx.left
  intro hx
  split
  exact hx.right
  exact hx.left
`,
  },
  {
    name: "Induction on natural numbers",
    source: `logic fol_nat
import ../std/prelude.ctea

-- Numerals and + * - <= are built in; refl computes closed arithmetic.
theorem two_plus_two : 2 + 2 = 4 := by
  refl

theorem add_zero (n : Nat) : n + 0 = n := by
  induction n with
  | zero =>
      refl
  | succ k ih =>
      simp
      exact ih

-- A chain of equalities, each step justified.
theorem chain (a b c : Nat) (h1 : a = b) (h2 : b = c) : a = c := by
  calc a = b := h1
    _ = c := h2

-- This statement is false; the checker finds the counterexample.
theorem wrong (n m : Nat) : n + m = n := by
  refl
`,
  },
  {
    name: "Data types and structural induction",
    source: `logic hol
import ../std/prelude.ctea

-- A data type, a recursive function over it, and structural induction.
data Tree
| leaf
| node(Tree, Nat, Tree)

defrec size (t : Tree) : Nat
| leaf => 0
| node l v r => succ(size(l) + size(r))

defrec mirror (t : Tree) : Tree
| leaf => leaf
| node l v r => node(mirror(r), v, mirror(l))

theorem mirror_size (t : Tree) : size(mirror(t)) = size(t) := by
  induction t with
  | leaf =>
      refl
  | node l v r ihl ihr =>
      simp
      rewrite -> ihl
      rewrite -> ihr
      exact Nat.add_comm_lemma

-- Polymorphic lists come from the library: List A, length, append, map, elem.
theorem length_two (A : Type) (a b : A) : length(cons(a, cons(b, nil))) = 2 := by
  refl

-- Functions are values: extensionality.
theorem add_zero_fun : (fun n : Nat => n + 0) = (fun n : Nat => n) := by
  funext n
  refl
`,
  },
  {
    name: "Graphs: walks, reachability, colouring",
    source: `logic hol

import std/prelude.ctea
import std/graph.ctea

-- A small graph, and what the graph library can say about it.
--
--     a --- b --- c --- d        e --- f
--
-- Six vertices in two pieces: a path of four, and a separate edge.

data Vertex
| a
| b
| c
| d
| e
| f

-- The edges, each listed in both directions.
def Edge (x y : Vertex) : Prop :=
  (x = a /\\ y = b) \\/ (x = b /\\ y = a)
  \\/ (x = b /\\ y = c) \\/ (x = c /\\ y = b)
  \\/ (x = c /\\ y = d) \\/ (x = d /\\ y = c)
  \\/ (x = e /\\ y = f) \\/ (x = f /\\ y = e)

-- Questions about a finite graph with no unknowns are finite checks,
-- so \`decide\` settles them.
theorem edge_undirected : Undirected(Edge) := by
  unfold Undirected
  decide

theorem edge_loopless : Loopless(Edge) := by
  unfold Loopless
  decide

-- To show one vertex reaches another, give the walk.
theorem a_reaches_d : Reachable(Edge, a, d) := by
  unfold Reachable
  exists cons(b, cons(c, cons(d, nil)))
  decide

-- The graph is undirected, so the way back comes for free.
theorem d_reaches_a : Reachable(Edge, d, a) := by
  apply reachable_symm
  exact edge_undirected
  exact a_reaches_d

-- To show a vertex is NOT reachable, no list of walks will do: there
-- are infinitely many. Instead, fence the start in. No edge leaves the
-- set {a, b, c, d}, so a walk from \`a\` can never get out to \`e\`.
def Left : Set Vertex := { x : Vertex | x = a \\/ x = b \\/ x = c \\/ x = d }

theorem left_is_closed : Closed(Edge, Left) := by
  unfold Closed
  decide

theorem a_does_not_reach_e : not Reachable(Edge, a, e) := by
  apply not_reachable_of_closed {S := Left}
  exact left_is_closed
  decide
  decide

theorem not_connected : not Connected(Edge) := by
  intro h
  apply a_does_not_reach_e
  exact h a e

-- Two colours are enough: alternate along the path.
data Color
| red
| blue

defrec color (v : Vertex) : Color
| a => red
| b => blue
| c => red
| d => blue
| e => red
| f => blue

theorem two_colorable : ProperColoring(Edge, color) := by
  unfold ProperColoring
  decide
`,
  },
  {
    name: "Graphs with named edges: circuits and degrees",
    source: `logic hol

import std/isomorphism.ctea

-- Graphs whose edges have names. This one has three towns and four roads:
-- two different roads between Alder and Birch, one from Birch to Cedar,
-- and a scenic loop that starts and ends at Cedar.

data Town
| alder
| birch
| cedar

data Road
| highway
| backroad
| bridge
| scenic

defrec roadEnds (r : Road) : Prod Town Town
| highway => (alder, birch)
| backroad => (alder, birch)
| bridge => (birch, cedar)
| scenic => (cedar, cedar)

def towns : Graph Town Road
  := graph({ t : Town | True }, { r : Road | True }, roadEnds)

-- A walk is the list of its steps: which road, and the town it leads to.
theorem there_and_back : Circuit(towns, alder, [(highway, birch), (backroad, alder)]) := by
  auto

-- The loop is a circuit by itself.
theorem loop_circuit : Circuit(towns, cedar, [(scenic, cedar)]) := by
  auto

theorem not_a_tree : not Tree(towns) := by
  intro h
  unfold Tree at h
  have free := h.right
  unfold CircuitFree at free
  exact free cedar [(scenic, cedar)] loop_circuit

-- The loop puts two ends at Cedar and the bridge a third.
theorem cedar_degree : HasDegree(towns, cedar, 3) := by
  apply degree_by_list {l := [(scenic, start), (scenic, finish), (bridge, finish)]}
  decide

-- The handshake theorem rules graphs out by counting alone: the degrees
-- add up to an even number.
theorem no_nine_of_degree_five (V E : Type) (G : Graph V E) (l : List V) (n : Nat)
  : IsGraph(G) -> Nodup(l) -> (forall v : V, v in verts(G) <-> elem(v, l)) -> length(l) = 9
    -> HasCard(edges(G), n) -> not (forall v : V, elem(v, l) -> HasDegree(G, v, 5)) := by
  intro hg
  intro nd
  intro hl
  intro nine
  intro he
  intro hd
  have all : forall v : V, v in verts(G) -> elem(v, l) := by
    auto
  have total := handshake {deg := fun v : V => 5} hg nd all hd he
  rewrite -> sum_const at total
  rewrite -> nine at total
  arith
`,
  },
  {
    name: "Counting and probability",
    source: `logic hol

import std/probability.ctea

-- Counting and probability. Two coins are tossed.

data Side
| heads
| tails

def tosses : Set (Prod Side Side) := { t : Prod Side Side | True }

def someHeads : Set (Prod Side Side)
  := { t : Prod Side Side | fst(t) = heads \\/ snd(t) = heads }

theorem tosses_count : HasCard(tosses, 4) := by
  apply card_by_list {l := [(heads, heads), (heads, tails), (tails, heads), (tails, tails)]}
  decide

theorem some_heads_count : HasCard(someHeads, 3) := by
  apply card_by_list {l := [(heads, heads), (heads, tails), (tails, heads)]}
  decide

theorem some_heads_probability : HasProb(tosses, someHeads, 3, 4) := by
  apply prob_count
  auto
  exact some_heads_count
  exact tosses_count
  arith

-- Passwords of six digits: with repeats allowed, without, and with some
-- repeat. \`D\` is the set of digits.
theorem passwords (D : Set Nat) (h : HasCard(D, 10)) : HasCard(Sequences(D, 6), 1000000) := by
  have count : HasCard(Sequences(D, 6), 10 ^ 6) := card_sequences h
  exact count

theorem passwords_no_repeat (D : Set Nat) (h : HasCard(D, 10))
  : HasCard(Arrangements(D, 6), 151200) := by
  have count : HasCard(Arrangements(D, 6), perm(10, 6)) := card_arrangements D 10 h
  exact count

-- Taking a set away from a larger one, and counting selections, are
-- classical: they ask whether a thing is in a set or not.
mode classical

theorem passwords_with_repeat (D : Set Nat) (h : HasCard(D, 10))
  : HasCard(diff(Sequences(D, 6), Arrangements(D, 6)), 848800) := by
  have count : HasCard(diff(Sequences(D, 6), Arrangements(D, 6)), 1000000 - 151200) := by
    apply card_diff
    auto
    exact passwords_no_repeat h
    exact passwords h
  exact count

-- A book club of 9 picks 4 people to bring snacks.
theorem snack_choices (Person : Type) (club : Set Person) (h : HasCard(club, 9))
  : HasCard(Selections(club, 4), 126) := by
  have count : HasCard(Selections(club, 4), choose(9, 4)) := card_selections club 4 h
  exact count

-- Buying 12 bagels when there are 5 kinds.
theorem bagels : HasCard(Distributions(5, 12), 1820) := by
  have count : HasCard(Distributions(4 + 1, 12), choose(12 + 4, 4)) := card_distributions 12
  exact count
`,
  },
  {
    name: "Integers, remainders and primes",
    source: `logic hol
import std/divisibility.ctea

-- Integers: negative numbers, divisibility, remainders and primes.
-- Once the library is imported, \`+\`, \`-\`, \`*\`, \`<=\`, numerals and \`-x\`
-- work on \`Int\` as they do on \`Nat\`.

theorem square_of_sum (x y : Int) : (x + y) * (x + y) = x * x + 2 * x * y + y * y := by
  arith

theorem between (x y : Int) : x - y <= 3 -> y < -2 -> x <= 0 := by
  arith

-- Statements about particular numbers are settled by working them out.
theorem remainder_of_negative : mod(-7, 3) = 2 := by
  decide

theorem seventeen_divides : Divides(17, 221) /\\ not Divides(17, 222) := by
  decide

theorem ninety_seven : Prime(97) := by
  decide

-- An existence proof names its witness.
theorem divides_example (a b : Int) : Divides(6, a) -> Divides(3, a + 9 * b) := by
  intro h
  obtain k hk := h
  exists 2 * k + 3 * b
  arith

theorem odd_times_odd (a b : Int) : Odd(a) -> Odd(b) -> Odd(a * b) := by
  intro ha
  intro hb
  obtain j hj := ha
  obtain k hk := hb
  exists 2 * j * k + j + k
  rewrite -> hj
  rewrite -> hk
  arith

-- \`arith\` knows what a remainder is.
theorem last_bit (n : Int) : mod(n, 4) = 3 -> mod(n, 2) = 1 := by
  arith

-- Three consecutive integers: one of them is a multiple of 3.
theorem one_of_three (n : Int)
  : mod(n, 3) = 0 \\/ (mod(n + 1, 3) = 0 \\/ mod(n + 2, 3) = 0) := by
  have rem : mod(n, 3) = 0 \\/ (mod(n, 3) = 1 \\/ mod(n, 3) = 2) := by
    arith
  cases rem with
  | left zero_left =>
      arith
  | right more =>
      cases more with
      | left one_left =>
          arith
      | right two_left =>
          arith

-- Clock arithmetic.
theorem clock : Cong(12, 9 + 7, 4) := by
  decide

theorem last_digit_of_power (n : Nat) : Cong(5, 6 ^ n, 1) := by
  induction n with
  | zero =>
      decide
  | succ k ih =>
      have step := cong_mul ih (cong_refl {d := 5; x := 6})
      have six : Cong(5, 1 * 6, 1) := by
        decide
      exact cong_trans step six

-- Euclid: there is always a larger prime. \`product(n)\` is a multiple of
-- everything from 1 to \`n\`, so no prime up to \`n\` divides \`product(n) + 1\`.
defrec product (n : Nat) : Int on n
| zero => 1
| succ k => product(k) * Int.of(k + 1)

theorem product_pos (n : Nat) : 0 < product(n) := by
  induction n with
  | zero =>
      decide
  | succ k ih =>
      unfold product
      apply Int.mul_pos ih
      arith

theorem divides_product (n : Nat)
  : forall d : Int, 0 < d -> d <= Int.of(n) -> Divides(d, product(n)) := by
  induction n with
  | zero =>
      intro d
      intro h
      intro k
      exfalso
      arith
  | succ j ih =>
      intro d
      intro h
      intro small
      unfold product
      have cases_d : d <= Int.of(j) \\/ d = Int.of(j + 1) := by
        arith
      cases cases_d with
      | left low =>
          exact divides_mul (ih d h low)
      | right top =>
          rewrite <- top
          exact divides_mul_left divides_refl

theorem larger_prime (n : Nat) : exists p : Int, Prime(p) /\\ Int.of(n) < p := by
  have big : 1 < product(n) + 1 := by
    have pos := product_pos {n := n}
    arith
  obtain p hp := prime_divisor big
  exists p
  split
  exact hp.left
  have either : p <= Int.of(n) \\/ Int.of(n) < p := by
    arith
  cases either with
  | left no =>
      exfalso
      have more_than_one := hp.left.left
      have pos : 0 < p := by
        arith
      have one := divides_sub hp.right (divides_product p pos no)
      have same : product(n) + 1 - product(n) = 1 := by
        arith
      rewrite -> same at one
      have unit : 0 < (1 : Int) := by
        decide
      have low := divides_le unit one
      arith
  | right yes =>
      exact yes
`,
  },
  {
    name: "Languages and regular expressions",
    source: `logic hol

import std/language.ctea

-- Languages and regular expressions. A string is a list of symbols, so
-- \`[a, b, b]\` is the string abb, and \`[]\` is the empty string.

data Letter
| a
| b
| c

-- \`a(b|c)*a\`: strings that start and end with an a, with no a between.
def fenced : Regex Letter
  := inOrder([char(a), star(alt(char(b), char(c))), char(a)])

theorem in_fenced : [a, b, c, c, a] in Language(fenced) := by
  decide

theorem not_in_fenced : not ([a, b, a, a] in Language(fenced)) := by
  decide

-- The same first fact by hand, one step of the definition at a time.
theorem ab_star : [a, b, a, b] in Star(Concat({[a]}, {[b]})) := by
  have ab : [a, b] in Concat({[a]}, {[b]}) := by
    exists [a]
    exists [b]
    auto
  exact star_step {u := [a, b]; v := [a, b]} ab (star_one ab)

-- All the strings of length 2 over {a, b, c}. A statement about every
-- string of one length is finite, so \`decide\` can go through them.
def pairs : List (List Letter)
  := [[a, a], [a, b], [a, c], [b, a], [b, b], [b, c], [c, a], [c, b], [c, c]]

theorem strings_of_length_two (w : List Letter) : w in Strings(2) <-> elem(w, pairs) := by
  split
  have listed : forall v : List Letter, length(v) = 2 -> elem(v, pairs) := by
    rewrite -> every_string
    decide
  exact listed w
  have long : forall v : List Letter, elem(v, pairs) -> length(v) = 2 := by
    rewrite -> every_listed
    decide
  exact long w

-- Two expressions can define the same language: \`(r*)*\` and \`r*\`.
theorem star_twice (A : Type) (r : Regex A) : Language(star(star(r))) = Language(star(r)) := by
  exact star_star

-- And \`r | r*\` is \`r*\`.
theorem one_or_many (A : Type) (r : Regex A) : Language(alt(r, star(r))) = Language(star(r)) := by
  apply set_ext
  intro w
  split
  intro h
  cases h with
  | left one =>
      exact star_one one
  | right many =>
      exact many
  intro h
  right
  exact h

-- Different expressions, different languages: a string settles it.
theorem order_matters
  : not (Language(seq(char(a), char(b))) = Language(seq(char(b), char(a)))) := by
  intro h
  have yes : [a, b] in Language(seq(char(a), char(b))) := by
    decide
  rewrite -> h at yes
  have no : not ([a, b] in Language(seq(char(b), char(a)))) := by
    decide
  exact no yes
`,
  },
  {
    name: "Real numbers",
    source: `logic hol

import std/reals.ctea

-- Real numbers: fractions, order, rounding, and irrational numbers.
-- The library assumes the textbook properties of the reals, and every
-- theorem here says that it uses them.

theorem fractions : 1 / 2 + 1 / 3 = 5 / 6 := by
  arith

theorem midpoint (x y : Real) : x < y -> x < (x + y) / 2 /\\ (x + y) / 2 < y := by
  arith

-- A square is never negative, applied to \`x - y\`.
theorem twice_product (x y : Real) : 2 * x * y <= x^2 + y^2 := by
  have square := Real.square_nonneg {x := x - y}
  arith

-- Two functions that undo each other.
def toFahrenheit (c : Real) : Real := 9 * c / 5 + 32
def toCelsius (f : Real) : Real := 5 * (f - 32) / 9

theorem round_trip (c : Real) : toCelsius(toFahrenheit(c)) = c := by
  unfold toCelsius
  unfold toFahrenheit
  arith

-- \`floor\` rounds down, also below zero. To show what it is, check the two
-- inequalities.
theorem floor_example : floor(-7 / 2) = -4 := by
  apply floor_unique
  arith
  arith

-- A rational number plus an irrational one is irrational.
theorem rational_plus_irrational (q x : Real)
  : Rational(q) -> Irrational(x) -> Irrational(q + x) := by
  intro hq
  intro hx
  intro sum
  apply hx
  have same : x = q + x - q := by
    arith
  rewrite -> same
  exact rational_sub sum hq

-- The square root of 2 exists, and it is not a fraction.
theorem root_two : exists x : Real, 0 <= x /\\ x * x = 2 /\\ Irrational(x) := by
  obtain x hx := irrational_exists
  exists x
  auto
`,
  },
  {
    name: "Classical reasoning",
    source: `-- Constructive mode rejects excluded middle; classical mode allows it.

mode classical

theorem em (P : Prop) : P \\/ not P := by
  by_cases h : P
  left
  exact h
  right
  exact h

theorem dne (P : Prop) : not not P -> P := by
  intro hnn
  by_contra hn
  apply hnn
  exact hn
`,
  },
  {
    name: "Recurrences and strong induction",
    source: `logic hol
import std/choose.ctea

-- A recurrence may use the two values before it.
defrec fib (n : Nat) : Nat on n
| 0 => 0
| 1 => 1
| k + 2 => fib(k) + fib(k + 1)

theorem fib_ten : fib(10) = 55 := by
  decide

-- \`strong_induction\` assumes the statement for every smaller number.
theorem fib_lt_pow (n : Nat) : fib(n) < 2 ^ n := by
  strong_induction n with ih
  cases n with
  | zero => decide
  | succ m =>
      cases m with
      | zero => decide
      | succ k =>
          have a : fib(k) < 2 ^ k := by
            apply ih
            arith
          have b : fib(k + 1) < 2 ^ (k + 1) := by
            apply ih
            arith
          have step : fib(k + 2) = fib(k) + fib(k + 1) := by
            refl
          show fib(k + 2) < 2 ^ (k + 2)
          rewrite -> step
          simp at b
          simp
          arith
`,
  },
  {
    name: "Gcd, functions and relations",
    source: `logic hol
import std/divisibility.ctea
import std/gcd.ctea
import std/function.ctea
import std/relation.ctea

-- Greatest common divisors, functions and relations.

theorem compute_gcd : gcd(84, 30) = 6 := by
  decide

-- One line of the Euclidean algorithm at a time.
theorem euclid_by_hand : gcd(84, 30) = 6 := by
  have first : gcd(84, 30) = gcd(30, mod(84, 30)) := by
    apply gcd_step
    decide
  rewrite -> first
  decide

theorem consecutive_coprime (n : Int) : Coprime(n + 1, n) := by
  apply coprime_combination {x := 1; y := -1}
  arith

theorem line_one_to_one : OneToOne(fun x : Int => 2 * x + 1) := by
  intro x y h
  arith

theorem line_not_onto : not Onto(fun x : Int => 2 * x + 1) := by
  intro h
  obtain x hx := h 0
  arith

theorem le_partial_order : PartialOrder(fun x y : Int => x <= y) := by
  split
  intro x
  arith
  split
  intro x y h k
  arith
  intro x y z h k
  arith

-- Two integers are related when 3 divides their difference.
def Mod3 (x y : Int) : Prop := Divides(3, x - y)

theorem mod3_equivalence : Equivalence(fun x y : Int => Mod3(x, y)) := by
  split
  intro x
  exists 0
  arith
  split
  intro x y h
  obtain k hk := h
  exists -k
  arith
  intro x y z h k
  obtain a ha := h
  obtain b hb := k
  exists a + b
  arith

theorem four_in_class_of_one : 4 in Class(fun x y : Int => Mod3(x, y), 1) := by
  show Divides(3, 4 - 1)
  decide

theorem classes_agree
  : Class(fun x y : Int => Mod3(x, y), 1) = Class(fun x y : Int => Mod3(x, y), 7) := by
  apply class_eq
  exact mod3_equivalence
  show Divides(3, 1 - 7)
  decide
`,
  },
  {
    name: "Programs: Hoare logic",
    source: `logic hol
import std/divisibility.ctea
import std/hoare.ctea

-- Hoare logic. The state of a program with one variable \`x : Int\` is just
-- that integer, and \`x := e\` is \`assign(fun x : Int => e)\`.

def CountDown : Cmd Int := while(fun x : Int => 0 < x, assign(fun x : Int => x - 1))

theorem count_down_ends_at_zero
  : Triple(fun x : Int => 0 <= x, CountDown, fun x : Int => x = 0) := by
  unfold CountDown
  -- The invariant is \`0 <= x\`.
  apply hoare_consequence {P2 := fun x : Int => 0 <= x; Q2 := fun x : Int => 0 <= x /\\ not (0 < x)}
  intro x h
  exact h
  apply hoare_while
  intro s t before run
  simp at run
  obtain nonneg goes_on := before
  rewrite -> run
  arith
  intro x h
  obtain nonneg stopped := h
  arith

-- Programs with more variables keep them in a data type, one field each.
data Vars
| vars(Int, Int)

defrec Vars.x (s : Vars) : Int on s
| vars a b => a

defrec Vars.y (s : Vars) : Int on s
| vars a b => b

-- x := x + y ; y := x - y ; x := x - y swaps the two variables.
def Swap : Cmd Vars
  := seq(assign(fun s : Vars => vars(Vars.x(s) + Vars.y(s), Vars.y(s))),
     seq(assign(fun s : Vars => vars(Vars.x(s), Vars.x(s) - Vars.y(s))),
         assign(fun s : Vars => vars(Vars.x(s) - Vars.y(s), Vars.y(s)))))

theorem swap_swaps (a b : Int)
  : Triple(fun s : Vars => Vars.x(s) = a /\\ Vars.y(s) = b, Swap,
           fun s : Vars => Vars.x(s) = b /\\ Vars.y(s) = a) := by
  intro s t before run
  unfold Swap at run
  simp at run
  obtain u hu := run
  obtain first rest := hu
  obtain v hv := rest
  obtain second third := hv
  obtain hx hy := before
  rewrite all -> third
  rewrite all -> second
  rewrite all -> first
  simp
  split
  arith
  arith
`,
  },
];
