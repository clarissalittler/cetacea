// Tests of the game's rules (web2/game-core.js) against the browser
// checker. Build it first:
//
//   cargo build -p hol_wasm --target wasm32-unknown-unknown --release
//   node scripts/test_game.mjs
//
// Only levels whose proofs the level text already gives away are played
// here. Solutions to the others do not belong in this repository.

import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";

import {
  checkLevel, counterexample, indexLevels, parameters, playTactic, pretty, readProofs, writeProofs,
} from "../web2/game-core.js";
import { GAME } from "../web2/game-data.js";
import { GAME as SETS } from "../web2/sets-data.js";

const wasmPath = new URL("../target/wasm32-unknown-unknown/release/hol_wasm.wasm", import.meta.url);
const { instance } = await WebAssembly.instantiate(readFileSync(wasmPath), {});
const wasm = instance.exports;

async function check(source, options) {
  const put = (text) => {
    const bytes = new TextEncoder().encode(text);
    const ptr = wasm.c2_alloc(bytes.length);
    new Uint8Array(wasm.memory.buffer, ptr, bytes.length).set(bytes);
    return [ptr, bytes.length];
  };
  const [src, opts] = [put(source), put(JSON.stringify(options))];
  const ptr = wasm.c2_analyze(...src, ...opts);
  wasm.c2_free(...src);
  wasm.c2_free(...opts);
  const length = new DataView(wasm.memory.buffer).getUint32(ptr, true);
  const text = new TextDecoder().decode(new Uint8Array(wasm.memory.buffer, ptr + 4, length).slice());
  wasm.c2_free(ptr, length + 4);
  return JSON.parse(text);
}

const levels = indexLevels(GAME);
const setLevels = indexLevels(SETS);
/** The game that a level belongs to, as the arguments that name it. */
const place = (id) => (levels.has(id) ? [GAME, levels, levels.get(id)] : [SETS, setLevels, setLevels.get(id)]);
const state = (id, body) => checkLevel(check, ...place(id), body);

/** Type tactics one after another, each at the first open goal. */
async function type(id, ...tactics) {
  let body = "sorry";
  let now = await state(id, body);
  for (const tactic of tactics) {
    const result = await playTactic(check, ...place(id), body, now.holes[0], tactic);
    if (result.error) return { body, now, error: result.error };
    ({ body, state: now } = result);
  }
  return { body, now };
}

test("every level opens with one goal and no errors", async () => {
  for (const level of [...levels.values(), ...setLevels.values()]) {
    const { errors, holes, passed } = await state(level.id, "sorry");
    assert.deepEqual([errors, holes.length, passed], [[], 1, false], level.id);
  }
});

test("a proof is built one tactic at a time", async () => {
  const { body, now } = await type(
    "zero_add", "induction n", "rewrite add_zero", "refl", "rewrite add_succ", "rewrite ih", "refl");
  assert.ok(now.passed);
  assert.equal(body, [
    "induction n with",
    "| zero =>", "    rewrite add_zero", "    refl",
    "| succ k ih =>", "    rewrite add_succ", "    rewrite ih", "    refl",
  ].join("\n"));
  assert.ok(now.steps.every((step) => step.explanation && !step.explanation.includes("``")));
});

test("induction names can be chosen, and avoid names in use", async () => {
  assert.match((await type("zero_add", "induction n with j hyp")).body, /succ j hyp =>/);
  const level = { ...levels.get("zero_add"), statement: "zero_add (k : Nat) : 0 + k = k" };
  const start = await checkLevel(check, GAME, levels, level, "sorry");
  const result = await playTactic(check, GAME, levels, level, "sorry", start.holes[0], "induction k");
  assert.match(result.body, /succ m ih =>/);
});

test("induction can let another variable vary", async () => {
  const { body, now } = await type("mul_left_cancel", "induction b generalizing c");
  assert.match(body, /^induction b generalizing c with$/m);
  assert.match(now.holes[1].goal.hyps.find(([name]) => name === "ih")[1], /^forall c : Nat, /);
  const plain = await type("mul_left_cancel", "induction b");
  assert.match(plain.error.message, /`h` depends on it/);
  assert.deepEqual(plain.error.notes, []);
});

test("cases takes the shape of what it splits", async () => {
  const either = await type("le_total", "induction y", "sorry");
  assert.match(either.error.message, /sorry/);
  const { now, body } = await type("le_total", "cases y");
  assert.match(body, /\| zero =>/);
  assert.equal(now.holes.length, 2);
});

test("a tactic that fails changes nothing", async () => {
  for (const [tactic, message] of [
    ["refl", /not the same expression/],
    ["exact zero_add", /not available in this level/],
    ["rewrite zero_add", /unknown hypothesis or theorem/],
    ["rewrite mul_comm", /unknown hypothesis or theorem/],
    ["induction m", /not a variable in scope/],
    ["sorry", /unproved/],
    ["", /type a tactic/],
  ]) {
    const { body, error } = await type("zero_add", tactic);
    assert.equal(body, "sorry");
    assert.match(error.message, message, tactic);
  }
});

test("a finished goal cannot hide an unfinished one or a declaration", async () => {
  assert.equal((await state("refl_first", "sorry")).passed, false);
  assert.equal((await state("refl_first", "refl\nsorry")).passed, false);
  assert.equal((await state("refl_first", "refl\n\ntheorem x : 0 = 0 := by\n  refl")).passed, false);
  assert.equal((await state("refl_first", "refl")).passed, true);
});

test("a goal that became false is noticed", async () => {
  const level = levels.get("le_total");
  const start = await state("le_total", "sorry");
  assert.equal(await counterexample(check, GAME, levels, level, "sorry", start.holes[0]), null);
  const { body, now } = await type("le_total", "left");
  assert.equal(await counterexample(check, GAME, levels, level, body, now.holes[0]), "x = 1, y = 0");
});

test("a wrong witness is noticed, with everything unpacked", async () => {
  const { body, now } = await type(
    "even_add_even", "unfold Even at ha", "unfold Even at hb", "obtain x hx := ha", "obtain y hy := hb",
    "unfold Even", "exists x * y");
  assert.match(
    await counterexample(check, ...place("even_add_even"), body, now.holes[0]),
    /^a = 2, b = 0, x = 1, y = 0$/);
});

test("saved files read back, and check outside the game", async () => {
  const solved = new Map([
    ["refl_first", "refl"],
    ["zero_add", (await type("zero_add", "induction n", "rewrite add_zero", "refl", "rewrite add_succ", "rewrite ih", "refl")).body],
  ]);
  const file = writeProofs(GAME, levels, solved, "Ada\nLovelace");
  assert.match(file, /^-- Name: Ada Lovelace$/m);
  assert.deepEqual(readProofs(file), solved);
  assert.deepEqual(readProofs(file.replaceAll("\n", "\r\n")), solved);
  const result = await check(file, { path: "web/main.ctea", policy: { arithmetic_by_hand: true } });
  assert.deepEqual(result.diagnostics, []);
});

test("statements are read and shown", () => {
  assert.deepEqual(parameters("t (a b : Nat) (h : a = (b + 0)) : a = b"), [
    { names: ["a", "b"], type: "Nat" }, { names: ["h"], type: "a = (b + 0)" },
  ]);
  assert.equal(pretty("not a + b = 0 -> x <= y /\\ (exists c : Nat, y = x + c)"), "a + b ≠ 0 → x ≤ y ∧ (∃ c : Nat, y = x + c)");
  assert.equal(pretty("exists 0"), "exists 0");
  assert.equal(pretty("not Even(n) \\/ not succ(k) = 0"), "¬ Even(n) ∨ succ(k) ≠ 0");
  assert.equal(pretty("rewrite <- h"), "rewrite <- h");
});

test("the two games share no level", () => {
  assert.deepEqual([...setLevels.keys()].filter((id) => levels.has(id)), []);
});

test("goals about sets are shown in symbols, and can be typed in them", async () => {
  const { now } = await type("sub_refl", "intro x hx");
  assert.deepEqual(now.holes[0].goal.hyps, [["hx", "x ∈ A"]]);
  assert.equal(now.holes[0].goal.target, "x ∈ A");
  assert.ok((await type("sub_use", "exact h x hx")).now.passed);
});

test("a step inside a case may open several goals", async () => {
  const { body, now } = await type("inter_over_union", "split", "intro x hx", "cases hx.right", "left", "split");
  assert.deepEqual(now.errors, []);
  assert.equal(now.holes.length, 4);
  assert.match(body, /\| left h1 =>\n    left\n    split\n    sorry\n    sorry\n/);
});

test("cases on a big union names a set and what is known of it", async () => {
  assert.match((await type("big_union_mono", "intro x hx", "cases hx")).body, /\| intro S hS =>/);
  assert.match((await type("big_union_mono", "intro x hx", "cases hx with T hT")).body, /\| intro T hT =>/);
  assert.match((await type("some_left", "cases h")).body, /\| intro x hx =>/);
});

test("a wrong turn about sets gets a small example", async () => {
  const { body, now } = await type("union_mem", "left");
  assert.equal(
    await counterexample(check, ...place("union_mem"), body, now.holes[0]),
    "1 is the only object; A = ∅; B = {1}; x = 1");
  const start = await state("only_one", "sorry");
  assert.equal(await counterexample(check, ...place("only_one"), "sorry", start.holes[0]), null);
});
