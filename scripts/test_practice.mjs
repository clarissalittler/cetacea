// Tests of the practice problems (web2/practice-core.js), on many seeds.
//
//   node scripts/test_practice.mjs

import assert from "node:assert/strict";
import { test } from "node:test";

import {
  bezout, checkEuclid, checkExpected, checkMatrix, checkTable, edgeProblem, evaluate, gcd, makeEuclid,
  makeExpected, makeMatrix, makeTable, makeTree, nextEdge, readNumber, seeded, showFormula,
} from "../web2/practice-core.js";

const SEEDS = Array.from({ length: 400 }, (_, i) => i * 7919);
const each = (make, body) => SEEDS.forEach((seed) => body(make(seeded(seed)), seed));

test("a seed names one problem", () => {
  for (const make of [makeTable, makeEuclid, makeMatrix, makeTree, makeExpected]) {
    assert.deepEqual(make(seeded(5)), make(seeded(5)));
  }
});

test("truth tables", () => {
  const verdicts = new Set();
  each(makeTable, (problem) => {
    const { cells, answer, columns, rows, formula } = problem;
    verdicts.add(answer);
    assert.equal(showFormula(columns.at(-1)), showFormula(formula));
    assert.equal(rows.filter((row) => evaluate(formula, row)).length, cells.filter((row) => row.at(-1)).length);
    assert.ok(checkTable(problem, { cells, verdict: answer }).right);
    assert.ok(!checkTable(problem, { cells, verdict: null }).right);
    const wrong = cells.map((row) => [...row]);
    wrong[1][0] = !wrong[1][0];
    assert.deepEqual(checkTable(problem, { cells: wrong, verdict: answer }).wrong, [[1, 0]]);
  });
  assert.equal(verdicts.size, 3);
  assert.equal(evaluate(["→", "p", "q"], { p: true, q: false }), false);
  assert.equal(evaluate(["→", "p", "q"], { p: false, q: false }), true);
  assert.equal(showFormula(["→", ["¬", ["∧", "p", "q"]], "r"]), "¬(p ∧ q) → r");
});

test("Euclid's algorithm", () => {
  each(makeEuclid, (problem) => {
    const [x, y] = bezout(problem.a, problem.b);
    assert.equal(problem.a * x + problem.b * y, problem.gcd);
    assert.equal(problem.rows.at(-1).r, 0);
    assert.ok(checkEuclid(problem, { ...problem, x, y }).right);
    // Any combination that works is right.
    assert.ok(checkEuclid(problem, { ...problem, x: x + problem.b, y: y - problem.a }).right);
    assert.equal(checkEuclid(problem, { ...problem, x: NaN, y: NaN }).right, false);
    assert.match(checkEuclid(problem, { ...problem, rows: problem.rows.slice(0, 2), x, y }).message, /until the remainder is 0/);
    const [first, ...rest] = problem.rows;
    const lazy = [{ ...first, q: first.q - 1, r: first.r + first.b }, ...rest];
    assert.match(checkEuclid(problem, { ...problem, rows: lazy, x, y }).message, /Line 1: the remainder/);
  });
  assert.equal(gcd(48, 18), 6);
});

test("adjacency matrices and walks", () => {
  each(makeMatrix, (problem) => {
    // Count the walks one by one.
    const walk = (at, left) => (left ? problem.matrix[at].reduce((sum, n, next) => sum + n * walk(next, left - 1), 0) : Number(at === problem.to));
    assert.equal(walk(problem.from, problem.length), problem.walks);
    assert.ok(checkMatrix(problem, problem).right);
    assert.ok(!checkMatrix(problem, { ...problem, walks: problem.walks + 1 }).right);
    if (!problem.directed) problem.matrix.forEach((row, i) => row.forEach((n, j) => assert.equal(n, problem.matrix[j][i])));
  });
});

test("minimum spanning trees", () => {
  const methods = new Set();
  each(makeTree, (problem) => {
    methods.add(problem.method);
    const chosen = [];
    for (let next = nextEdge(problem, chosen); next; next = nextEdge(problem, chosen)) {
      for (const edge of problem.edges) {
        if (!chosen.includes(edge)) assert.equal(edgeProblem(problem, chosen, edge) === null, edge === next);
      }
      chosen.push(next);
    }
    assert.equal(chosen.length, problem.names.length - 1);
    // Both methods find the lightest of all the spanning trees.
    const other = { ...problem, method: problem.method === "Prim" ? "Kruskal" : "Prim", start: 0 };
    const also = [];
    for (let next = nextEdge(other, also); next; next = nextEdge(other, also)) also.push(next);
    assert.deepEqual(new Set(also), new Set(chosen));
  });
  assert.equal(methods.size, 2);
});

test("expected values", () => {
  each(makeExpected, (problem) => {
    const { top, bottom } = problem.answer;
    assert.equal(problem.outcomes.reduce((sum, [, n]) => sum + n, 0), problem.total);
    assert.ok(problem.outcomes.every(([, n]) => n > 0), problem.text);
    const sum = problem.outcomes.reduce((total, [value, n]) => total + value * n, 0);
    assert.equal(sum * bottom, top * problem.total);
    assert.ok(checkExpected(problem, `${sum}/${problem.total}`).right);
    assert.ok(!checkExpected(problem, `${sum + 1}/${problem.total}`).right);
    assert.doesNotMatch(problem.text, /undefined|NaN/);
  });
  assert.deepEqual(readNumber("-1.50"), { top: -3, bottom: 2 });
  assert.deepEqual(readNumber("-.5"), { top: -1, bottom: 2 });
  assert.deepEqual(readNumber("−6/4"), { top: -3, bottom: 2 });
  assert.equal(readNumber("0")?.top, 0);
  for (const text of ["", "x", "1/0", "1/2/3", "-"]) assert.equal(readNumber(text), null);
});
