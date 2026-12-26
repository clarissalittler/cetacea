// Practice problems for topics that are computations rather than proofs,
// with no page attached. For each kind, `make(random)` builds a problem
// and a `check…` function says what is wrong with an answer. Problems come
// from a seed, so a link can name one. There is no way to type in a problem
// of one's own, because that would do homework instead of practice.

/** A repeatable source of numbers: random(n) is one of 0, …, n - 1. */
export function seeded(seed) {
  let state = (seed >>> 0) + 0x6d2b79f5;
  return (n) => {
    state = (state + 0x6d2b79f5) >>> 0;
    let t = state;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) % n;
  };
}

const pick = (random, items) => items[random(items.length)];

function shuffle(random, items) {
  const out = [...items];
  for (let i = out.length - 1; i > 0; i--) {
    const j = random(i + 1);
    [out[i], out[j]] = [out[j], out[i]];
  }
  return out;
}

export function gcd(a, b) {
  return b ? gcd(b, a % b) : Math.abs(a);
}

// -------------------------------------------------------- truth tables

// A formula is a variable's name, ["¬", A], or [connective, A, B].
const CONNECTIVES = {
  "∧": (a, b) => a && b,
  "∨": (a, b) => a || b,
  "→": (a, b) => !a || b,
  "↔": (a, b) => a === b,
};

export function showFormula(formula, inside = false) {
  if (typeof formula === "string") return formula;
  if (formula[0] === "¬") return `¬${showFormula(formula[1], true)}`;
  const text = `${showFormula(formula[1], true)} ${formula[0]} ${showFormula(formula[2], true)}`;
  return inside ? `(${text})` : text;
}

export function evaluate(formula, values) {
  if (typeof formula === "string") return values[formula];
  if (formula[0] === "¬") return !evaluate(formula[1], values);
  return CONNECTIVES[formula[0]](evaluate(formula[1], values), evaluate(formula[2], values));
}

/** Every compound part once, with the parts of a formula before it. */
function compoundParts(formula, found = []) {
  if (typeof formula === "string") return found;
  formula.slice(1).forEach((part) => compoundParts(part, found));
  if (!found.some((other) => showFormula(other) === showFormula(formula))) found.push(formula);
  return found;
}

const variablesOf = (formula) =>
  (typeof formula === "string" ? [formula] : [...new Set(formula.slice(1).flatMap(variablesOf))].sort());

// Left to chance, nearly every formula is neither.
const ALWAYS = [
  ["→", ["∧", "p", ["→", "p", "q"]], "q"],
  ["↔", ["→", "p", "q"], ["∨", ["¬", "p"], "q"]],
  ["→", ["¬", ["∨", "p", "q"]], ["¬", "p"]],
  ["∨", ["→", "p", "q"], ["→", "q", "p"]],
  ["→", ["∧", ["∨", "p", "q"], ["¬", "p"]], "q"],
];
const NEVER = [
  ["∧", ["→", "p", "q"], ["∧", "p", ["¬", "q"]]],
  ["∧", ["¬", ["∨", "p", "q"]], "q"],
  ["↔", ["→", "p", "q"], ["∧", "p", ["¬", "q"]]],
];

export function makeTable(random) {
  const kind = random(4);
  let formula = kind === 0 ? pick(random, ALWAYS) : kind === 1 ? pick(random, NEVER) : null;
  const letters = random(2) ? ["p", "q"] : ["p", "q", "r"];
  const build = (depth) => {
    if (!depth) return pick(random, letters);
    if (random(4) === 0) return ["¬", build(depth - 1)];
    return [pick(random, ["∧", "∨", "→"]), build(depth - 1), build(random(2) ? depth - 1 : 0)];
  };
  while (!formula || variablesOf(formula).length !== letters.length && kind > 1
    || compoundParts(formula).length < 3 || compoundParts(formula).length > 5
    || /(¬¬|(\w) [∧∨→] \2)/.test(showFormula(formula))) {
    formula = build(3);
  }
  const variables = variablesOf(formula);
  const rows = Array.from({ length: 2 ** variables.length }, (_, i) =>
    Object.fromEntries(variables.map((name, j) => [name, !((i >> (variables.length - 1 - j)) & 1)])));
  const columns = compoundParts(formula);
  const cells = rows.map((row) => columns.map((part) => evaluate(part, row)));
  const last = cells.map((row) => row[row.length - 1]);
  const answer = last.every(Boolean) ? "tautology" : last.some(Boolean) ? "neither" : "contradiction";
  return { formula, variables, rows, columns, cells, answer };
}

/** `cells` holds true, false or null; `verdict` is the player's word. */
export function checkTable(problem, { cells, verdict }) {
  const wrong = [];
  let open = false;
  problem.cells.forEach((row, i) => row.forEach((value, j) => {
    if (cells[i][j] == null) open = true;
    else if (cells[i][j] !== value) wrong.push([i, j]);
  }));
  if (wrong.length) {
    // The leftmost wrong column is where the trouble starts.
    const [, column] = wrong.reduce((a, b) => (b[1] < a[1] ? b : a));
    return { right: false, wrong, message: `Look again at the column for ${showFormula(problem.columns[column])}.` };
  }
  if (open) return { right: false, wrong, message: "Everything so far is right. Fill in the rest." };
  if (!verdict) return { right: false, wrong, message: "The table is right. Now say what the last column tells you." };
  if (verdict !== problem.answer) return { right: false, wrong, message: "The table is right, but the last column says something else." };
  return { right: true, wrong, message: "Right." };
}

// -------------------------------------------------- Euclid's algorithm

export function euclidRows(a, b) {
  const rows = [];
  while (b) {
    rows.push({ a, b, q: Math.floor(a / b), r: a % b });
    [a, b] = [b, a % b];
  }
  return rows;
}

export function makeEuclid(random) {
  for (;;) {
    const common = 1 + random(18);
    const b = common * (4 + random(30));
    const a = b + common * (1 + random(60));
    const rows = euclidRows(a, b);
    if (rows.length >= 3 && rows.length <= 5) return { a, b, rows, gcd: gcd(a, b) };
  }
}

/** `rows` holds {a, b, q, r} as numbers, NaN where nothing is typed. */
export function checkEuclid(problem, { rows, gcd: answer, x, y }) {
  for (let i = 0; i < rows.length; i++) {
    const { a, b, q, r } = rows[i];
    const say = (message) => ({ right: false, row: i, message: `Line ${i + 1}: ${message}` });
    if (i >= problem.rows.length) return say("the algorithm has already stopped, because the last remainder was 0.");
    const known = problem.rows[i];
    if ([a, b, q, r].some((n) => !Number.isInteger(n))) return say("fill in all four numbers.");
    if (a !== known.a || b !== known.b) {
      return say(i ? "it starts with the divisor and the remainder of the line above." : `it starts with ${problem.a} and ${problem.b}.`);
    }
    if (a !== b * q + r) return say(`${b} · ${q} + ${r} is ${b * q + r}, not ${a}.`);
    if (r < 0 || r >= b) return say(`the remainder has to be at least 0 and less than ${b}.`);
  }
  if (rows.length < problem.rows.length) return { right: false, message: "These lines are right. Go on until the remainder is 0." };
  if (answer !== problem.gcd) {
    return { right: false, message: Number.isNaN(answer) ? "The lines are right. What is the gcd?" : "The lines are right, but that is not the gcd. Look at the last remainder that was not 0." };
  }
  if (Number.isNaN(x) || Number.isNaN(y)) return { right: false, message: `Right so far. Now write ${problem.gcd} as a combination of ${problem.a} and ${problem.b}, working back up the lines.` };
  const made = problem.a * x + problem.b * y;
  if (made !== problem.gcd) return { right: false, message: `${problem.a} · ${x} + ${problem.b} · ${y} is ${made}, not ${problem.gcd}.` };
  return { right: true, message: "Right, all of it." };
}

export function bezout(a, b) {
  if (!b) return [1, 0];
  const [x, y] = bezout(b, a % b);
  return [y, x - Math.floor(a / b) * y];
}

// -------------------------------------------------- adjacency matrices

const LETTERS = ["A", "B", "C", "D", "E", "F"];

export function multiply(m, n) {
  return m.map((row) => n[0].map((_, j) => row.reduce((sum, x, k) => sum + x * n[k][j], 0)));
}

export function makeMatrix(random) {
  const directed = random(2) === 1;
  const size = 4;
  const pairs = LETTERS.slice(0, size).flatMap((_, i) => LETTERS.slice(0, size).map((__, j) => [i, j]));
  const wanted = directed ? 6 + random(2) : 4 + random(2);
  const edges = shuffle(random, pairs.filter(([i, j]) => (directed ? i !== j : i < j))).slice(0, wanted);
  if (random(3) === 0) {
    const at = random(size);
    edges.push([at, at]);
  }
  const matrix = Array.from({ length: size }, () => Array(size).fill(0));
  for (const [i, j] of edges) {
    matrix[i][j] = 1;
    if (!directed) matrix[j][i] = 1;
  }
  const length = 2 + random(2);
  let power = matrix;
  for (let i = 1; i < length; i++) power = multiply(power, matrix);
  // A count of 0 can be right by accident, so ask about a pair with walks.
  const [from, to] = pick(random, pairs.filter(([i, j]) => power[i][j] > 0));
  return { names: LETTERS.slice(0, size), directed, edges, matrix, power, length, from, to, walks: power[from][to] };
}

export function checkMatrix(problem, { matrix, walks }) {
  const wrong = [];
  let open = false;
  problem.matrix.forEach((row, i) => row.forEach((value, j) => {
    if (Number.isNaN(matrix[i][j])) open = true;
    else if (matrix[i][j] !== value) wrong.push([i, j]);
  }));
  if (wrong.length) {
    const [i, j] = wrong[0];
    const { names, directed } = problem;
    const arrow = directed ? `edges from ${names[i]} to ${names[j]}` : `edges between ${names[i]} and ${names[j]}`;
    return { right: false, wrong, message: `Look at row ${names[i]}, column ${names[j]}. It should be the number of ${i === j ? `loops at ${names[i]}` : arrow}.` };
  }
  if (open) return { right: false, wrong, message: "Everything so far is right. Fill in the rest, with 0 where there is no edge." };
  if (walks !== problem.walks) {
    return { right: false, wrong, message: Number.isNaN(walks) ? "The matrix is right. Now count the walks."
      : `The matrix is right, but not the number of walks. Multiply the matrix by itself until you have its power ${problem.length}, and remember that a walk may repeat vertices and edges.` };
  }
  return { right: true, wrong, message: "Right." };
}

// ---------------------------------------------- minimum spanning trees

export function makeTree(random) {
  const size = 6;
  const names = LETTERS.slice(0, size);
  const order = shuffle(random, names.map((_, i) => i));
  const has = new Set();
  const pairs = [];
  const add = (i, j) => {
    const pair = [Math.min(i, j), Math.max(i, j)];
    if (i === j || has.has(pair.join())) return;
    has.add(pair.join());
    pairs.push(pair);
  };
  for (let i = 1; i < size; i++) add(order[i], order[random(i)]);
  while (pairs.length < 9) add(random(size), random(size));
  // Different weights, so that there is only one right answer.
  const weights = shuffle(random, Array.from({ length: 18 }, (_, i) => i + 1));
  const edges = pairs.map(([i, j], n) => ({ i, j, weight: weights[n] }));
  const method = random(2) ? "Kruskal" : "Prim";
  return { names, edges, method, start: method === "Prim" ? random(size) : null };
}

/** The vertices that `edges` connect to `start`. */
function reached(edges, start) {
  const seen = new Set([start]);
  for (let grew = true; grew;) {
    grew = false;
    for (const { i, j } of edges) {
      if (seen.has(i) !== seen.has(j)) {
        seen.add(i).add(j);
        grew = true;
      }
    }
  }
  return seen;
}

const nameOf = (problem, edge) => problem.names[edge.i] + problem.names[edge.j];

/** The edge that the method takes next after `chosen`, or undefined. */
export function nextEdge(problem, chosen) {
  const inside = problem.method === "Prim" ? reached(chosen, problem.start) : null;
  return problem.edges
    .filter((edge) => !chosen.includes(edge))
    .filter(({ i, j }) => (inside ? inside.has(i) !== inside.has(j) : !reached(chosen, i).has(j)))
    .sort((a, b) => a.weight - b.weight)[0];
}

/** Why `edge` may not be chosen now, or null. */
export function edgeProblem(problem, chosen, edge) {
  const next = nextEdge(problem, chosen);
  if (!next) return "The tree is finished.";
  if (edge === next) return null;
  const name = nameOf(problem, edge);
  if (reached(chosen, edge.i).has(edge.j)) return `${name} would close a circuit.`;
  if (problem.method === "Prim") {
    const inside = reached(chosen, problem.start);
    if (!inside.has(edge.i) && !inside.has(edge.j)) return `${name} does not touch the tree yet. Prim's algorithm grows one tree from ${problem.names[problem.start]}.`;
    return `${name} fits, but a lighter edge also leads out of the tree.`;
  }
  return `${name} fits, but there is a lighter edge that does not close a circuit.`;
}

// ------------------------------------------------------ expected value

function reduced(top, bottom) {
  const by = gcd(top, bottom) || 1;
  return { top: top / by, bottom: bottom / by };
}

export function makeExpected(random) {
  const kind = random(3);
  if (kind === 0) {
    const tickets = pick(random, [20, 25, 40, 50, 100]);
    const first = 10 * (2 + random(8));
    const second = 1 + random(4);
    const prize = 5 * (1 + random(3));
    const cost = 1 + random(4);
    return {
      text: `There are ${tickets} tickets in a raffle. One of them wins $${first}, ${second === 1 ? "one other wins" : `${second} others win`} $${prize}${second === 1 ? "" : " each"}, and the rest win nothing. A ticket costs $${cost}. What is the expected net gain from one ticket, in dollars?`,
      outcomes: [[first - cost, 1], [prize - cost, second], [-cost, tickets - 1 - second]],
      total: tickets,
      answer: reduced(first + second * prize - cost * tickets, tickets),
    };
  }
  if (kind === 1) {
    const sides = pick(random, [6, 8, 10]);
    const win = 3 + random(8);
    const good = 1 + random(sides - 3);
    const lose = 1 + random(4);
    return {
      text: `You roll a fair die with the numbers 1 to ${sides}. If it shows ${good === 1 ? "1" : `${good} or less`}, you win $${win}. Otherwise you lose $${lose}. What is your expected gain, in dollars?`,
      outcomes: [[win, good], [-lose, sides - good]],
      total: sides,
      answer: reduced(win * good - lose * (sides - good), sides),
    };
  }
  const values = shuffle(random, [0, 1, 2, 3, 4, 5, 6, 8, 10]).slice(0, 4).sort((a, b) => a - b);
  const total = 10;
  const shares = [1, 1, 1, 1];
  for (let left = total - 4; left > 0; left--) shares[random(4)]++;
  return {
    text: `A random variable X takes the value ${values.map((value, i) => `${i === 3 ? "and " : ""}${value} with probability ${shares[i]}/${total}`).join(", ")}. What is E(X)?`,
    outcomes: values.map((value, i) => [value, shares[i]]),
    total,
    answer: reduced(values.reduce((sum, value, i) => sum + value * shares[i], 0), total),
  };
}

/** `-7/4`, `1.75` or `3`, as a fraction, or null. */
export function readNumber(text) {
  const match = text.trim().replace(/−/g, "-").replace(/^(-?)\$/, "$1").match(/^(-?\d{1,9})(?:\s*\/\s*(\d{1,9})|(\.\d{1,6}))?$|^(-?)(\.\d{1,6})$/);
  if (!match) return null;
  const [, whole, bottom, decimals, sign, bare] = match;
  if (bottom !== undefined) return Number(bottom) ? reduced(Number(whole), Number(bottom)) : null;
  const digits = (decimals || bare || ".").slice(1);
  return reduced(Number((whole ?? sign) + digits), 10 ** digits.length);
}

export function checkExpected(problem, text) {
  const value = readNumber(text);
  if (!value) return { right: false, message: "Type a number, such as 5/2, -3 or 1.25." };
  const { top, bottom } = problem.answer;
  if (value.top === top && value.bottom === bottom) return { right: true, message: "Right." };
  if (value.top === -top && value.bottom === bottom) return { right: false, message: "The size is right, but not the sign." };
  if (value.top === top * problem.total / bottom && value.bottom === 1) return { right: false, message: "That is the sum of value times count. It still has to be divided by the number of equally likely outcomes." };
  return { right: false, message: "Not yet. Multiply each value by its probability, and add up the results." };
}
