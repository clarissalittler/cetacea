// The practice page. The problems and the rules for checking them are in
// practice-core.js. `#euclid/1234` is one problem, which a link can share.

import {
  bezout, checkEuclid, checkExpected, checkMatrix, checkTable, edgeProblem, makeEuclid, makeExpected, makeMatrix,
  makeTable, makeTree, nextEdge, seeded, showFormula,
} from "./practice-core.js";

const STORE = "cetacea-practice";
const page = document.getElementById("page");

/** Build an element: attributes, event handlers (on…), then children. */
function el(tag, attributes = {}, ...children) {
  const node = tag.startsWith("svg:") ? document.createElementNS("http://www.w3.org/2000/svg", tag.slice(4)) : document.createElement(tag);
  for (const [name, value] of Object.entries(attributes)) {
    if (value === false || value == null) continue;
    if (name.startsWith("on")) node.addEventListener(name.slice(2), value);
    else node.setAttribute(name, value === true ? "" : value);
  }
  node.append(...children.flat(3).filter((child) => child != null && child !== false));
  return node;
}

const numberIn = (input) => (/^\s*[-−]?\d{1,9}\s*$/.test(input.value) ? Number(input.value.replace("−", "-")) : NaN);
const numberBox = (label) => el("input", { type: "text", inputmode: "text", autocomplete: "off", "aria-label": label });
const TF = (value) => (value === null ? "" : value ? "T" : "F");

// Each kind builds the page for a problem and returns {nodes, check,
// solution}. `check` gives {right, message}, and may mark cells.

function tableProblem(problem) {
  const { variables, rows, columns, formula } = problem;
  const cells = rows.map(() => columns.map(() => null));
  const buttons = rows.map((row, i) => columns.map((part, j) => el("button", {
    type: "button", class: "cell",
    onclick: () => {
      cells[i][j] = cells[i][j] === null ? true : cells[i][j] ? false : null;
      label(i, j);
    },
  })));
  const label = (i, j) => {
    const values = variables.map((name) => `${name} ${TF(rows[i][name])}`).join(", ");
    buttons[i][j].textContent = TF(cells[i][j]);
    buttons[i][j].classList.remove("bad");
    buttons[i][j].setAttribute("aria-label", `${showFormula(columns[j])}, when ${values}: ${TF(cells[i][j]) || "empty"}`);
  };
  buttons.forEach((row, i) => row.forEach((_, j) => label(i, j)));
  const verdict = el("fieldset", {}, el("legend", {}, "The formula is"), ["tautology", "contradiction", "neither"].map((word) =>
    el("label", {}, el("input", { type: "radio", name: "verdict", value: word }), word === "neither" ? "neither" : `a ${word}`)));
  return {
    nodes: [
      el("p", {}, "Fill in the truth table for ", el("code", {}, showFormula(formula)), ". Press a cell for T, and again for F."),
      el("div", { class: "scroll" }, el("table", {},
        el("thead", {}, el("tr", {}, variables.map((name) => el("th", { scope: "col" }, name)), columns.map((part) => el("th", { scope: "col" }, showFormula(part))))),
        el("tbody", {}, rows.map((row, i) => el("tr", {}, variables.map((name) => el("td", {}, TF(row[name]))),
          buttons[i].map((button, j) => el("td", { class: j ? null : "start" }, button))))))),
      verdict,
    ],
    check: () => {
      const result = checkTable(problem, { cells, verdict: verdict.querySelector(":checked")?.value });
      buttons.flat().forEach((button) => button.classList.remove("bad"));
      result.wrong.forEach(([i, j]) => buttons[i][j].classList.add("bad"));
      return result;
    },
    solution: () => {
      problem.cells.forEach((row, i) => row.forEach((value, j) => { cells[i][j] = value; label(i, j); }));
      return problem.answer === "neither" ? "The last column has both T and F, so it is neither." : `The last column is all ${problem.answer === "tautology" ? "T" : "F"}, so the formula is a ${problem.answer}.`;
    },
  };
}

function euclidProblem(problem) {
  const lines = [];
  const list = el("div");
  const addLine = () => {
    const n = lines.length + 1;
    const boxes = { a: numberBox(`Line ${n}, number`), b: numberBox(`Line ${n}, divisor`), q: numberBox(`Line ${n}, quotient`), r: numberBox(`Line ${n}, remainder`) };
    lines.push(boxes);
    list.append(el("div", { class: "line" }, boxes.a, "=", boxes.b, "·", boxes.q, "+", boxes.r));
    return boxes;
  };
  addLine();
  const answer = numberBox("The gcd");
  const x = numberBox(`How many times ${problem.a}`);
  const y = numberBox(`How many times ${problem.b}`);
  return {
    nodes: [
      el("p", {}, `Use Euclid's algorithm to find the greatest common divisor of ${problem.a} and ${problem.b}. Each line is `, el("em", {}, "number = divisor · quotient + remainder"), "."),
      list,
      el("button", { type: "button", class: "quiet", onclick: () => { addLine().a.focus(); } }, "Add a line"),
      el("div", { class: "line" }, `gcd(${problem.a}, ${problem.b}) =`, answer),
      el("div", { class: "line" }, `gcd = ${problem.a} ·`, x, `+ ${problem.b} ·`, y),
    ],
    check: () => {
      // Lines left empty at the end are not part of the answer.
      const typed = lines.map((boxes) => Object.values(boxes).some((box) => box.value.trim()));
      const used = lines.slice(0, Math.max(1, typed.lastIndexOf(true) + 1));
      return checkEuclid(problem, {
        rows: used.map((boxes) => Object.fromEntries(Object.entries(boxes).map(([name, box]) => [name, numberIn(box)]))),
        gcd: numberIn(answer), x: numberIn(x), y: numberIn(y),
      });
    },
    solution: () => {
      const [u, v] = bezout(problem.a, problem.b);
      return [
        problem.rows.map(({ a, b, q, r }) => [`${a} = ${b} · ${q} + ${r}`, el("br")]),
        `So the gcd is ${problem.gcd}, and ${problem.gcd} = ${problem.a} · (${u}) + ${problem.b} · (${v}).`,
      ];
    },
  };
}

/** Points on a circle, the first one at the top. */
const around = (count, size = 400, radius = 145) => Array.from({ length: count }, (_, i) => {
  const angle = (2 * Math.PI * i) / count - Math.PI / 2;
  return { x: size / 2 + radius * Math.cos(angle), y: size / 2 + radius * Math.sin(angle) };
});
const vertex = ({ x, y }, name, inside) => [
  el("svg:circle", { cx: x, cy: y, r: 19, class: inside ? "in" : null }), el("svg:text", { x, y }, name)];

function graphFigure({ names, edges, directed }) {
  const points = around(names.length);
  const has = (i, j) => edges.some(([a, b]) => a === i && b === j);
  const lines = edges.map(([i, j]) => {
    const [p, q] = [points[i], points[j]];
    if (i === j) {
      const [dx, dy] = [(p.x - 200) / 145, (p.y - 200) / 145];
      const at = (along, across) => `${p.x + dx * along - dy * across} ${p.y + dy * along + dx * across}`;
      return el("svg:path", { d: `M${at(14, -14)}C${at(62, -34)} ${at(62, 34)} ${at(14, 14)}` });
    }
    const length = Math.hypot(q.x - p.x, q.y - p.y);
    const [ux, uy] = [(q.x - p.x) / length, (q.y - p.y) / length];
    const [x1, y1, x2, y2] = [p.x + 20 * ux, p.y + 20 * uy, q.x - 22 * ux, q.y - 22 * uy];
    // Arrows both ways bend apart, so that they can be told from each other.
    const bend = directed && has(j, i) ? 24 : 0;
    const [cx, cy] = [(x1 + x2) / 2 - uy * bend, (y1 + y2) / 2 + ux * bend];
    return el("svg:path", { d: `M${x1} ${y1}Q${cx} ${cy} ${x2} ${y2}`, "marker-end": directed ? "url(#arrow)" : null });
  });
  const said = edges.map(([i, j]) => names[i] + (directed ? " to " : "") + names[j]).join(", ");
  return el("svg:svg", { class: "figure", viewBox: "0 0 400 400", role: "img", "aria-label": `Graph with edges ${said}` },
    el("svg:defs", {}, el("svg:marker", { id: "arrow", viewBox: "0 0 10 10", refX: 9, refY: 5, markerWidth: 5, markerHeight: 5, orient: "auto" }, el("svg:path", { d: "M0 0L10 5L0 10z" }))),
    lines, names.map((name, i) => vertex(points[i], name)));
}

function matrixProblem(problem) {
  const { names, directed, length, from, to } = problem;
  const boxes = names.map((row) => names.map((column) => numberBox(`Row ${row}, column ${column}`)));
  const walks = numberBox("Number of walks");
  return {
    nodes: [
      el("p", {}, `Write down the adjacency matrix of this ${directed ? "directed " : ""}graph. ${directed ? "The entry in row A and column B is the number of edges from A to B." : "The entry in row A and column B is the number of edges between A and B, and a loop counts once."}`),
      graphFigure(problem),
      el("div", { class: "scroll" }, el("table", {},
        el("thead", {}, el("tr", {}, el("th"), names.map((name) => el("th", { scope: "col" }, name)))),
        el("tbody", {}, names.map((name, i) => el("tr", {}, el("th", { scope: "row" }, name), boxes[i].map((box) => el("td", {}, box))))))),
      el("div", { class: "line" }, `Walks of length ${length} from ${names[from]} to ${names[to]}:`, walks),
    ],
    check: () => {
      const result = checkMatrix(problem, { matrix: boxes.map((row) => row.map(numberIn)), walks: numberIn(walks) });
      boxes.flat().forEach((box) => box.classList.remove("bad"));
      result.wrong.forEach(([i, j]) => boxes[i][j].classList.add("bad"));
      return result;
    },
    solution: () => {
      problem.matrix.forEach((row, i) => row.forEach((value, j) => { boxes[i][j].value = value; boxes[i][j].classList.remove("bad"); }));
      return [`The matrix to the power ${length} has the rows `, el("code", {}, problem.power.map((row) => `[${row.join(" ")}]`).join(" ")),
        `. Its entry in row ${names[from]}, column ${names[to]} is ${problem.walks}, so there ${problem.walks === 1 ? "is 1 walk" : `are ${problem.walks} walks`}.`];
    },
  };
}

function treeProblem(problem, say) {
  const { names, edges, method, start } = problem;
  const points = around(names.length);
  const chosen = [];
  const area = el("div");
  const name = ({ i, j }) => names[i] + names[j];
  const choose = (edge) => {
    if (chosen.includes(edge)) return;
    const why = edgeProblem(problem, chosen, edge);
    if (why) return say({ right: false, message: why });
    chosen.push(edge);
    draw();
    [...area.querySelectorAll("button")].find((button) => button.dataset.edge === name(edge))?.focus();
    if (nextEdge(problem, chosen)) say({ message: `${name(edge)} is right.` });
    else say(current.check());
  };
  const draw = () => {
    const inside = new Set(chosen.flatMap(({ i, j }) => [i, j]).concat(start ?? []));
    const at = ({ i, j }) => ({ x1: points[i].x, y1: points[i].y, x2: points[j].x, y2: points[j].y });
    const label = (edge) => {
      // Between the places where edges of this length cross others.
      const steps = Math.min(edge.j - edge.i, names.length - edge.j + edge.i);
      const along = { 1: .5, 2: .42, 3: .37 }[steps];
      const x = points[edge.i].x * (1 - along) + points[edge.j].x * along;
      const y = points[edge.i].y * (1 - along) + points[edge.j].y * along;
      return [el("svg:rect", { x: x - 12, y: y - 10, width: 24, height: 20, rx: 4 }), el("svg:text", { x, y }, String(edge.weight))];
    };
    area.replaceChildren(
      el("svg:svg", { class: "figure", viewBox: "0 0 400 400", "aria-hidden": "true" },
        edges.map((edge) => el("svg:line", { ...at(edge), class: chosen.includes(edge) ? "chosen" : null })),
        edges.map(label),
        edges.map((edge) => el("svg:line", { ...at(edge), class: "hit", onclick: () => choose(edge) })),
        names.map((letter, i) => vertex(points[i], letter, inside.has(i)))),
      el("div", { class: "edges", role: "group", "aria-label": "Edges" }, [...edges].sort((a, b) => name(a).localeCompare(name(b))).map((edge) =>
        el("button", { type: "button", "data-edge": name(edge), "aria-pressed": String(chosen.includes(edge)), onclick: () => choose(edge) }, `${name(edge)} ${edge.weight}`))),
      chosen.length ? el("p", {}, `Chosen: ${chosen.map(name).join(", ")}. Total weight ${chosen.reduce((sum, { weight }) => sum + weight, 0)}.`) : "");
  };
  draw();
  const current = {
    nodes: [
      el("p", {}, `Find the minimum spanning tree with ${method}'s algorithm${start === null ? "" : `, starting from ${names[start]}`}. Choose the edges in the order in which the algorithm takes them, on the picture or in the list.`),
      area,
    ],
    check: () => (nextEdge(problem, chosen) ? { right: false, message: `${chosen.length} of ${names.length - 1} edges so far. Choose the next one.` } : { right: true, message: "Right. That is the minimum spanning tree." }),
    solution: () => {
      chosen.length = 0;
      for (let next = nextEdge(problem, chosen); next; next = nextEdge(problem, chosen)) chosen.push(next);
      draw();
      return `${method}'s algorithm takes ${chosen.map((edge) => `${name(edge)} (${edge.weight})`).join(", ")}.`;
    },
  };
  return current;
}

function expectedProblem(problem) {
  const answer = numberBox("Your answer");
  const signed = (n) => (n < 0 ? `(${n})` : n);
  return {
    nodes: [el("p", {}, problem.text), el("div", { class: "line" }, "Answer:", answer)],
    check: () => checkExpected(problem, answer.value),
    solution: () => {
      const { top, bottom } = problem.answer;
      return `${problem.outcomes.map(([value, n]) => `${signed(value)} · ${n}/${problem.total}`).join(" + ")} = ${top}${bottom === 1 ? "" : `/${bottom}`}.`;
    },
  };
}

const KINDS = {
  tables: { title: "Truth tables", make: makeTable, show: tableProblem },
  euclid: { title: "Euclid's algorithm", make: makeEuclid, show: euclidProblem },
  matrices: { title: "Adjacency matrices", make: makeMatrix, show: matrixProblem },
  trees: { title: "Spanning trees", make: makeTree, show: treeProblem },
  expected: { title: "Expected value", make: makeExpected, show: expectedProblem },
};

function loadScore() {
  try {
    return JSON.parse(localStorage.getItem(STORE)) || {};
  } catch {
    return {};
  }
}

const score = loadScore();

function showScore(kind) {
  const n = score[kind] || 0;
  document.getElementById("score").textContent = n ? `${n} solved` : "";
}

function addToScore(kind) {
  score[kind] = (score[kind] || 0) + 1;
  try {
    localStorage.setItem(STORE, JSON.stringify(score));
  } catch {
    // The count is only a convenience.
  }
  showScore(kind);
}

function route() {
  const [wanted, given] = location.hash.slice(1).split("/");
  const kind = KINDS[wanted] ? wanted : "tables";
  if (!/^\d{1,9}$/.test(given || "")) {
    history.replaceState(null, "", `#${kind}/${Math.floor(Math.random() * 1e6)}`);
    return route();
  }
  const { title, make, show } = KINDS[kind];
  document.title = `${title} · Practice · Cetacea`;
  document.getElementById("kinds").replaceChildren(...Object.entries(KINDS).map(([id, entry]) =>
    el("a", { href: `#${id}`, "aria-current": id === kind ? "true" : null }, entry.title)));
  showScore(kind);
  const feedback = el("div", { class: "feedback", role: "status" });
  // A problem counts once, and not after looking at the answer.
  let counts = true;
  const say = ({ right, message }) => {
    feedback.className = `feedback ${right ? "good" : right === false ? "warning" : ""}`;
    feedback.textContent = message;
    if (right && counts) {
      counts = false;
      addToScore(kind);
    }
  };
  const { nodes, check, solution } = show(make(seeded(Number(given))), say);
  const answer = el("div", { class: "solution", hidden: true });
  const form = el("form", { onsubmit: (event) => { event.preventDefault(); say(check()); } }, nodes, feedback, answer,
    el("div", { class: "row" },
      kind === "trees" ? null : el("button", { class: "primary" }, "Check"),
      el("button", { type: "button", onclick: () => { location.hash = kind; } }, "New problem"),
      el("button", {
        type: "button", class: "quiet",
        onclick: () => {
          counts = false;
          feedback.className = "feedback";
          feedback.textContent = "";
          answer.replaceChildren(...[solution()].flat(3));
          answer.hidden = false;
        },
      }, "Show the answer")));
  page.replaceChildren(el("h1", {}, title), form,
    el("p", { class: "meta" }, "The address of this page leads back to this problem, so you can share it."));
}

addEventListener("hashchange", route);
route();
