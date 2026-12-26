// The page for the games: Logic and Set Worlds, Number Worlds and Proof
// Worlds. The rules of play are in game-core.js. The levels are in
// sets-data.js, game-data.js and proofs-data.js, which
// scripts/build_game.py writes.

import { GAME as NUMBERS } from "./game-data.js";
import { GAME as PROOFS } from "./proofs-data.js";
import { GAME as SETS } from "./sets-data.js";
import {
  checkLevel, counterexample, holeLines, indexLevels, levelOfTheorem, paperProblem, parameters, playTactic, pretty,
  readProofs, sentenceParts, shuffled, sideOf, writeProofs,
} from "./game-core.js";

const TIME_LIMIT = 15000;
const LAST_GAME = "cetacea-last-game";
const INTRODUCTIONS = {
  sets: "Prove things about *every* object and *some* object, and then about sets, one typed step at a time. If you have played the circuit games, these are the same proofs in words.\n\nThe worlds build on each other from top to bottom. No level is locked, so you can skip one and come back.",
  numbers: "Start with `0`, `succ`, and two equations for `+`. Everything else you know about whole numbers has to be proved, and once you have proved it, you can use it.\n\nThe worlds build on each other from top to bottom. No level is locked, so you can skip one and come back.",
  proofs: "The proofs of the course itself: even and odd integers, divisibility, remainders, recurrences, functions and relations. `arith` does the algebra, so that you can work on the argument.\n\nSome levels ask whether a claim is true. For those you decide, and then prove that you are right. No world is locked.",
};
// First worlds, whose theorems only practice a tactic.
const UNLISTED = ["tutorial", "wires"];
const SYMBOLS = "∀∃¬∧∨→↔∈∉⊆≠≤∩∪∖ᶜ∅×𝒫⋃⋂";

const TACTICS = {
  refl: ["refl", "Finish a goal whose two sides are the same expression."],
  rewrite: ["rewrite h", "Replace the left side of the equation h by its right side. `rewrite <- h` goes the other way, and `rewrite h at h2` changes h2 instead of the goal."],
  induction: ["induction n", "Prove the goal for 0, then for succ(k) with the induction hypothesis ih."],
  exact: ["exact h", "Finish a goal that h states."],
  apply: ["apply h", "Use h, an implication whose conclusion is the goal. What remains is to prove its assumption."],
  intro: ["intro h", "To prove `P → Q`, assume P and call it h. For `∀ x`, take an arbitrary x."],
  have: ["have h2 := h h1", "Give a name to a new fact built from ones you have."],
  cases: ["cases h", "Split into the ways h can hold. On a number, the cases are 0 and succ(k)."],
  contradiction: ["contradiction", "Finish a goal when what you are given is impossible."],
  simp: ["simp [add_assoc]", "Rewrite with the listed equations as often as they apply."],
  decide: ["decide", "Finish a goal about specific numbers by computing it."],
  exists: ["exists 3", "Prove `∃ x` by naming the x."],
  split: ["split", "Prove `P ∧ Q` or `P ↔ Q` in two halves."],
  obtain: ["obtain c hc := h", "From h, which says `∃ c`, get a c and the fact hc about it."],
  left: ["left", "Prove `P ∨ Q` by proving P."],
  right: ["right", "Prove `P ∨ Q` by proving Q."],
  unfold: ["unfold Even", "Replace a defined word by its definition. `unfold Even at h` does it in h."],
};

const SET_TACTICS = {
  refl: ["refl", "Finish an equation whose two sides are the same."],
  cases: ["cases h", "Split `P ∨ Q` or `x ∈ A ∪ B` into its two cases."],
  exists: ["exists a", "Prove `∃ x` or `x ∈ ⋃F` by naming the object or set."],
  obtain: ["obtain x hx := h", "From h, which says `∃ x`, get an x and the fact hx about it."],
  split: ["split", "Prove `P ∧ Q`, `P ↔ Q`, `x ∈ A ∩ B` or `A = B` in two halves."],
  contradiction: ["contradiction", "Finish a goal when what you are given is impossible, such as `x ∈ ∅`."],
  by_contra: ["by_contra h", "Assume that the goal is false, call that h, and prove `False`."],
  by_cases: ["by_cases h : x ∈ A", "Make two goals: in one of them the statement is true, and in the other it is false."],
};

const PROOF_TACTICS = {
  ...SET_TACTICS,
  arith: ["arith", "Finish an equation or inequality that follows by algebra from what you are given."],
  apply: ["apply h", "Use h, an implication or a theorem whose conclusion is the goal. What remains is to prove its assumptions."],
  exists: ["exists 2 * k", "Prove `∃ x` by naming the x. This also works on `Even`, `Odd` and `Divides`."],
  obtain: ["obtain k hk := h", "From h, which says `∃ k`, get a k and the fact hk about it. This also works on `Even`, `Odd` and `Divides`."],
  split: ["split", "Prove `P ∧ Q` or `P ↔ Q` in two halves."],
  cases: ["cases h", "Split `P ∨ Q` into its two cases. On a natural number, the cases are 0 and succ(k)."],
  have: ["have h : P", "Prove a fact P first, and then use it under the name h. `have h := h1 x` names a fact that you already have."],
  rewrite: ["rewrite h", "Replace the left side of the equation h by its right side. `rewrite <- h` goes the other way, `rewrite all h` does it everywhere, and `rewrite h at h2` changes h2."],
  refl: ["refl", "Finish an equation whose two sides are the same once definitions are worked out."],
  strong_induction: ["strong_induction n with ih", "Prove the goal for n, with ih saying that it holds for every smaller number."],
  show: ["show P", "Write the goal as P, when P is the same thing with definitions unfolded."],
};

const $ = (id) => document.getElementById(id);
const page = $("page");

/** Build an element: attributes, event handlers (on…), then children. */
function el(tag, attributes = {}, ...children) {
  const node = document.createElement(tag);
  for (const [name, value] of Object.entries(attributes)) {
    if (value === false || value == null) continue;
    if (name.startsWith("on")) node.addEventListener(name.slice(2), value);
    else node.setAttribute(name, value === true ? "" : value);
  }
  node.append(...children.flat().filter((child) => child != null && child !== false));
  return node;
}

// ---------------------------------------------------------------- text

/** A formula for the page. Code fonts draw `ᶜ` tiny and `⋃` like a U. */
function math(formula) {
  return pretty(formula).split(/(ᶜ+|[⋃⋂])/).filter(Boolean).map((part) => {
    if (part.startsWith("ᶜ")) return el("span", { class: "raised" }, part);
    return /[⋃⋂]/.test(part) ? el("span", { class: "big" }, part) : part;
  });
}

/** `code`, **bold** and *emphasis* in a line of level text. */
function inline(text) {
  return text.split(/(`[^`]+`|\*\*[^*]+\*\*|\*[^*\s][^*]*\*)/).filter(Boolean).map((part) => {
    if (/^`.+`$/s.test(part)) return el("code", {}, math(part.slice(1, -1)));
    if (/^\*\*.+\*\*$/s.test(part)) return el("strong", {}, part.slice(2, -2));
    if (/^\*.+\*$/s.test(part)) return el("em", {}, part.slice(1, -1));
    return part;
  });
}

/** The Markdown the level files use: paragraphs, bullets, code blocks. */
function prose(text) {
  const blocks = text.split(/\n{2,}/).filter((block) => block.trim());
  return el("div", { class: "prose" }, blocks.map((block) => {
    if (/^ {4}/.test(block)) return el("pre", {}, el("code", {}, block.replace(/^ {4}/gm, "")));
    if (block.startsWith("- ")) {
      return el("ul", {}, block.split(/\n(?=- )/).map((item) => el("li", {}, inline(item.slice(2)))));
    }
    return el("p", {}, inline(block));
  }));
}

function announce(message) {
  $("notice").textContent = message;
  $("notice").hidden = !message;
}

// ------------------------------------------------------------ progress

function loadStore(key) {
  try {
    const saved = JSON.parse(localStorage.getItem(key));
    if (saved && typeof saved.levels === "object") return { name: "", ...saved };
  } catch (error) {
    console.warn("cetacea: could not read saved progress", error);
  }
  return { name: "", levels: {} };
}

const games = [SETS, NUMBERS, PROOFS].map((data) => {
  const key = `cetacea-${data.file.replace(".ctea", "")}`;
  return {
    data,
    key,
    levels: indexLevels(data),
    worldById: new Map(data.worlds.map((world) => [world.id, world])),
    store: loadStore(key),
  };
});

/** The game on the page. */
let game = games[0];
const gameOf = (id) => games.find(({ levels }) => levels.has(id));

/**
 * What is remembered of a level: {draft, proof, hints, paper}. When the
 * level asks whether a claim is true, `side` is what the player says,
 * "true" or "false", `provedSide` is the side of the finished `proof`,
 * and `draftFalse` is the draft of a proof that the claim is false.
 */
function record(id) {
  return gameOf(id).store.levels[id] || {};
}

function remember(id, changes) {
  const { store } = gameOf(id);
  store.levels[id] = { ...record(id), ...changes };
  persist(gameOf(id));
}

function persist({ key, store }) {
  try {
    localStorage.setItem(key, JSON.stringify(store));
  } catch {
    announce("This browser is not keeping your progress. Use “Save proofs” before you leave.");
  }
  showScore();
}

const draftKey = (side) => (side === "false" ? "draftFalse" : "draft");
const isSolved = (id) => Boolean(record(id).proof);
/** The finished proofs by theorem name, which says the side of a claim. */
const solvedProofs = () => new Map([...game.levels.values()].filter(({ id }) => isSolved(id))
  .map((level) => [sideOf(level, record(level.id).provedSide !== "false").id, record(level.id).proof]));

function showScore() {
  $("score").textContent = `${solvedProofs().size} of ${game.levels.size} levels`;
}

// ------------------------------------------------------------- checker

let worker = null;
let requests = new Map();
let nextRequest = 1;

function restart(reason) {
  worker?.terminate();
  worker = null;
  for (const { reject, timer } of requests.values()) {
    clearTimeout(timer);
    reject(new Error(reason));
  }
  requests = new Map();
}

function check(source, options) {
  if (!worker) {
    worker = new Worker("./worker.js");
    worker.onmessage = ({ data }) => {
      const request = requests.get(data.id);
      if (!request) return;
      requests.delete(data.id);
      clearTimeout(request.timer);
      if (data.error) {
        request.reject(new Error(data.error));
        // A trap leaves the checker's memory in an unknown state.
        restart("the checker had to restart; try that again");
      } else {
        request.resolve(data.result);
      }
    };
    worker.onerror = () => restart("the checker could not be loaded; reload the page");
  }
  const id = nextRequest++;
  return new Promise((resolve, reject) => {
    const timer = setTimeout(() => restart("that took too long to check"), TIME_LIMIT);
    requests.set(id, { resolve, reject, timer });
    worker.postMessage({ id, kind: "analyze", source, options });
  });
}

// ----------------------------------------------------------------- map

const worldDone = (world) => world.levels.every((level) => isSolved(level.id));

function depth(world) {
  return world.needs.length ? 1 + Math.max(...world.needs.map((id) => depth(game.worldById.get(id)))) : 0;
}

function levelDots(world, current) {
  return el("ol", { class: "dots", "aria-label": `Levels of ${world.title}` }, world.levels.map((level, i) => {
    const { proof, draft, draftFalse } = record(level.id);
    const status = proof ? "solved" : draft || draftFalse ? "started" : "";
    return el("li", {}, el("a", {
      href: `#${level.id}`,
      class: status,
      title: level.title,
      "aria-label": `Level ${i + 1}: ${level.title}${status ? ` (${status})` : ""}`,
      "aria-current": level.id === current ? "page" : null,
    }, proof ? "✓" : String(i + 1)));
  }));
}

function worldCard(world) {
  const ready = world.needs.every((id) => worldDone(game.worldById.get(id)));
  const status = worldDone(world) ? "finished" : ready ? "ready" : "";
  const needs = world.needs.map((id) => game.worldById.get(id).title).join(" and ");
  return el("section", { class: `world ${status}`, "data-world": world.id },
    el("h2", {}, world.title),
    el("p", { class: "meta" }, worldDone(world) ? "Finished" : needs ? `Builds on ${needs}` : "Start here"),
    levelDots(world));
}

function drawPaths() {
  const area = page.querySelector(".worlds");
  if (!area) return;
  const svg = area.querySelector("svg");
  const box = area.getBoundingClientRect();
  svg.replaceChildren();
  for (const world of game.data.worlds) {
    for (const id of world.needs) {
      // A path past a whole row would run behind its cards.
      if (depth(world) - depth(game.worldById.get(id)) > 1) continue;
      const from = area.querySelector(`[data-world="${id}"]`).getBoundingClientRect();
      const to = area.querySelector(`[data-world="${world.id}"]`).getBoundingClientRect();
      const [x1, y1] = [from.x + from.width / 2 - box.x, from.bottom - box.y];
      const [x2, y2] = [to.x + to.width / 2 - box.x, to.top - box.y];
      const middle = (y1 + y2) / 2;
      const path = document.createElementNS("http://www.w3.org/2000/svg", "path");
      path.setAttribute("d", `M${x1} ${y1}C${x1} ${middle} ${x2} ${middle} ${x2} ${y2}`);
      if (worldDone(game.worldById.get(id))) path.setAttribute("class", "open");
      svg.append(path);
    }
  }
}

function showMap() {
  const tiers = [];
  for (const world of game.data.worlds) (tiers[depth(world)] ||= []).push(world);
  const next = [...game.levels.values()].find((level) => !isSolved(level.id));
  const svg = document.createElementNS("http://www.w3.org/2000/svg", "svg");
  svg.setAttribute("aria-hidden", "true");
  document.title = `${game.data.title} · Cetacea`;
  page.replaceChildren(el("div", { class: "map" },
    el("h1", {}, game.data.title),
    prose(INTRODUCTIONS[game.data.id]),
    next && el("a", { class: "primary button", href: `#${next.id}` },
      `${solvedProofs().size ? "Continue" : "Start"}: ${next.world.title}, level ${next.number}`),
    el("div", { class: "worlds" }, svg, tiers.map((tier) => el("div", { class: "tier" }, tier.map(worldCard))))));
  drawPaths();
}

// --------------------------------------------------------------- level

/** The level on the page, or null on the map. */
let play = null;

async function showLevel(level) {
  const saved = record(level.id);
  // `target` is the side of the level that is being proved. A claim has
  // none until the player says whether it is true.
  const side = level.disproof ? saved.side : "true";
  const target = side && sideOf(level, side === "true");
  const proof = (saved.provedSide || "true") === side && saved.proof;
  const body = saved[draftKey(side)] || proof || "sorry";
  play = { level, side, target, body, state: null, active: 0, undo: [], typed: [], recall: 0, asText: false, busy: false };
  const mine = play;
  document.title = `${level.title} · ${game.data.title}`;
  const ordered = [...game.levels.values()];
  const [before, after] = [ordered[level.position - 1], ordered[level.position + 1]];

  mine.hints = el("section", { class: "hints", "aria-label": "Hints" });
  mine.sheet = el("div");
  mine.feedback = el("div", { class: "feedback", role: "status" });
  mine.script = el("div", { class: "script" });
  mine.input = el("input", {
    "aria-label": "Next tactic", placeholder: "type a tactic", autocomplete: "off", autocapitalize: "off", spellcheck: "false", onkeydown: recall,
  });
  mine.command = el("form", { class: "command", onsubmit: submit }, mine.input, el("button", { class: "primary" }, "Run"));
  mine.symbols = symbolKeys(level);
  page.replaceChildren(el("div", { class: "level" },
    el("section", { class: "lesson", "aria-label": "Lesson" },
      el("div", { class: "meta" }, `${level.world.title}, level ${level.number} of ${level.world.levels.length}`),
      el("h1", {}, level.title),
      levelDots(level.world, level.id),
      level.number === 1 && level.world.intro && prose(level.world.intro),
      prose(level.intro),
      mine.hints,
      el("p", { class: "row" },
        before && el("a", { href: `#${before.id}` }, "Previous"),
        after && el("a", { href: `#${after.id}` }, "Next"))),
    el("section", { class: "bench", "aria-label": "Your proof" },
      statement(mine),
      mine.sheet, mine.command, mine.symbols, mine.feedback, mine.script),
    shelf(level)));
  showHints();
  await refresh(mine);
  if (play === mine && matchMedia("(pointer: fine)").matches) mine.input.focus({ preventScroll: true });
}

function statement({ level, target }) {
  if (!level.disproof) {
    return el("div", { class: "statement" }, el("h2", {}, "Theorem"), el("code", {}, math(level.statement)));
  }
  const formula = (text) => el("code", {}, math(text.slice(text.indexOf(":") + 1).trim()));
  const choice = (side, says, task, text) => el("button", {
    type: "button", class: "side", "aria-pressed": String(Boolean(target) && target.statement === text), onclick: () => takeSide(side),
  }, el("strong", {}, says), el("span", { class: "meta" }, task), formula(text));
  return el("div", { class: "statement" },
    el("h2", {}, "True or false?"),
    el("code", {}, math(level.statement.slice(level.id.length).trim().replace(/^:\s*/, ""))),
    el("div", { class: "sides", role: "group", "aria-label": "Your answer" },
      choice("true", "True", "Prove", level.statement),
      choice("false", "False", "Prove instead", level.disproof)));
}

/** Work on one side of a claim. Each side keeps its own draft. */
async function takeSide(side) {
  if (play.busy || play.side === side) return;
  remember(play.level.id, { side });
  await showLevel(play.level);
  if (!play.target) return;
  page.querySelector(`.side[aria-pressed="true"]`)?.scrollIntoView({ block: "nearest" });
}

/** Buttons for the symbols of this level that a keyboard doesn't have. */
function symbolKeys(level) {
  const used = game.data.options.symbols ? [...SYMBOLS].filter((symbol) =>
    level.statement.includes(symbol) || (symbol === "∈" && level.statement.includes(": Set"))) : [];
  return el("div", { class: "symbols", role: "group", "aria-label": "Insert a symbol", hidden: !used.length }, used.map((symbol) =>
    el("button", { type: "button", "aria-label": symbol, onclick: () => insertText(symbol) }, math(symbol))));
}

function showHints() {
  const { level, hints } = play;
  const shown = Math.min(record(level.id).hints || 0, level.hints.length);
  hints.replaceChildren(...[
    shown > 0 && el("h2", {}, "Hints"),
    shown > 0 && el("ol", {}, level.hints.slice(0, shown).map((hint) => el("li", {}, prose(hint)))),
    shown < level.hints.length && el("button", {
      type: "button",
      onclick: () => {
        remember(level.id, { hints: shown + 1 });
        showHints();
        play.hints.querySelector("button")?.focus();
      },
    }, shown ? "Another hint" : "Show a hint"),
  ].filter(Boolean));
}

/** Check the whole proof again and redraw. */
async function refresh(mine) {
  if (!mine.target) {
    mine.command.hidden = mine.symbols.hidden = true;
    mine.sheet.replaceChildren(el("p", { class: "meta" }, "Decide whether the claim is true. You can change your mind at any time, and nothing here tells you if you are on the wrong track: a proof that will not come may be a sign."));
    return;
  }
  try {
    mine.state = await checkLevel(check, game.data, game.levels, mine.target, mine.body);
  } catch (error) {
    if (play === mine) complain({ message: error.message, notes: [] });
    return;
  }
  if (play !== mine) return;
  // Only text can hold a proof that does not check.
  if (mine.state.errors.length) mine.asText = true;
  draw();
}

function accept(body, state) {
  play.body = body;
  play.state = state;
  const { level: { id, disproof }, side } = play;
  if (!state.passed) remember(id, { [draftKey(side)]: body === "sorry" ? null : body });
  else remember(id, { proof: body, [draftKey(side)]: null, ...(disproof ? { provedSide: side } : {}) });
}

function complain(problem, kind = "error") {
  const { feedback } = play;
  feedback.className = `feedback ${kind}`;
  feedback.replaceChildren(el("div", {}, inline(problem.message)));
  if (problem.notes.length) feedback.append(el("ul", {}, problem.notes.map((note) => el("li", {}, inline(note)))));
}

function draw() {
  const { state, feedback, asText } = play;
  feedback.className = "feedback";
  feedback.replaceChildren();
  play.command.hidden = asText || state.passed;
  play.symbols.hidden = state.passed || !play.symbols.children.length;
  play.active = Math.max(0, Math.min(play.active, state.holes.length - 1));
  drawSheet();
  drawScript();
  if (asText && state.errors.length) complain(state.errors[0]);
  else if (!state.passed) warnIfFalse(play, play.body);
}

/** Say so when an earlier step has made the open goal impossible. */
async function warnIfFalse(mine, body) {
  const hole = mine.state.holes[mine.active];
  // That a claim is false is not for the page to say.
  if (!hole || (mine.level.disproof && (mine.side === "true" || body === "sorry"))) return;
  const values = await counterexample(check, game.data, game.levels, mine.target, body, hole).catch(() => null);
  if (values && play === mine && mine.body === body && mine.state.holes[mine.active] === hole) {
    complain({ message: `This goal is false when ${values}, so it can't be proved from here. Undo and try a different step.`, notes: [] }, "warning");
  }
}

/** `Nat`, `Set Obj`, `Obj → Prop`: a type, not something assumed. */
const IS_TYPE = /^(?:(?:Nat|Int|Obj|Set|Prop|Type|A|B|C)\b|[\s()→]|->)+$/;

function goalView(level, goal) {
  const text = [goal.target, ...goal.hyps.map(([, formula]) => formula)].join(" ");
  const mentioned = (name) => new RegExp(`(^|[^\\w'])${name}($|[^\\w'])`).test(text);
  const introduced = new Set(goal.vars.map((entry) => entry.split(":")[0].trim()));
  const fixed = parameters(level.statement)
    .filter(({ type }) => IS_TYPE.test(type))
    .map(({ names, type }) => ({ names: names.filter((name) => mentioned(name) && !introduced.has(name)), type }))
    .filter(({ names }) => names.length)
    .map(({ names, type }) => `${names.join(", ")} : ${pretty(type)}`);
  const variables = [...fixed, ...goal.vars];
  const insert = (name) => el("button", { type: "button", title: `Insert ${name}`, onclick: () => insertText(name) }, name);
  return el("div", { class: "sheet" },
    (variables.length || goal.hyps.length) > 0 && el("h2", {}, "Given"),
    (variables.length || goal.hyps.length) > 0 && el("ul", { class: "given" },
      variables.length > 0 && el("li", { class: "meta" }, variables.join("; ")),
      goal.hyps.map(([name, formula]) => el("li", {}, insert(name), ": ", math(formula)))),
    el("h2", {}, "Goal"),
    el("p", { class: "target" }, math(goal.target)));
}

/** In text mode, the goal where checking stopped. */
function stoppedGoal(state) {
  const line = state.errors.length ? state.errors[0].line : Infinity;
  const done = state.steps.filter((step) => step.line < line && step.after.length);
  return done.length ? done[done.length - 1].after[0] : state.initial[0];
}

function drawSheet() {
  const { state, level, sheet, active } = play;
  if (state.passed) {
    sheet.replaceChildren(solvedCard());
    return;
  }
  const { holes } = state;
  const goal = holes.length ? holes[active].goal : stoppedGoal(state);
  sheet.replaceChildren(...[
    holes.length > 1 && el("div", { class: "goal-tabs row", role: "group", "aria-label": "Open goals" }, holes.map((hole, i) =>
      el("button", { type: "button", "aria-pressed": String(i === active), onclick: () => selectHole(i) }, `Goal ${i + 1} of ${holes.length}`))),
    goal && goalView(play.target, goal),
  ].filter(Boolean));
}

function solvedCard() {
  const { level, state } = play;
  const next = [...game.levels.values()][level.position + 1];
  const nextGame = games[games.indexOf(game) + 1];
  return el("div", { class: "solved-card", tabindex: "-1" },
    el("h2", {}, "Level complete"),
    level.done && prose(level.done),
    el("details", { class: "words" },
      el("summary", {}, "Your proof in words"),
      state.paper.map(({ depth, text }) => el("p", { style: `margin-left: ${1.3 * depth}rem` }, inline(text))),
      el("p", { class: "meta" }, "This is your proof, sentence by sentence. On paper you could leave out what a reader sees at once.")),
    level.paper && paperExercise(level),
    el("div", { class: "row" },
      next
        ? el("button", { class: "primary", onclick: () => { location.hash = next.id; } },
          next.world === level.world ? "Next level" : `On to ${next.world.title}`)
        : nextGame
          ? el("button", { class: "primary", onclick: () => { location.hash = nextGame.data.id; } }, `On to ${nextGame.data.title}`)
          : el("strong", {}, "That was the last level."),
      el("button", { class: "quiet", onclick: () => { location.hash = game.data.id; } }, "Map")));
}

/** Sentences of a written proof to pick, order and complete. */
function paperExercise(level) {
  const { paper } = level;
  const order = shuffled(paper.length, level.id);
  let placed = record(level.id).paper ? paper.map((sentence, index) => ({
    index, picks: sentenceParts(sentence).filter((part) => part.choices).map(({ choices }) => choices[0]),
  })) : [];
  const box = el("details", { class: "words paper", open: true });
  const said = el("p", { class: "feedback", role: "status" });
  const words = ({ index, picks }, live) => {
    let blank = 0;
    return sentenceParts(paper[index]).flatMap((part) => {
      if (!part.choices) return inline(part);
      const i = blank++;
      if (!live) return el("span", { class: "blank" }, "…");
      return el("select", {
        "aria-label": "Choose what belongs here",
        onchange: (event) => { picks[i] = event.target.value; say(""); },
      }, el("option", { value: "" }, "choose"), shuffled(part.choices.length, level.id + i).map((n) =>
        el("option", { value: part.choices[n], selected: picks[i] === part.choices[n] }, pretty(part.choices[n].replaceAll("`", "")))));
    });
  };
  const say = (text, kind = "error") => {
    said.className = text ? `feedback ${kind}` : "feedback";
    said.replaceChildren(...inline(text));
  };
  const redraw = (focus) => {
    const left = order.filter((index) => !placed.some((item) => item.index === index));
    box.replaceChildren(
      el("summary", {}, "Write it on paper"),
      el("p", { class: "meta" }, "Put a written proof together: add the sentences in order, and fill in the blanks."),
      el("ol", { class: "written" }, placed.map((item, at) => el("li", {}, el("span", {}, words(item, true)),
        el("button", {
          type: "button", class: "quiet", "aria-label": `Take out sentence ${at + 1}`,
          onclick: () => { placed.splice(at, 1); say(""); redraw(); },
        }, "Remove")))),
      left.length ? el("ul", { class: "sentences" }, left.map((index) => el("li", {}, el("button", {
        type: "button",
        onclick: () => { placed.push({ index, picks: [] }); say(""); redraw(true); },
      }, words({ index, picks: [] }, false))))) : "",
      said,
      el("div", { class: "row" },
        el("button", { type: "button", disabled: !placed.length, onclick: grade }, "Check"),
        el("button", { type: "button", class: "quiet", disabled: !placed.length, onclick: () => { placed = []; say(""); redraw(); } }, "Clear")));
    if (focus) (box.querySelector(".written li:last-child select") || box.querySelector(".sentences button, .row button"))?.focus();
  };
  const grade = () => {
    const problem = paperProblem(paper, placed);
    if (!problem) {
      remember(level.id, { paper: true });
      say("That is a complete proof. This is what to hand in when an assignment says “prove”.", "good");
    } else if (problem.missing) say(`These ${problem.at} sentences are right so far. The proof is not finished yet.`, "warning");
    else if (problem.blank >= 0) say(`Sentence ${problem.at + 1} belongs there, but what you chose for a blank in it is not right.`);
    else say(problem.at ? `The proof goes wrong at sentence ${problem.at + 1}: something else has to be said there.` : "A proof starts with what is given.");
  };
  redraw();
  return box;
}

function drawScript() {
  const { body, state, script, asText, active } = play;
  const tools = el("div", { class: "row" },
    el("button", { type: "button", class: "quiet", onclick: undo, disabled: !play.undo.length }, "Undo"),
    el("button", { type: "button", class: "quiet", onclick: startOver, disabled: body === "sorry" }, "Start over"),
    el("button", { type: "button", class: "quiet", onclick: toggleText }, asText ? "Type one step at a time" : "Edit as text"));
  let view;
  if (asText) {
    view = el("textarea", { "aria-label": "Proof text", spellcheck: "false", autocapitalize: "off", oninput: editText, onkeydown: indentKeys });
    view.value = body;
  } else {
    const holes = holeLines(body);
    view = el("pre", {}, body.split("\n").flatMap((line, i) => {
      const n = holes.indexOf(i);
      if (n < 0) return [...math(line), "\n"];
      return [line.match(/^\s*/)[0], el("button", {
        type: "button", class: "hole", "aria-pressed": String(n === active), onclick: () => selectHole(n),
      }, holes.length > 1 ? `goal ${n + 1}` : "to prove"), "\n"];
    }));
  }
  script.replaceChildren(el("h2", {}, "Proof"), view, tools);
  if (state.passed) tools.append(el("span", { class: "ok" }, "Checked"));
}

function selectHole(i) {
  play.active = i;
  draw();
  if (!play.asText) play.input.focus();
}

async function submit(event) {
  event.preventDefault();
  const mine = play;
  const typed = mine.input.value;
  const hole = mine.state?.holes[mine.active];
  if (mine.busy || !hole) return;
  mine.busy = true;
  try {
    const result = await playTactic(check, game.data, game.levels, mine.target, mine.body, hole, typed);
    if (play !== mine) return;
    if (result.error) {
      complain(result.error);
      return;
    }
    mine.undo.push(mine.body);
    if (typed.trim() !== mine.typed[mine.typed.length - 1]) mine.typed.push(typed.trim());
    mine.recall = mine.typed.length;
    mine.input.value = "";
    accept(result.body, result.state);
    draw();
    if (result.state.passed) finishLevel();
  } catch (error) {
    if (play === mine) complain({ message: error.message, notes: [] });
  } finally {
    mine.busy = false;
  }
}

function finishLevel() {
  page.querySelector(".lesson .dots").replaceWith(levelDots(play.level.world, play.level.id));
  play.sheet.querySelector(".primary")?.focus();
}

/** Up and down go through the tactics typed on this level. */
function recall(event) {
  const step = { ArrowUp: -1, ArrowDown: 1 }[event.key];
  if (!step || !play.typed.length) return;
  event.preventDefault();
  play.recall = Math.max(0, Math.min(play.typed.length, play.recall + step));
  play.input.value = play.typed[play.recall] || "";
}

async function undo() {
  if (!play.undo.length) return;
  play.body = play.undo.pop();
  remember(play.level.id, { [draftKey(play.side)]: play.body === "sorry" ? null : play.body });
  play.asText = false;
  await refresh(play);
  if (!play.asText) play.input.focus();
}

async function startOver() {
  play.undo.push(play.body);
  play.body = "sorry";
  play.active = 0;
  play.asText = false;
  remember(play.level.id, { [draftKey(play.side)]: null });
  await refresh(play);
  play.input.focus();
}

async function toggleText() {
  if (play.asText && play.state.errors.length) {
    complain({ message: "This text does not check yet. Fix it, or use Undo to go back.", notes: [] });
    return;
  }
  if (!play.asText) play.undo.push(play.body);
  play.asText = !play.asText;
  draw();
  (play.asText ? play.script.querySelector("textarea") : play.input).focus();
}

let editTimer = 0;
function editText(event) {
  const mine = play;
  mine.body = event.target.value;
  clearTimeout(editTimer);
  editTimer = setTimeout(async () => {
    if (play !== mine) return;
    const body = mine.body;
    const state = await checkLevel(check, game.data, game.levels, mine.target, body).catch((error) => ({
      errors: [{ message: error.message, notes: [], line: 0 }], steps: [], holes: [], initial: [], passed: false,
    }));
    if (play !== mine || mine.body !== body) return;
    accept(body, state);
    // Keep the text box and its cursor; redraw what is around it.
    mine.feedback.className = "feedback";
    mine.feedback.replaceChildren();
    mine.active = 0;
    drawSheet();
    if (state.errors.length) complain(state.errors[0]);
    if (state.passed) page.querySelector(".lesson .dots").replaceWith(levelDots(mine.level.world, mine.level.id));
  }, 350);
}

/** Enter keeps the indentation of the line above. */
function indentKeys(event) {
  if (event.key !== "Enter" || event.isComposing) return;
  event.preventDefault();
  const box = event.target;
  const line = box.value.slice(0, box.selectionStart).split("\n").pop();
  const spaces = line.match(/^\s*/)[0] + (/(=>|\bwith)\s*$/.test(line) && line.includes("=>") ? "    " : "");
  box.setRangeText(`\n${spaces}`, box.selectionStart, box.selectionEnd, "end");
  box.dispatchEvent(new Event("input"));
}

function insertText(name) {
  const box = play.asText ? play.script.querySelector("textarea") : play.input;
  if (!box || !play.state || play.state.passed) return;
  const before = box.value.slice(0, box.selectionStart);
  const space = before && !/[\s([{]$/.test(before) && name !== "ᶜ" ? " " : "";
  box.setRangeText(space + name, box.selectionStart, box.selectionEnd, "end");
  if (play.asText) box.dispatchEvent(new Event("input"));
  box.focus();
}

// ----------------------------------------------------------- inventory

function shelf(level) {
  const { tactics, theorems } = level.available;
  const badge = (list, name) => list.includes(name) && el("span", { class: "new" }, "new");
  const tacticItem = (name) => {
    const special = { sets: SET_TACTICS, proofs: PROOF_TACTICS }[game.data.id] || {};
    const [form, meaning] = special[name] || TACTICS[name] || [name, ""];
    return el("li", {}, el("button", { type: "button", class: "item", onclick: () => insertText(name) },
      el("strong", {}, form), badge(level.tactics, name), el("span", { class: "what" }, inline(meaning))));
  };
  const theoremItem = (name, statement, isNew) =>
    el("li", { "data-search": `${name} ${pretty(statement)}`.toLowerCase() },
      el("button", { type: "button", class: "item theorem", onclick: () => insertText(name) },
        el("strong", {}, name), isNew, el("span", { class: "what" }, math(statement))));

  const given = game.data === NUMBERS ? "From the definitions" : "From the library";
  const groups = [[given, theorems.map((name) =>
    theoremItem(name, game.data.library[name], badge(level.theorems, name)))]];
  for (const world of game.data.worlds) {
    const usable = world.levels.filter((other) => level.available.levels.includes(other.id));
    if (usable.length && !UNLISTED.includes(world.id)) {
      groups.push([world.title, usable.map((other) =>
        theoremItem(other.id, other.statement.slice(other.id.length).trim(), false))]);
    } else if (usable.some((other) => other.id === "succ_eq_add_one")) {
      const other = game.levels.get("succ_eq_add_one");
      groups[0][1].push(theoremItem(other.id, other.statement.slice(other.id.length).trim(), false));
    }
  }
  const lists = groups.filter(([, items]) => items.length).map(([title, items]) =>
    el("details", { open: title === level.world.title || title === given },
      el("summary", {}, title), el("ul", {}, items)));
  const count = groups.reduce((total, [, items]) => total + items.length, 0);
  const search = el("input", {
    type: "search", placeholder: "Find a theorem", "aria-label": "Find a theorem", hidden: count < 12,
    oninput: () => {
      const words = search.value.toLowerCase().split(/\s+/).filter(Boolean);
      lists.forEach((list) => {
        const items = [...list.querySelectorAll("li")];
        items.forEach((item) => { item.hidden = !words.every((word) => item.dataset.search.includes(word)); });
        list.hidden = items.every((item) => item.hidden);
        if (words.length) list.open = true;
      });
    },
  });
  return el("aside", { class: "shelf", "aria-label": "Tactics and theorems" },
    el("section", {}, el("h2", {}, "Tactics"), el("ul", {}, tactics.map(tacticItem))),
    count > 0 && el("section", {}, el("h2", {}, "Theorems"), search, lists),
    level.locks.length > 0 && el("p", { class: "meta" }, "Not allowed on this level: ", inline(level.locks.map((name) => `\`${name}\``).join(", ")), "."));
}

// ------------------------------------------------------ saving to files

$("saveButton").addEventListener("click", () => {
  const { size } = solvedProofs();
  $("saveSummary").textContent = size
    ? `The file will hold your proofs of ${size} level${size === 1 ? "" : "s"}.`
    : "You have not finished a level yet, so there is nothing to save.";
  $("playerName").value = game.store.name || games.find(({ store }) => store.name)?.store.name || "";
  $("saveDialog").querySelector("[value=save]").disabled = !size;
  $("saveDialog").returnValue = "";
  $("saveDialog").showModal();
});

$("saveDialog").addEventListener("close", () => {
  if ($("saveDialog").returnValue !== "save") return;
  game.store.name = $("playerName").value.trim();
  persist(game);
  const text = writeProofs(game.data, game.levels, solvedProofs(), game.store.name);
  const link = el("a", {
    href: URL.createObjectURL(new Blob([text], { type: "text/plain" })),
    download: game.data.file,
  });
  link.click();
  setTimeout(() => URL.revokeObjectURL(link.href), 10000);
});

$("openButton").addEventListener("click", () => $("openFile").click());

$("openFile").addEventListener("change", async () => {
  const [file] = $("openFile").files;
  $("openFile").value = "";
  if (!file) return;
  announce("Checking the proofs in that file…");
  const proofs = [...readProofs(await file.text())].flatMap(([name, body]) => {
    const found = games.map((entry) => ({ entry, ...levelOfTheorem(entry.levels, name) })).find(({ level }) => level);
    return found ? [{ ...found, name, body }] : [];
  });
  let added = 0;
  const rejected = [];
  try {
    for (const { entry: { data, levels }, level, holds, name, body } of proofs) {
      if (/^sorry\b/.test(body)) continue;
      const state = await checkLevel(check, data, levels, sideOf(level, holds), body);
      if (!state.passed) rejected.push(name);
      else if (!isSolved(level.id)) {
        const side = String(holds);
        remember(level.id, { proof: body, ...(level.disproof ? { side, provedSide: side } : {}) });
        added++;
      }
    }
  } catch (error) {
    announce(`The file could not be read: ${error.message}.`);
    return;
  }
  route();
  announce(!proofs.length ? "That file has no proofs from these games."
    : `Added ${added} level${added === 1 ? "" : "s"} that you had not finished in this browser.${rejected.length ? ` These did not check: ${rejected.join(", ")}.` : ""}`);
});

// -------------------------------------------------------------- routing

/** `#numbers`, `#sets` and `#proofs` are the maps, and `#zero_add` is a level. */
function route() {
  play = null;
  announce("");
  const id = decodeURIComponent(location.hash.slice(1));
  const last = readLastGame();
  game = gameOf(id)
    || games.find(({ data }) => data.id === id)
    || games.find(({ data }) => data.id === last)
    || games[0];
  rememberLastGame(game.data.id);
  $("map").href = `#${game.data.id}`;
  for (const { data } of games) {
    const link = $(`${data.id}Game`);
    if (data === game.data) link.setAttribute("aria-current", "true");
    else link.removeAttribute("aria-current");
  }
  showScore();
  window.scrollTo(0, 0);
  if (gameOf(id)) showLevel(game.levels.get(id));
  else showMap();
}

// Only a convenience, so a browser that keeps nothing is no problem.
function readLastGame() {
  try {
    return localStorage.getItem(LAST_GAME);
  } catch {
    return null;
  }
}

function rememberLastGame(id) {
  try {
    localStorage.setItem(LAST_GAME, id);
  } catch {
    // The next visit starts at the first game.
  }
}

addEventListener("hashchange", route);
addEventListener("resize", drawPaths);
route();
