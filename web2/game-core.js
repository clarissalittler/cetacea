// The rules of the game, with no page attached: how a level becomes a
// source file, how one typed tactic extends a proof, and what counts as
// finished. `check` is always (source, options) => Promise<analysis>.
//
// A proof is plain text: tactic lines without the theorem's own
// indentation, in which a line reading `sorry` is a hole to fill.

const FRESH_LIMIT = 99;

/** Every level by id, with its world and its place in the game. */
export function indexLevels(game) {
  const byId = new Map();
  game.worlds.forEach((world) => {
    world.levels.forEach((level, i) => {
      byId.set(level.id, { ...level, world, number: i + 1, position: byId.size });
    });
  });
  return byId;
}

/**
 * A level that asks whether a claim is true can be finished from either
 * side. Its two sides are levels with the same rules, and the other one
 * is called `<id>_is_false`.
 */
export function sideOf(level, holds) {
  return holds || !level.disproof ? level : { ...level, id: `${level.id}_is_false`, statement: level.disproof };
}

/** The level that a theorem in a saved file finishes: {level, holds}. */
export function levelOfTheorem(levels, name) {
  if (levels.has(name)) return { level: levels.get(name), holds: true };
  const level = levels.get(name.replace(/_is_false$/, ""));
  return level?.disproof ? { level, holds: false } : null;
}

function indent(text, spaces) {
  const pad = " ".repeat(spaces);
  return text.split("\n").map((line) => (line.trim() ? pad + line : "")).join("\n");
}

/** `(a b : Nat) (h : a = b) : ...` as [{names, type}], outermost first. */
export function parameters(statement) {
  const groups = [];
  let rest = statement.replace(/^\s*\w+\s*/, "");
  while (rest.startsWith("(")) {
    let depth = 0;
    let end = 0;
    for (; end < rest.length; end++) {
      if (rest[end] === "(") depth++;
      if (rest[end] === ")" && --depth === 0) break;
    }
    const [names, ...type] = rest.slice(1, end).split(":");
    groups.push({ names: names.trim().split(/\s+/), type: type.join(":").trim() });
    rest = rest.slice(end + 1).trimStart();
  }
  return groups;
}

/** The file that is checked: what the level may cite, then its proof. */
export function levelSource(game, levels, level, body) {
  let source = game.header;
  for (const id of level.available.levels) {
    source += `\ntheorem ${levels.get(id).statement} := by\n  sorry\n`;
  }
  source += `\ntheorem ${level.statement} := by\n`;
  const offset = source.split("\n").length - 1;
  return { source: `${source}${indent(body, 2)}\n`, offset };
}

function levelOptions(game, level) {
  return {
    path: "web/main.ctea",
    ...game.options,
    policy: {
      ...game.options.policy,
      deny_axioms: true,
      allow_tactics: level.available.tactics,
      allow_theorems: level.available.theorems,
    },
  };
}

function describe(diagnostic, level) {
  return {
    message: diagnostic.message
      .replace(`theorem \`${level.id}\` failed: `, "")
      .replace("in this assignment", "in this level"),
    notes: diagnostic.notes.filter((note) =>
      // The goal and what is given are already on the screen.
      !/^(target:|[\w']+ :) /.test(note)
      // Whether the claim holds is for the player to find out.
      && !(level.disproof && /\bis false when /.test(note))
      && (level.available.tactics.includes("revert") || !note.includes("`revert "))),
  };
}

/** Check a level's proof. Line numbers in the result count from 0. */
export async function checkLevel(check, game, levels, level, body) {
  const { source, offset } = levelSource(game, levels, level, body);
  const result = await check(source, levelOptions(game, level));
  const errors = result.diagnostics
    .filter((d) => d.severity === "error")
    .map((d) => ({ ...describe(d, level), line: d.line - offset - 1 }));
  const mine = result.theorems.find((t) => t.name === level.id);
  const steps = (mine ? mine.steps : [])
    .map((step) => ({ ...step, line: step.line - offset - 1 }))
    .sort((a, b) => a.line - b.line);
  const holes = steps
    .filter((step) => step.placeholder)
    .map((step) => ({ line: step.line, goal: step.placeholder[0], waiting: step.placeholder.length }));
  const declared = result.declarations.filter((d) => !d.is_imported);
  const own = declared[declared.length - 1];
  if (!errors.length && own?.name !== level.id) {
    errors.push({ message: "a proof can only contain tactics", notes: [], line: 0 });
  }
  const passed = !errors.length && Boolean(own) && !own.tactics.includes("sorry");
  return { errors, steps, holes, passed, initial: mine ? mine.initial : [], paper: passed ? mine.paper : [] };
}

/** Names that a new hypothesis or variable must not reuse. */
function takenNames(level, goal) {
  const taken = new Set(parameters(level.statement).flatMap((p) => p.names));
  for (const entry of goal.vars) taken.add(entry.split(":")[0].trim());
  for (const [name] of goal.hyps) taken.add(name);
  return taken;
}

function fresh(taken, ...wanted) {
  for (const name of wanted) {
    if (!taken.has(name)) return taken.add(name), name;
  }
  for (let i = 1; i < FRESH_LIMIT; i++) {
    const name = wanted[0] + i;
    if (!taken.has(name)) return taken.add(name), name;
  }
  return wanted[0];
}

/**
 * What a typed line may stand for. `induction` and `cases` need an arm
 * for each case; the player types only the first line, so every form the
 * arms could take is offered and the checker picks the one that fits.
 */
function expansions(text, level, goal) {
  // A claim to be proved first: `have h : P`, with its proof still to come.
  const claim = text.match(/^(have [\w']+ : (?:(?!:=).)+?)(?: := by)?$/);
  if (claim) return [`${claim[1]} := by\n  sorry\nsorry`];
  const block = text.match(/^(induction|cases)\s+(.+?)(?:\s+with(?:\s+([\w'\s]*))?)?$/);
  if (!block) return [text];
  const [, tactic, subject, given] = block;
  const names = (given || "").split(/\s+/).filter(Boolean);
  const taken = takenNames(level, goal);
  names.forEach((name) => taken.add(name));
  const pick = (i, ...wanted) => names[i] || fresh(taken, ...wanted);
  const withArms = (...arms) =>
    [`${tactic} ${subject} with`, ...arms.flatMap((arm) => [`| ${arm} =>`, "    sorry"])].join("\n");
  if (tactic === "induction") {
    return [withArms("zero", `succ ${pick(0, "k", "m", "j")} ${pick(1, "ih")}`)];
  }
  const known = goal.hyps.find(([name]) => name === subject);
  const bound = known && known[1].match(/^(?:exists|∃) (\w+)/);
  const numbered = Array.from({ length: 20 }, (_, i) => `h${i + 1}`);
  const first = names[0] || fresh(taken, ...(bound ? [bound[1]] : numbered));
  const second = names[1] || fresh(taken, ...(bound ? [`h${first}`] : numbered));
  return [
    withArms(`left ${first}`, `right ${second}`),
    withArms(`intro ${first} ${second}`),
    withArms("zero", `succ ${names[0] || fresh(taken, "k", "m", "j")}`),
  ];
}

export function holeLines(body) {
  return body.split("\n").flatMap((line, i) => (line.trim() === "sorry" ? [i] : []));
}

function replaceLine(body, line, text) {
  const lines = body.split("\n");
  const pad = lines[line].match(/^\s*/)[0].length;
  lines.splice(line, 1, ...indent(text, pad).split("\n"));
  return lines.join("\n");
}

/**
 * `cases h with h1 h2` where h1 turned out to be an object or a set, as
 * for `x ∈ ⋃F`: the same step with names that suit, or null.
 */
function namedWitness(form, level, hole, state) {
  const arm = form.match(/^\| intro (\S+) \S+ =>$/m);
  const inside = arm && state.holes.find((next) => next.line > hole.line);
  const witness = inside?.goal.vars.find((entry) => entry.split(":")[0].trim() === arm[1]);
  if (!witness) return null;
  const taken = takenNames(level, hole.goal);
  const name = witness.includes(": Set") ? fresh(taken, "S", "T", "U") : fresh(taken, "x", "y", "z", "w");
  return form.replace(arm[0], `| intro ${name} ${fresh(taken, `h${name}`)} =>`);
}

/**
 * Fill the hole on `line` with one tactic, leaving a new hole for every
 * goal it opens. Resolves to {body, state} or {error}.
 */
export async function playTactic(check, game, levels, level, body, hole, typed) {
  const text = typed.trim().replace(/\s+/g, " ");
  if (!text || text.startsWith("--")) return { error: { message: "type a tactic first", notes: [] } };
  if (/^(sorry|admit)\b/.test(text)) {
    return { error: { message: "`sorry` leaves the goal unproved, and it is already open", notes: [] } };
  }
  let failure = null;
  const chosen = /\swith\s+\S/.test(text);
  for (const form of expansions(text, level, hole.goal)) {
    const isBlock = form.includes("\n");
    let next = replaceLine(body, hole.line, isBlock ? form : `${form}\nsorry`);
    let state = await checkLevel(check, game, levels, level, next);
    const step = state.steps.find((s) => s.line === hole.line && !s.placeholder);
    // The step worked, even if the one `sorry` after it leaves goals open.
    if (!isBlock && step) {
      const open = step.after.length - hole.waiting + 1;
      if (open !== 1) {
        next = replaceLine(body, hole.line, [form, ...Array(open).fill("sorry")].join("\n"));
        state = await checkLevel(check, game, levels, level, next);
      }
    }
    if (!state.errors.length) {
      const better = isBlock && !chosen && namedWitness(form, level, hole, state);
      if (better) {
        next = replaceLine(body, hole.line, better);
        state = await checkLevel(check, game, levels, level, next);
      }
      return { body: next, state };
    }
    failure = failure || state.errors[0];
  }
  return { error: failure };
}

/** The parts of a sentence of a paper proof: text, and blanks {choices}
 * whose first choice is the right one. */
export function sentenceParts(sentence) {
  return sentence.split(/\{\{(.*?)\}\}/).map((part, i) =>
    (i % 2 ? { choices: part.split("|").map((choice) => choice.trim()) } : part)).filter((part) => part !== "");
}

/** The same shuffle every time, and never the right order. */
export function shuffled(count, seed) {
  let state = [...seed].reduce((sum, c) => (sum * 31 + c.charCodeAt(0)) >>> 0, 7);
  const random = (n) => {
    state = (Math.imul(state, 1103515245) + 12345) >>> 0;
    return (state >>> 8) % n;
  };
  const order = [...Array(count).keys()];
  do {
    for (let i = count - 1; i > 0; i--) {
      const j = random(i + 1);
      [order[i], order[j]] = [order[j], order[i]];
    }
  } while (count > 1 && order.every((item, i) => item === i));
  return order;
}

/**
 * Check a paper proof: `placed` holds the sentences in the player's order,
 * each {index, picks} with what was picked for its blanks. Resolves the
 * first problem as {at, blank?}, or null when the proof is right.
 */
export function paperProblem(paper, placed) {
  for (let at = 0; at < paper.length; at++) {
    if (at >= placed.length) return { at, missing: true };
    if (placed[at].index !== at) return { at };
    const blanks = sentenceParts(paper[at]).filter((part) => part.choices);
    const blank = blanks.findIndex(({ choices }, i) => placed[at].picks[i] !== choices[0]);
    if (blank >= 0) return { at, blank };
  }
  return null;
}

/** What makes the open goal false, such as "n = 0" or "A = ∅", or null. */
export async function counterexample(check, game, levels, level, body, hole) {
  const probe = replaceLine(body, hole.line, "show_goal");
  const { source } = levelSource(game, levels, level, probe);
  // Without the level's rules, which could forbid `show_goal`.
  const result = await check(source, { path: "web/main.ctea", ...game.options, policy: {} });
  for (const diagnostic of result.diagnostics) {
    for (const note of diagnostic.notes) {
      // The note is about the whole statement or about this goal.
      const found = note.match(/\bis false when (.*?)\. /);
      if (found) return found[1];
    }
  }
  return null;
}

const SYMBOLS = [
  [/<->/g, "↔"], [/->/g, "→"], [/<=/g, "≤"], [/\/\\/g, "∧"], [/\\\//g, "∨"],
  // `exists 0` is a tactic, and stays as it is typed.
  [/\bforall\b/g, "∀"], [/\bexists(?= \w[\w' ]*(?: : |,))/g, "∃"],
  // `not a = b`, when nothing else is under the `not`.
  [/\bnot ([^()=→↔∧∨]*(?:\([^()]*\)[^()=→↔∧∨]*)*) = /g, "$1 ≠ "],
  [/\bnot\b/g, "¬"],
];

/** A formula in the symbols the notes use. The checker reads these too. */
export function pretty(formula) {
  return SYMBOLS.reduce((text, [pattern, symbol]) => text.replace(pattern, symbol), formula);
}

/** The proofs in a saved or submitted file, by theorem name. */
export function readProofs(text) {
  const proofs = new Map();
  let name = null;
  let lines = [];
  const finish = () => {
    if (!name) return;
    const kept = lines.filter((line) => line.trim() && !line.trim().startsWith("--"));
    const margin = Math.min(...kept.map((line) => line.match(/^\s*/)[0].length));
    if (kept.length) proofs.set(name, kept.map((line) => line.slice(margin).trimEnd()).join("\n"));
  };
  for (const line of text.replace(/\r/g, "").replace(/\t/g, "  ").split("\n")) {
    if (line.trim() && !/^\s/.test(line)) {
      finish();
      const start = line.match(/^theorem\s+(\w+).*:=\s*by\s*$/);
      name = start ? start[1] : null;
      lines = [];
    } else if (name) {
      lines.push(line);
    }
  }
  finish();
  return proofs;
}

/**
 * The player's finished proofs, by theorem name, as one file that Cetacea
 * can check.
 */
export function writeProofs(game, levels, solved, player) {
  const cited = (body) => new Set(body.match(/\w+/g) || []);
  const needed = new Set([...solved.keys()].map((name) => levelOfTheorem(levels, name).level.id));
  for (const body of solved.values()) {
    for (const word of cited(body)) if (levels.has(word)) needed.add(word);
  }
  let text = `-- ${game.title}\n-- Name: ${player.replace(/\s+/g, " ").trim()}\n`;
  text += `-- Levels finished: ${solved.size} of ${levels.size}\n${game.header}`;
  for (const world of game.worlds) {
    const here = world.levels.filter((level) => needed.has(level.id));
    if (here.length) text += `\n-- ${world.title}\n`;
    for (const level of here) {
      const side = [sideOf(level, true), sideOf(level, false)].find(({ id }) => solved.has(id)) || level;
      const body = solved.get(side.id) || "sorry  -- used by a later proof, not finished yet";
      text += `\ntheorem ${side.statement} := by\n${indent(body, 2)}\n`;
    }
  }
  return text;
}
