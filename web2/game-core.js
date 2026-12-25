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

function levelOptions(level) {
  return {
    path: "web/main.ctea",
    tier: "fol_nat",
    policy: {
      arithmetic_by_hand: true,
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
      && (level.available.tactics.includes("revert") || !note.includes("`revert "))),
  };
}

/** Check a level's proof. Line numbers in the result count from 0. */
export async function checkLevel(check, game, levels, level, body) {
  const { source, offset } = levelSource(game, levels, level, body);
  const result = await check(source, levelOptions(level));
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
  if (!errors.length && declared.length !== level.available.levels.length + 1) {
    errors.push({ message: "a proof can only contain tactics", notes: [], line: 0 });
  }
  const own = declared.find((d) => d.name === level.id);
  const passed = !errors.length && Boolean(own) && !own.tactics.includes("sorry");
  return { errors, steps, holes, passed, initial: mine ? mine.initial : [] };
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
  const bound = known && known[1].match(/^exists (\w+)/);
  const first = names[0] || (bound ? fresh(taken, bound[1]) : fresh(taken, "h1", "h"));
  const second = names[1] || (bound ? fresh(taken, `h${first}`) : fresh(taken, "h2", "h"));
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
  for (const form of expansions(text, level, hole.goal)) {
    const isBlock = form.includes("\n");
    let next = replaceLine(body, hole.line, isBlock ? form : `${form}\nsorry`);
    let state = await checkLevel(check, game, levels, level, next);
    const step = state.steps.find((s) => s.line === hole.line && !s.placeholder);
    const bad = state.errors.find((e) => e.line <= hole.line);
    if (!isBlock && step && !bad) {
      const open = step.after.length - hole.waiting + 1;
      if (open !== 1) {
        next = replaceLine(body, hole.line, [form, ...Array(open).fill("sorry")].join("\n"));
        state = await checkLevel(check, game, levels, level, next);
      }
    }
    if (!state.errors.length) return { body: next, state };
    failure = failure || state.errors[0];
  }
  return { error: failure };
}

/** Values that make the open goal false, such as "n = 0", or null. */
export async function counterexample(check, game, levels, level, body, hole) {
  const probe = replaceLine(body, hole.line, "show_goal");
  const { source } = levelSource(game, levels, level, probe);
  const result = await check(source, { path: "web/main.ctea", tier: "fol_nat" });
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
  [/\bforall\b/g, "∀"], [/\bexists\b/g, "∃"],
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

/** The player's finished proofs as one file that Cetacea can check. */
export function writeProofs(game, levels, solved, player) {
  const cited = (body) => new Set(body.match(/\w+/g) || []);
  const needed = new Set(solved.keys());
  for (const body of solved.values()) {
    for (const word of cited(body)) if (levels.has(word)) needed.add(word);
  }
  let text = `-- ${game.title}\n-- Name: ${player.replace(/\s+/g, " ").trim()}\n`;
  text += `-- Levels finished: ${solved.size} of ${levels.size}\n${game.header}`;
  for (const world of game.worlds) {
    const here = world.levels.filter((level) => needed.has(level.id));
    if (here.length) text += `\n-- ${world.title}\n`;
    for (const level of here) {
      const body = solved.get(level.id) || "sorry  -- used by a later proof, not finished yet";
      text += `\ntheorem ${level.statement} := by\n${indent(body, 2)}\n`;
    }
  }
  return text;
}
