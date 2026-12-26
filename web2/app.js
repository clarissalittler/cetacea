// Cetacea 2 browser UI: CodeMirror editor on the left, proof state on
// the right, the checker in a Web Worker. No build step: CodeMirror is
// loaded as ES modules from a CDN with pinned versions.

import { basicSetup } from "https://esm.sh/codemirror@6.0.1";
import { EditorState, StateField, StateEffect, RangeSetBuilder } from "https://esm.sh/@codemirror/state@6";
import { EditorView, Decoration, keymap, MatchDecorator, ViewPlugin } from "https://esm.sh/@codemirror/view@6";
import { indentWithTab } from "https://esm.sh/@codemirror/commands@6";
import { EXAMPLES } from "./examples.js";
import { COURSE } from "./course.js";
import { BOOK } from "./book.js";

const STORAGE_SOURCE = "cetacea2.source";
const STORAGE_TIER = "cetacea2.tier";
const STORAGE_SECTION = "cetacea2.section";
// A student's work on each of the book's files is kept separately, so
// opening another file never costs them a half-finished exercise.
const STORAGE_BOOK_WORK = "cetacea2.book.";
const STORAGE_BOOK_OPEN = "cetacea2.bookOpen";

const openMenu = document.getElementById("openMenu");
const reference = document.getElementById("reference");
const settings = document.getElementById("settings");
const nextGoal = document.getElementById("nextGoal");
const otherGoals = document.getElementById("otherGoals");
const explainButton = document.getElementById("explainButton");
const statusEl = document.getElementById("status");
const goalsEl = document.getElementById("goals");
const goalMetaEl = document.getElementById("goalMeta");
const diagnosticsEl = document.getElementById("diagnostics");
const hintsEl = document.getElementById("hints");
const explanationEl = document.getElementById("explanation");
const libraryEl = document.getElementById("library");
const librarySearchEl = document.getElementById("librarySearch");
const libraryScopeEl = document.getElementById("libraryScope");
const exampleSelect = document.getElementById("exampleSelect");
const bookSelect = document.getElementById("bookSelect");
const tierSelect = document.getElementById("tierSelect");
const sectionSelect = document.getElementById("sectionSelect");
const rulesPanel = document.getElementById("rulesPanel");
const rulesEl = document.getElementById("rules");
const rulesMetaEl = document.getElementById("rulesMeta");
const checkButton = document.getElementById("checkButton");
const hintButton = document.getElementById("hintButton");
const downloadButton = document.getElementById("downloadButton");
const shareButton = document.getElementById("shareButton");
const assignmentPanel = document.getElementById("assignmentPanel");
const assignmentEl = document.getElementById("assignment");
const assignmentMetaEl = document.getElementById("assignmentMeta");

// ---------------------------------------------------------------------
// URL state: `#src=<compressed source>` share links and
// `#assignment=<compressed manifest>` assignment mode.
// ---------------------------------------------------------------------

function base64urlEncode(bytes) {
  let binary = "";
  for (const b of bytes) binary += String.fromCharCode(b);
  return btoa(binary).replace(/\+/g, "-").replace(/\//g, "_").replace(/=+$/, "");
}

function base64urlDecode(text) {
  const padded = text.replace(/-/g, "+").replace(/_/g, "/") + "=".repeat((4 - (text.length % 4)) % 4);
  const binary = atob(padded);
  return Uint8Array.from(binary, (c) => c.charCodeAt(0));
}

async function compressText(text) {
  const stream = new Blob([text]).stream().pipeThrough(new CompressionStream("deflate-raw"));
  const bytes = new Uint8Array(await new Response(stream).arrayBuffer());
  return base64urlEncode(bytes);
}

async function decompressText(encoded) {
  const stream = new Blob([base64urlDecode(encoded)]).stream().pipeThrough(new DecompressionStream("deflate-raw"));
  return await new Response(stream).text();
}

function fragmentParams() {
  const hash = location.hash.startsWith("#") ? location.hash.slice(1) : "";
  return new URLSearchParams(hash);
}

let assignment = null;

async function loadFromFragment() {
  const params = fragmentParams();
  let source = null;
  if (params.has("src")) {
    try {
      source = await decompressText(params.get("src"));
    } catch (error) {
      console.warn("cetacea: bad share link", error);
    }
  }
  if (["fol", "fol_nat", "hol"].includes(params.get("tier"))) tierSelect.value = params.get("tier");
  if (params.has("section")) {
    // A shared link pins the section it was written under.
    const id = params.get("section");
    // An empty one asks for no section rules at all.
    if (id === "" || COURSE.sections.some((section) => section.id === id)) sectionSelect.value = id;
  }
  if (params.has("assignment")) {
    try {
      assignment = JSON.parse(await decompressText(params.get("assignment")));
      if (assignment && assignment.tier) tierSelect.value = assignment.tier;
    } catch (error) {
      console.warn("cetacea: bad assignment link", error);
    }
  }
  return source;
}

// ---------------------------------------------------------------------
// Worker
// ---------------------------------------------------------------------

const worker = new Worker("./worker.js", { type: "module" });
const pending = new Map();
let nextId = 1;

function request(kind, payload) {
  const id = nextId++;
  return new Promise((resolve, reject) => {
    pending.set(id, { resolve, reject });
    worker.postMessage({ id, kind, ...payload });
  });
}

worker.onmessage = (event) => {
  const { id, result, error } = event.data;
  const entry = pending.get(id);
  if (!entry) return;
  pending.delete(id);
  if (error) entry.reject(new Error(error));
  else entry.resolve(result);
};

// ---------------------------------------------------------------------
// Editor with line decorations for errors and the current step
// ---------------------------------------------------------------------

const setLineMarks = StateEffect.define();

const errorLine = Decoration.line({ class: "cm-error-line" });
const stepLine = Decoration.line({ class: "cm-current-step" });

const lineMarks = StateField.define({
  create() {
    return Decoration.none;
  },
  update(marks, transaction) {
    for (const effect of transaction.effects) {
      if (effect.is(setLineMarks)) {
        const builder = new RangeSetBuilder();
        const doc = transaction.state.doc;
        const entries = effect.value
          .filter((m) => m.line >= 1 && m.line <= doc.lines)
          .sort((a, b) => a.line - b.line);
        let last = -1;
        for (const mark of entries) {
          if (mark.line === last) continue;
          last = mark.line;
          const from = doc.line(mark.line).from;
          builder.add(from, from, mark.kind === "error" ? errorLine : stepLine);
        }
        return builder.finish();
      }
    }
    return transaction.docChanged ? marks.map(transaction.changes) : marks;
  },
  provide: (field) => EditorView.decorations.from(field),
});

let analysis = null;
let analysisSource = "";
let debounceTimer = null;
let analysisEpoch = 0;
let positionOnOpen = true;
let exampleName = "";
let placeholders = [];
let lastLine = 0;

// Only mark visible text. A comment consumes the rest of its line.
const syntax = new MatchDecorator({
  regexp: /--.*|\b(?:sorry|admit|theorem|by|logic|mode|import|def|defrec|data|sort|pred|axiom|intro|exact|apply|split|refl|cases|rewrite|unfold|simp|decide|left|right|trivial|induction|strong_induction|have|show|calc|obtain|assumption|contradiction|funext|by_cases|by_contra|exfalso|revert|show_goal)\b/g,
  decoration: ([word]) => Decoration.mark({
    class: word.startsWith("--") ? "cm-comment" : /^(sorry|admit)$/.test(word) ? "cm-hole" : "cm-keyword",
  }),
});
const highlighting = ViewPlugin.fromClass(class {
  constructor(view) { this.marks = syntax.createDeco(view); }
  update(update) { this.marks = syntax.updateDeco(update, this.marks); }
}, { decorations: (plugin) => plugin.marks });

function currentLine() {
  const pos = editor.state.selection.main.head;
  return editor.state.doc.lineAt(pos).number;
}

const editor = new EditorView({
  parent: document.getElementById("editor"),
  state: EditorState.create({
    doc: loadSavedSource(),
    extensions: [
      basicSetup,
      keymap.of([indentWithTab]),
      lineMarks,
      highlighting,
      EditorView.lineWrapping,
      EditorView.contentAttributes.of({ "aria-label": "Proof source", spellcheck: "false" }),
      EditorView.updateListener.of((update) => {
        if (update.docChanged) {
          saveSource();
          scheduleAnalysis();
        }
        if (update.selectionSet || update.docChanged) {
          // CodeMirror cannot dispatch line decorations inside its own update.
          queueMicrotask(() => {
            if (update.docChanged || lastLine !== currentLine()) clearHints();
            renderCursorPanels();
          });
        }
      }),
    ],
  }),
});

// A wrapped status bar or an on-screen keyboard can shrink the editor
// after CodeMirror scrolls to the new selection.
let editorHeight = 0;
new ResizeObserver(([entry]) => {
  const height = entry.contentRect.height;
  if (height < editorHeight) {
    editor.dispatch({ effects: EditorView.scrollIntoView(editor.state.selection.main.head) });
  }
  editorHeight = height;
}).observe(editor.dom);

function loadSavedSource() {
  try {
    const saved = localStorage.getItem(STORAGE_SOURCE);
    if (saved) return saved;
  } catch (_) {
    /* storage unavailable */
  }
  return EXAMPLES[0].source;
}

// The book file the editor holds, if any: `{ name, source }` with the
// file's original text.
let openBookFile = null;

function findBookFile(name) {
  for (const chapter of BOOK) {
    const file = chapter.files.find((candidate) => candidate.name === name);
    if (file) return file;
  }
  return null;
}

function savedBookWork(file) {
  try {
    return localStorage.getItem(STORAGE_BOOK_WORK + file.name);
  } catch (_) {
    return null;
  }
}

function saveSource() {
  const text = editor.state.doc.toString();
  try {
    localStorage.setItem(STORAGE_SOURCE, text);
    if (openBookFile) {
      const key = STORAGE_BOOK_WORK + openBookFile.name;
      if (text === openBookFile.source) localStorage.removeItem(key);
      else localStorage.setItem(key, text);
    }
  } catch (_) {
    /* storage unavailable */
  }
  syncBookReset();
}

// Replaces the editor's contents. `bookFile` says which of the book's
// files this is, when it is one; anything else (an example, a shared
// link) is not saved as work on a book file.
function setSource(text, bookFile = null, name = "") {
  exampleName = name;
  openMenu.open = false;
  positionOnOpen = true;
  document.querySelector(".side-pane").scrollTop = 0;
  otherGoals.open = false;
  explanationEl.hidden = true;
  explainButton.setAttribute("aria-expanded", "false");
  openBookFile = bookFile;
  try {
    if (bookFile) localStorage.setItem(STORAGE_BOOK_OPEN, bookFile.name);
    else localStorage.removeItem(STORAGE_BOOK_OPEN);
  } catch (_) {
    /* storage unavailable */
  }
  editor.dispatch({
    changes: { from: 0, to: editor.state.doc.length, insert: text },
    selection: { anchor: 0 },
  });
  syncBookReset();
}

// The Book menu's "start over" entry appears only while the open book
// file differs from its original.
function syncBookReset() {
  const reset = document.getElementById("bookReset");
  if (!reset) return;
  const changed =
    openBookFile !== null && editor.state.doc.toString() !== openBookFile.source;
  reset.hidden = !changed;
  reset.disabled = !changed;
  if (changed) reset.textContent = `Start ${openBookFile.name} over`;
}

function insertHint(lineNumber, hint) {
  const line = editor.state.doc.line(lineNumber);
  let from = line.to;
  let insert = "\n" + hint.insertion;
  if (hint.replace) {
    // Keep a trailing comment on the first line of the replacement.
    const match = line.text.match(/^\s*(?:sorry|admit)\b(.*)$/);
    if (!match) return;
    from = line.from;
    const lines = hint.insertion.split("\n");
    lines[0] += match[1];
    insert = lines.join("\n");
  }
  const hole = hint.replace && /(?:^|\n)\s*sorry\b/.exec(insert);
  let anchor = from + (hole ? hole.index + hole[0].length : insert.length);
  // After closing one branch, continue at the next adjacent placeholder.
  if (hint.replace && !hole && lineNumber < editor.state.doc.lines) {
    const next = editor.state.doc.line(lineNumber + 1).text.match(/^\s*(?:sorry|admit)\b/);
    if (next) anchor += 1 + next[0].length;
  }
  editor.dispatch({ changes: { from, to: line.to, insert }, selection: { anchor }, scrollIntoView: true });
  editor.focus();
}

function options() {
  const opts = { tier: tierSelect.value, path: "web/main.ctea" };
  if (sectionSelect.value) {
    // The section supplies the tier and the tactic and theorem rules.
    opts.course = COURSE;
    opts.section = sectionSelect.value;
  }
  if (assignment) opts.assignment = assignment;
  return opts;
}

// ---------------------------------------------------------------------
// Analysis
// ---------------------------------------------------------------------

function scheduleAnalysis() {
  clearTimeout(debounceTimer);
  analysisEpoch++;
  debounceTimer = setTimeout(runAnalysis, 250);
}

async function runAnalysis() {
  clearTimeout(debounceTimer);
  const epoch = ++analysisEpoch;
  const source = editor.state.doc.toString();
  statusEl.textContent = "Checking…";
  statusEl.className = "status";
  try {
    const result = await request("analyze", { source, options: options() });
    if (epoch !== analysisEpoch) return;
    if (result.error) throw new Error(result.error);
    analysis = result;
    analysisSource = source;
    placeholders = result.theorems.flatMap(t => t.steps.filter(s => s.placeholder).map(s => s.line)).sort((a, b) => a-b);
    renderStatus();
    renderDiagnostics();
    if (reference.open) renderLibrary();
    renderRules();
    renderAssignment();
    if (positionOnOpen && currentLine() === 1) {
      const firstError = result.diagnostics.find(d => d.severity === "error" && d.file === "web/main.ctea");
      const line = firstError?.line || placeholders[0] || result.theorems[0]?.line;
      if (line) jumpToLine(line, false);
    }
    positionOnOpen = false;
    renderCursorPanels();
  } catch (error) {
    if (epoch !== analysisEpoch) return;
    analysis = null;
    clearHints();
    renderCursorPanels();
    statusEl.textContent = "Checker error: " + error.message;
    statusEl.className = "status error";
  }
}

function renderStatus() {
  const local = analysis.declarations.filter((d) => !d.is_imported);
  const accepted = local.filter((d) => d.status === "accepted").length;
  const incomplete = local.filter((d) => d.status === "incomplete").length;
  const failed = local.filter((d) => d.status === "failed").length;
  const axioms = local.filter((d) => d.status === "trusted_axiom").length;
  const errors = analysis.diagnostics.filter((d) => d.severity === "error").length;
  const parts = [];
  if (accepted) parts.push(`${accepted} accepted`);
  if (incomplete) parts.push(`${incomplete} incomplete`);
  if (failed) parts.push(`${failed} failed`);
  if (axioms) parts.push(`${axioms} axiom${axioms === 1 ? "" : "s"}`);
  if (errors) parts.push(`${errors} error${errors === 1 ? "" : "s"}`);
  if (parts.length === 0) parts.push("no declarations yet");
  if (analysis.assignment) parts.push(analysis.assignment.complete ? "assignment complete" : "assignment incomplete");
  if (!analysis.ok && !errors && !analysis.assignment) parts.push("policy violation");
  statusEl.textContent = parts.join(" · ");
  statusEl.className = "status " + (!analysis.ok ? "error" : incomplete ? "incomplete" : "ok");
  const tiers = { fol: "First-order logic", fol_nat: "First-order + Nat", hol: "Higher-order logic" };
  const chapter = COURSE.sections.find(s => s.id === sectionSelect.value);
  const label = (chapter ? chapter.title.split(":")[0] + " · " : "") + (tiers[analysis.tier] || analysis.tier);
  const settingsLabel = label + (analysis.mode === "classical" ? " · classical" : "");
  document.getElementById("logicLabel").textContent = settingsLabel;
  document.getElementById("settingsButton").setAttribute("aria-label", "Logic and section · " + settingsLabel);
  document.getElementById("logicNote").textContent = "Active logic " + analysis.tier + " · " + analysis.mode +
    ". A logic declaration in the file overrides the default.";
  if (!exampleName && analysisSource === EXAMPLES[0].source) exampleName = "Conjunction.ctea";
  document.getElementById("filename").textContent = openBookFile?.name || assignment?.title || exampleName || "Proof.ctea";
}

function renderDiagnostics() {
  diagnosticsEl.replaceChildren();
  const items = [...analysis.diagnostics].sort((a, b) => Number(b.severity === "error") - Number(a.severity === "error"));
  document.getElementById("diagnosticPanel").hidden = !items.length;
  if (!items.length) return;
  const rest = disclosure((items.length - 1) + (items.length === 2 ? " more message" : " more messages"));
  for (const diag of items) {
    const div = document.createElement("div");
    div.className = `diag ${diag.severity}`;
    const local = !diag.file || diag.file === "web/main.ctea";
    const where = document.createElement(local ? "button" : "div");
    where.className = "where";
    where.textContent = `${diag.severity} · line ${diag.line}`;
    if (local) where.addEventListener("click", () => jumpToLine(diag.line));
    else where.prepend(diag.file + " · ");
    const message = document.createElement("div");
    message.textContent = diag.message;
    div.append(where, message);
    if (diag.notes.length) {
      const list = document.createElement("ul");
      for (const note of diag.notes) {
        const li = document.createElement("li");
        li.textContent = note;
        list.appendChild(li);
      }
      div.appendChild(list);
    }
    if (diag.suggestion) {
      const tryEl = document.createElement("div");
      tryEl.className = "try";
      tryEl.append("try: ");
      const code = document.createElement("code");
      code.textContent = diag.suggestion;
      tryEl.appendChild(code);
      div.appendChild(tryEl);
    }
    (diag === items[0] ? diagnosticsEl : rest).appendChild(div);
  }
  if (items.length > 1) diagnosticsEl.append(rest);
}

function jumpToLine(lineNumber, focus = true) {
  const lines = editor.state.doc.lines;
  const clamped = Math.max(1, Math.min(lineNumber, lines));
  const line = editor.state.doc.line(clamped);
  editor.dispatch({ selection: { anchor: line.to }, scrollIntoView: true });
  if (focus) editor.focus();
}

function theoremAt(lineNumber) {
  if (!analysis) return null;
  return analysis.theorems.find((t) => lineNumber >= t.line && lineNumber <= t.end_line) || null;
}

function goalsAt(theorem, lineNumber) {
  const hole = theorem.steps.findIndex(s => s.line === lineNumber && s.placeholder);
  if (hole >= 0) return { goals: theorem.steps[hole].placeholder, stepIndex: hole };
  let goals = theorem.initial;
  let stepIndex = -1;
  theorem.steps.forEach((step, index) => {
    if (step.end_line <= lineNumber) {
      goals = step.after;
      stepIndex = index;
    }
  });
  return { goals, stepIndex };
}

// Render logical symbols in the reading pane. The source stays exactly as typed.
function formulaText(text) {
  return text.replaceAll("<->", "↔").replaceAll("->", "→")
    .replaceAll("/\\", "∧").replaceAll("\\/", "∨");
}

function renderGoal(goal) {
  const block = document.createElement("div");
  const target = document.createElement("div");
  target.className = "target";
  target.textContent = "⊢ " + formulaText(goal.target);
  block.append(target);
  const context = document.createElement("div");
  context.className = "hypotheses";
  if (goal.hyps.length) {
    const label = document.createElement("span");
    label.className = "meta";
    label.textContent = "Given";
    context.append(label);
  }
  for (const [name, formula] of goal.hyps) {
    const code = document.createElement("code");
    code.textContent = name + " : " + formulaText(formula);
    context.append(code);
  }
  if (goal.vars.length) {
    const vars = document.createElement("code");
    vars.className = "vars";
    vars.textContent = goal.vars.join(" · ");
    context.append(vars);
  }
  block.append(context);
  return block;
}

function renderCursorPanels() {
  if (lastLine !== currentLine()) document.querySelector(".side-pane").scrollTop = 0;
  lastLine = currentLine();
  nextGoal.hidden = !placeholders.some(line => line !== lastLine);
  if (!analysis || analysisSource !== editor.state.doc.toString()) {
    // Keep the last goal in sight during a burst of typing. Never offer
    // actions against the old document or carry its goal into a new file.
    goalMetaEl.textContent = analysis ? "Checking…" : "";
    nextGoal.hidden = hintButton.hidden = explainButton.hidden = true;
    explanationEl.replaceChildren();
    otherGoals.hidden = true;
    if (!analysis || positionOnOpen) goalsEl.replaceChildren();
    return;
  }
  const theorem = theoremAt(lastLine);
  goalsEl.replaceChildren();
  if (explanationEl.dataset.theorem !== theorem?.name) {
    explanationEl.hidden = true;
    explainButton.setAttribute("aria-expanded", "false");
    explanationEl.dataset.theorem = theorem?.name || "";
  }
  otherGoals.hidden = true;
  hintButton.hidden = explainButton.hidden = true;
  if (!theorem) {
    goalMetaEl.textContent = "";
    if (!analysis.diagnostics.length) goalsEl.append(empty("Place the cursor inside a proof to see its goal."));
    updateMarks();
    return;
  }
  const { goals, stepIndex } = goalsAt(theorem, lastLine);
  const step = theorem.steps[stepIndex];
  const state = step?.placeholder ? "Unfinished goal" : goals.length ? "Current goal" : "Proof state";
  goalMetaEl.textContent = state + " · " + theorem.name + " · Line " + lastLine;
  if (goals.length) {
    goalsEl.append(renderGoal(goals[0]));
    hintButton.hidden = false;
  } else {
    const decl = analysis.declarations.find(d => !d.is_imported && d.name === theorem.name);
    const done = document.createElement("div");
    done.className = "target " + (decl?.status === "accepted" ? "done" : "incomplete");
    done.textContent = decl?.status === "accepted" ? "✓ Proved" :
      decl?.status === "incomplete" ? "Proof incomplete" : "No open goals here";
    goalsEl.append(done);
  }
  if (goals.length > 1) {
    otherGoals.hidden = false;
    otherGoals.querySelector("summary").textContent = (goals.length - 1) + (goals.length === 2 ? " more goal" : " more goals");
    otherGoals.querySelector("div").replaceChildren(...goals.slice(1).map(renderGoal));
  }
  explainButton.hidden = !theorem.steps.length;
  if (!explanationEl.hidden) renderExplanation(theorem, step);
  updateMarks(step?.line ?? null);
}

function disclosure(label) {
  const details = document.createElement("details");
  const summary = document.createElement("summary");
  summary.textContent = label;
  details.append(summary);
  return details;
}

function renderExplanation(theorem, current) {
  const all = disclosure("Full proof");
  const kernel = disclosure("Kernel details");
  const previous = explanationEl.querySelectorAll("details");
  const wasOpen = (label) => [...previous].find((d) => d.querySelector("summary").textContent === label)?.open;
  all.open = wasOpen("Full proof") ?? !current;
  kernel.open = wasOpen("Kernel details") ?? false;
  explanationEl.replaceChildren();
  if (current) {
    const reason = document.createElement("p");
    reason.textContent = current.explanation;
    explanationEl.append(reason);
  }
  for (const step of [...theorem.steps].sort((a, b) => a.line - b.line)) {
    const row = document.createElement("button");
    row.className = "step" + (step === current ? " current" : "");
    const code = document.createElement("code");
    code.textContent = step.text;
    const why = document.createElement("span");
    why.className = "why";
    why.textContent = step.explanation;
    row.append(code, why);
    row.addEventListener("click", () => jumpToLine(step.line));
    all.append(row);
    const bits = [...step.rules];
    if (step.equational_rules) bits.push(step.equational_rules + " equational");
    if (step.introduces.length) bits.push("introduces " + step.introduces.join(", "));
    if (bits.length) {
      const info = document.createElement("code");
      info.className = "kernel" + (step.introduces.length ? " trust" : "");
      info.textContent = "Line " + step.line + " · " + bits.join(" · ");
      kernel.append(info);
    }
  }
  explanationEl.append(all);
  if (theorem.paper.length) {
    const paper = disclosure("As a written proof");
    paper.open = wasOpen("As a written proof") ?? false;
    for (const { depth, text } of theorem.paper) {
      const paragraph = document.createElement("p");
      paragraph.className = "written";
      paragraph.style.marginLeft = `${1.2 * depth}rem`;
      for (const part of text.split(/(`[^`]+`|\*\*[^*]+\*\*)/).filter(Boolean)) {
        const tag = part.startsWith("`") ? "code" : part.startsWith("**") ? "strong" : "span";
        const piece = document.createElement(tag);
        piece.textContent = tag === "span" ? part : part.replace(/^(`|\*\*)|(`|\*\*)$/g, "");
        paragraph.append(piece);
      }
      paper.append(paragraph);
    }
    explanationEl.append(paper);
  }
  if (kernel.childElementCount > 1) explanationEl.append(kernel);
}

function updateMarks(currentStepLine = null) {
  const marks = [];
  if (analysis) {
    for (const diag of analysis.diagnostics) {
      if (diag.severity === "error" && (!diag.file || diag.file === "web/main.ctea") && diag.line > 0) marks.push({ line: diag.line, kind: "error" });
    }
  }
  if (currentStepLine) marks.push({ line: currentStepLine, kind: "step" });
  editor.dispatch({ effects: setLineMarks.of(marks) });
}

// The rules in force: which section, which tactics, and whether the
// library is restricted. Hidden when nothing is restricted.
function renderRules() {
  const rules = analysis && analysis.rules;
  if (!rules) {
    rulesPanel.hidden = true;
    return;
  }
  rulesPanel.hidden = false;
  rulesMetaEl.textContent = rules.advisory ? "advice only" : "";
  rulesEl.replaceChildren();
  const section = COURSE.sections.find((s) => s.id === sectionSelect.value);
  if (rules.section) {
    const title = document.createElement("div");
    title.className = "rules-title";
    title.textContent = rules.section;
    rulesEl.appendChild(title);
  }
  if (section && section.description) {
    const note = document.createElement("p");
    note.className = "rules-note";
    note.textContent = section.description;
    rulesEl.appendChild(note);
  }
  const addList = (label, items, kind) => {
    const row = document.createElement("div");
    row.className = "rules-row";
    const head = document.createElement("span");
    head.className = "rules-label";
    head.textContent = label;
    row.appendChild(head);
    if (items.length === 0) {
      row.append(" none");
    }
    for (const item of items) {
      const code = document.createElement("code");
      code.className = kind;
      code.textContent = item;
      row.append(" ", code);
    }
    rulesEl.appendChild(row);
  };
  if (rules.tactics_available) addList("Tactics you can use:", rules.tactics_available, "allowed");
  if (rules.tactics_denied.length) addList("Tactics not allowed:", rules.tactics_denied, "denied");
  const extras = [];
  if (rules.restricts_theorems) {
    extras.push("The theorem library in Reference marks which theorems you may cite. Anything you prove in this file is always usable.");
  }
  if (rules.deny_sorry) extras.push("Finish every proof without sorry.");
  if (rules.deny_classical) extras.push("Constructive proofs only.");
  for (const text of extras) {
    const note = document.createElement("p");
    note.className = "rules-note";
    note.textContent = text;
    rulesEl.appendChild(note);
  }
}

function renderAssignment() {
  if (!analysis || !analysis.assignment) {
    assignmentPanel.hidden = true;
    return;
  }
  const report = analysis.assignment;
  assignmentPanel.hidden = false;
  assignmentMetaEl.textContent = report.complete ? "complete" : "not complete";
  assignmentEl.replaceChildren();
  if (report.title) {
    const title = document.createElement("div");
    title.textContent = report.title;
    assignmentEl.appendChild(title);
  }
  for (const theorem of report.theorems) {
    const div = document.createElement("div");
    div.className = "lib-item";
    const name = document.createElement("span");
    name.className = "name mono";
    name.textContent = theorem.name;
    const badge = document.createElement("span");
    badge.className = "badge " + (theorem.status === "accepted" ? "ok" : theorem.status);
    badge.textContent = theorem.status;
    const stmt = document.createElement("span");
    stmt.className = "stmt mono";
    stmt.textContent = theorem.expected;
    div.append(name, badge, stmt);
    assignmentEl.appendChild(div);
  }
  for (const violation of report.violations) {
    const div = document.createElement("div");
    div.className = "diag error";
    div.textContent = violation;
    assignmentEl.appendChild(div);
  }
}

// ---------------------------------------------------------------------
// Hints
// ---------------------------------------------------------------------

// Suggestions were tested against one version of the file under one set
// of rules; `hintsEpoch` moves on whenever either changes.
let hintsEpoch = 0;

function clearHints() {
  hintsEpoch++;
  hintsEl.hidden = true;
  hintsEl.replaceChildren();
  hintButton.setAttribute("aria-expanded", "false");
}

async function runHints() {
  if (!hintsEl.hidden) return clearHints();
  hintsEl.hidden = false;
  hintButton.setAttribute("aria-expanded", "true");
  const source = editor.state.doc.toString();
  const line = currentLine();
  const epoch = ++hintsEpoch;
  hintsEl.replaceChildren(empty("Trying tactics…"));
  try {
    const hints = await request("hints", { source, options: options(), line });
    if (epoch !== hintsEpoch || line !== currentLine() || source !== editor.state.doc.toString()) return; // the file or the rules changed meanwhile
    hintsEl.replaceChildren();
    if (!Array.isArray(hints) || hints.length === 0) {
      hintsEl.appendChild(empty("No suggestion fits this goal. Open Reference to explore the tactics."));
      return;
    }
    for (const hint of hints) {
      const div = document.createElement("button");
      div.className = "hint" + (hint.closes_goal ? " closes" : "");
      const code = document.createElement("code");
      code.textContent = hint.tactic;
      const why = document.createElement("span");
      why.className = "why";
      why.textContent = hint.description + (hint.closes_goal ? " (closes the goal)" : "");
      div.append(code, why);
      div.addEventListener("click", () => {
        if (epoch === hintsEpoch && line === currentLine() && source === editor.state.doc.toString()) insertHint(line, hint);
      });
      hintsEl.appendChild(div);
    }
  } catch (error) {
    if (epoch === hintsEpoch) hintsEl.replaceChildren(empty(`Could not compute hints: ${error.message}`));
  } finally {
    if (epoch === hintsEpoch) hintsEl.firstElementChild?.scrollIntoView({ block: "nearest" });
  }
}

// ---------------------------------------------------------------------
// Library
// ---------------------------------------------------------------------

function renderLibrary() {
  libraryEl.replaceChildren();
  if (!analysis) return;
  const query = librarySearchEl.value.trim().toLowerCase();
  const scope = libraryScopeEl.value;
  const entries = analysis.library.filter((entry) => {
    if (scope === "imported" && !entry.is_imported) return false;
    if (scope === "local" && entry.is_imported) return false;
    if (!query) return true;
    return entry.name.toLowerCase().includes(query) || entry.statement.toLowerCase().includes(query);
  });
  if (entries.length === 0) {
    libraryEl.appendChild(empty("No theorems match."));
    return;
  }
  for (const entry of entries.slice(0, 200)) {
    const div = document.createElement("button");
    div.className = "lib-item";
    const name = document.createElement("span");
    name.className = "name mono";
    name.textContent = entry.name;
    const badge = document.createElement("span");
    badge.className = "badge " + (entry.status === "accepted" ? "ok" : entry.status);
    badge.textContent = entry.is_imported ? `imported · ${entry.status}` : entry.status;
    const stmt = document.createElement("span");
    stmt.className = "stmt mono";
    stmt.textContent = entry.statement;
    div.append(name, badge, stmt);
    if (entry.allowed === false) {
      // Out of bounds for the current section: shown, but not insertable.
      div.disabled = true;
      div.classList.add("unavailable");
      const locked = document.createElement("span");
      locked.className = "badge locked";
      locked.textContent = "not in this section";
      div.insertBefore(locked, stmt);
      div.title = "This theorem may not be cited in the current section";
      libraryEl.appendChild(div);
      continue;
    }
    div.title = "Click to insert the name at the cursor";
    div.addEventListener("click", () => {
      reference.close();
      const pos = editor.state.selection.main.head;
      editor.dispatch({ changes: { from: pos, insert: entry.name }, selection: { anchor: pos + entry.name.length } });
      editor.focus();
    });
    libraryEl.appendChild(div);
  }
}

// ---------------------------------------------------------------------
// Wiring
// ---------------------------------------------------------------------

function empty(text) {
  const p = document.createElement("p");
  p.className = "empty";
  p.textContent = text;
  return p;
}

for (const [index, example] of EXAMPLES.entries()) {
  const option = document.createElement("option");
  option.value = String(index);
  option.textContent = example.name;
  exampleSelect.appendChild(option);
}

exampleSelect.addEventListener("change", () => {
  const index = Number(exampleSelect.value);
  if (Number.isInteger(index) && EXAMPLES[index]) {
    setSource(EXAMPLES[index].source, null, index === 0 ? "Conjunction.ctea" : EXAMPLES[index].name);
  }
  exampleSelect.value = "";
});

try {
  const savedTier = localStorage.getItem(STORAGE_TIER);
  if (savedTier) tierSelect.value = savedTier;
} catch (_) {
  /* storage unavailable */
}

tierSelect.addEventListener("change", () => {
  try {
    localStorage.setItem(STORAGE_TIER, tierSelect.value);
  } catch (_) {
    /* storage unavailable */
  }
  clearHints();
  runAnalysis();
});

for (const section of COURSE.sections) {
  const option = document.createElement("option");
  option.value = section.id;
  option.textContent = section.title || section.id;
  sectionSelect.appendChild(option);
}
try {
  const savedSection = localStorage.getItem(STORAGE_SECTION);
  if (savedSection && COURSE.sections.some((section) => section.id === savedSection)) {
    sectionSelect.value = savedSection;
  }
} catch (_) {
  /* storage unavailable */
}
// A section fixes the tier, so the Logic menu only applies without one.
function syncTierPicker() {
  tierSelect.disabled = sectionSelect.value !== "";
}
sectionSelect.addEventListener("change", () => {
  try {
    localStorage.setItem(STORAGE_SECTION, sectionSelect.value);
  } catch (_) {
    /* storage unavailable */
  }
  syncTierPicker();
  clearHints();
  runAnalysis();
});

// The book's companion files, grouped by chapter. Opening one also
// selects the chapter's section, so the file is checked under the tier
// and the rules the chapter assumes.
for (const [chapterIndex, chapter] of BOOK.entries()) {
  const group = document.createElement("optgroup");
  group.label = `Chapter ${chapter.number}: ${chapter.title}`;
  for (const [fileIndex, file] of chapter.files.entries()) {
    const option = document.createElement("option");
    option.value = `${chapterIndex}:${fileIndex}`;
    option.textContent = `Ch. ${chapter.number} · ${file.label}`;
    group.appendChild(option);
  }
  bookSelect.appendChild(group);
}
bookSelect.addEventListener("change", () => {
  const choice = bookSelect.value;
  bookSelect.value = "";
  if (choice === "reset") {
    // Back to the file as the book has it.
    if (openBookFile) setSource(openBookFile.source, openBookFile);
    return;
  }
  const [chapterIndex, fileIndex] = choice.split(":").map(Number);
  const chapter = BOOK[chapterIndex];
  const file = chapter && chapter.files[fileIndex];
  if (!file) return;
  // Pick up where the student left off in this file, if they had begun.
  const work = savedBookWork(file);
  setSource(work === null ? file.source : work, file);
  if (COURSE.sections.some((section) => section.id === chapter.section)) {
    sectionSelect.value = chapter.section;
  }
  sectionSelect.dispatchEvent(new Event("change"));
});
// After a reload the editor holds the last source; if that was a book
// file, keep saving it as work on that file.
try {
  const reopened = findBookFile(localStorage.getItem(STORAGE_BOOK_OPEN) || "");
  if (reopened) openBookFile = reopened;
} catch (_) {
  /* storage unavailable */
}
syncBookReset();

document.addEventListener("click", (event) => {
  if (!openMenu.contains(event.target)) openMenu.open = false;
  if (event.target === reference || event.target === settings) {
    const bounds = event.target.getBoundingClientRect();
    if (event.clientX < bounds.left || event.clientX > bounds.right ||
        event.clientY < bounds.top || event.clientY > bounds.bottom) event.target.close();
  }
});
document.addEventListener("keydown", (event) => {
  if (event.key === "Escape" && event.target === librarySearchEl) {
    event.preventDefault();
    reference.close();
  }
  if (openMenu.open && event.key === "Escape") {
    openMenu.open = false;
    openMenu.querySelector("summary").focus();
  }
});

document.getElementById("settingsButton").addEventListener("click", () => settings.showModal());
document.getElementById("referenceButton").addEventListener("click", () => {
  reference.showModal();
  renderLibrary();
});
for (const button of reference.querySelectorAll(".switcher button")) {
  button.addEventListener("click", () => {
    for (const option of reference.querySelectorAll(".switcher button")) {
      option.setAttribute("aria-pressed", String(option === button));
      document.getElementById(option.getAttribute("aria-controls")).hidden = option !== button;
    }
    reference.querySelector(".dialog-content").scrollTop = 0;
    if (!document.getElementById("theorems").hidden) librarySearchEl.focus();
  });
}
nextGoal.addEventListener("click", () => {
  if (placeholders.length) jumpToLine(placeholders.find(line => line > currentLine()) || placeholders[0]);
});
explainButton.addEventListener("click", () => {
  explanationEl.hidden = !explanationEl.hidden;
  explainButton.setAttribute("aria-expanded", String(!explanationEl.hidden));
  renderCursorPanels();
  if (!explanationEl.hidden) explanationEl.scrollIntoView({ block: "nearest" });
});
checkButton.addEventListener("click", runAnalysis);
hintButton.addEventListener("click", runHints);
librarySearchEl.addEventListener("input", renderLibrary);
libraryScopeEl.addEventListener("change", renderLibrary);

downloadButton.addEventListener("click", () => {
  const blob = new Blob([editor.state.doc.toString()], { type: "text/plain" });
  const url = URL.createObjectURL(blob);
  const a = document.createElement("a");
  a.href = url;
  a.download = openBookFile?.name || "proof.ctea";
  a.click();
  setTimeout(() => URL.revokeObjectURL(url), 1000);
});

shareButton.addEventListener("click", async () => {
  try {
    const params = new URLSearchParams();
    params.set("src", await compressText(editor.state.doc.toString()));
    params.set("section", sectionSelect.value);
    params.set("tier", tierSelect.value);
    if (assignment) params.set("assignment", await compressText(JSON.stringify(assignment)));
    const url = `${location.origin}${location.pathname}#${params.toString()}`;
    await navigator.clipboard.writeText(url);
    shareButton.textContent = "Link copied";
    setTimeout(() => (shareButton.textContent = "Share"), 1500);
  } catch (error) {
    statusEl.textContent = `Could not create a share link: ${error.message}`;
  }
});

request("ping", {})
  .then(async () => {
    const shared = await loadFromFragment();
    syncTierPicker();
    if (shared !== null) setSource(shared);
    else if (assignment) renderAssignment();
  })
  .then(() => runAnalysis())
  .catch((error) => {
    statusEl.textContent = `Checker error: ${error.message}`;
    statusEl.className = "status error";
  });
