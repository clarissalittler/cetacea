//! The session API: whole-file checking with imports, per-declaration
//! status, diagnostics, course policies, and goal lookup at a cursor.
//! The CLI and the Wasm binding are thin wrappers over this crate.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

pub mod analysis;
pub mod arith;
pub mod assignment;
pub mod finite;
pub mod fol;
mod numeric;
mod paper;
pub mod policy;
pub mod prelude;
pub use analysis::{
    analyze, hints, Analysis, Hint, LibraryEntry, RulesView, StepView, TheoremView,
};
pub use assignment::{
    check_manifest, manifest_from_result, manifest_with_policy, AssignmentReport, Manifest,
};
pub use policy::{Course, Policy, ResolvedSection, Section};

use hol_elab::{
    elab_command, elab_theorem_header, print_term, Diagnostic, Env, Status, TheoremInfo,
};
use hol_kernel::{sorry, Name, Term};
use hol_syntax::{parse_file, Command, Mode, Span, Tier};
use hol_tactics::{prove, DerivationStep, Goal, StepRecord};
use serde::Serialize;

/// Where files come from: the real file system for the CLI, a virtual
/// one for the browser and tests.
pub trait FileSystem {
    fn read_file(&self, path: &str) -> Option<String>;

    /// Only an immutable library can reuse imports across checks.
    fn frozen_library(&self) -> Option<&FrozenLibrary> {
        None
    }
}

pub struct RealFs;

impl FileSystem for RealFs {
    fn read_file(&self, path: &str) -> Option<String> {
        std::fs::read_to_string(path).ok()
    }
}

#[derive(Default, Clone)]
pub struct VirtualFs {
    pub files: BTreeMap<String, String>,
}

impl VirtualFs {
    pub fn add(&mut self, path: &str, source: &str) {
        self.files.insert(normalize_path(path), source.to_string());
    }
}

impl FileSystem for VirtualFs {
    fn read_file(&self, path: &str) -> Option<String> {
        self.files.get(&normalize_path(path)).cloned()
    }
}

/// An immutable set of files with room for the last checked import prefix.
/// Owning the files keeps the cache valid even for transitive imports.
pub struct FrozenLibrary {
    fs: VirtualFs,
    cache: RefCell<Option<CheckedImports>>,
}

impl VirtualFs {
    pub fn freeze(self) -> FrozenLibrary {
        FrozenLibrary {
            fs: self,
            cache: RefCell::default(),
        }
    }
}

impl FileSystem for FrozenLibrary {
    fn read_file(&self, path: &str) -> Option<String> {
        self.fs.read_file(path)
    }

    fn frozen_library(&self) -> Option<&FrozenLibrary> {
        Some(self)
    }
}

struct CheckedImports {
    path: Option<String>,
    std_dir: Option<String>,
    tier: Tier,
    prefix: Vec<Command>,
    env: Env,
    loaded: BTreeSet<String>,
    root_imports: Vec<String>,
    decls: Vec<Decl>,
}

#[derive(Clone, Debug, Default)]
pub struct Options {
    /// Overrides the tier when the file has no `logic` line.
    pub tier: Option<Tier>,
    pub policy: Policy,
    /// Directory that replaces `std/` in import paths during the
    /// transition from the old standard library.
    pub std_dir: Option<String>,
    /// Show formulas with `∀`, `∈`, `∩` and so on instead of words.
    pub symbols: bool,
}

impl Options {
    /// Resolve the course baseline, explicit flags, optional policy, then
    /// assignment restrictions in the same order for the CLI and browser.
    pub fn resolve(
        mut self,
        course: Option<&Course>,
        section: Option<&str>,
        extra: Option<&Policy>,
        manifest: Option<&Manifest>,
    ) -> Result<Self, String> {
        if let Some(id) = section {
            let course = course
                .ok_or_else(|| format!("the section `{id}` was requested without a course"))?;
            let section = course.resolve(id)?;
            self.tier = section.tier.as_deref().and_then(Tier::parse).or(self.tier);
            let mut policy = section.policy;
            policy.restrict_with(&self.policy);
            // The CLI's explicit advisory flag can relax a section, but
            // subsequent restrictions still apply.
            policy.advisory |= self.policy.advisory;
            self.policy = policy;
        }
        if let Some(extra) = extra {
            self.policy.restrict_with(extra);
        }
        if let Some(manifest) = manifest {
            self.tier = manifest.tier.as_deref().and_then(Tier::parse).or(self.tier);
            self.policy.restrict_with(&manifest.policy);
        }
        Ok(self)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Severity {
    Error,
    Warning,
    Note,
}

#[derive(Clone, Debug, Serialize)]
pub struct Diag {
    pub severity: Severity,
    pub file: Option<String>,
    pub line: u32,
    pub col: u32,
    pub end_line: u32,
    pub end_col: u32,
    pub message: String,
    pub notes: Vec<String>,
    pub suggestion: Option<String>,
}

impl Diag {
    fn from_diagnostic(severity: Severity, file: Option<&str>, diag: Diagnostic) -> Diag {
        Diag {
            severity,
            file: file.map(str::to_string),
            line: diag.span.line,
            col: diag.span.col,
            end_line: diag.span.end_line,
            end_col: diag.span.end_col,
            message: diag.message,
            notes: diag.notes,
            suggestion: diag.suggestion,
        }
    }

    /// The old CLI's text rendering.
    pub fn render(&self) -> String {
        let prefix = match self.severity {
            Severity::Error => "error",
            Severity::Warning => "warning",
            Severity::Note => "note",
        };
        let mut out = match &self.file {
            Some(file) if self.line > 0 => {
                format!("{prefix}: {file}:{}: {}", self.line, self.message)
            }
            _ if self.line > 0 => format!("{prefix}: {}: {}", self.line, self.message),
            _ => format!("{prefix}: {}", self.message),
        };
        for note in &self.notes {
            out.push_str(&format!("\n  note: {note}"));
        }
        if let Some(suggestion) = &self.suggestion {
            out.push_str(&format!("\n  try: {suggestion}"));
        }
        out
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum DeclStatus {
    Accepted,
    Incomplete,
    TrustedAxiom,
    Failed,
}

#[derive(Clone, Debug, Serialize)]
pub struct Decl {
    pub name: String,
    pub kind: String,
    pub status: DeclStatus,
    pub mode: String,
    pub axioms: Vec<String>,
    pub uses_sorry: bool,
    pub datatypes: Vec<String>,
    pub is_imported: bool,
    pub line: u32,
    pub statement: String,
    /// Tactic names used anywhere in the proof.
    pub tactics: Vec<String>,
    /// Imported theorems the proof cited, by full name.
    #[serde(default)]
    pub theorems: Vec<String>,
}

impl Decl {
    /// `accepted theorem foo (constructive; axioms: set_ext)`.
    pub fn render(&self) -> String {
        match self.status {
            DeclStatus::TrustedAxiom => format!("trusted axiom {}", self.name),
            DeclStatus::Failed => format!("failed {} {}", self.kind, self.name),
            _ => {
                let mut details = vec![self.mode.clone()];
                if self.uses_sorry {
                    details.push("uses sorry".to_string());
                }
                if !self.axioms.is_empty() {
                    // The axioms of the real numbers come as a set.
                    let (reals, mut names): (Vec<String>, Vec<String>) = self
                        .axioms
                        .iter()
                        .cloned()
                        .partition(|name| name.starts_with("Real."));
                    if !reals.is_empty() {
                        names.push("the real numbers".to_string());
                    }
                    details.push(format!("axioms: {}", names.join(", ")));
                }
                let label = match self.status {
                    DeclStatus::Accepted => "accepted",
                    DeclStatus::Incomplete => "incomplete",
                    DeclStatus::Failed => "failed",
                    DeclStatus::TrustedAxiom => unreachable!(),
                };
                format!(
                    "{label} {} {} ({})",
                    self.kind,
                    self.name,
                    details.join("; ")
                )
            }
        }
    }
}

#[derive(Serialize)]
pub struct JsonReport<'a> {
    pub declarations: &'a [Decl],
    pub diagnostics: &'a [Diag],
    pub policy: &'a Policy,
    pub violations: &'a [String],
    pub ok: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub assignment: Option<&'a AssignmentReport>,
}

/// A goal rendered for display.
#[derive(Clone, Debug, Serialize)]
pub struct GoalView {
    pub vars: Vec<String>,
    pub hyps: Vec<(String, String)>,
    pub target: String,
}

pub struct CheckResult {
    pub policy: Policy,
    /// Normalized direct imports in source order, with mapped library paths under std/.
    pub root_imports: Vec<String>,
    /// The file's own definitions and other declarations, as written.
    pub root_setup: Vec<String>,
    pub decls: Vec<Decl>,
    pub diagnostics: Vec<Diag>,
    pub violations: Vec<String>,
    /// The violations that were also reported as diagnostics at the
    /// line that caused them, so text output need not repeat them.
    pub located_violations: Vec<String>,
    pub env: Env,
    /// Tactic steps per root theorem, in source order.
    pub steps: BTreeMap<String, (Span, Vec<StepRecord>)>,
    /// For each finished root theorem, what the kernel did per tactic:
    /// the primitive rules applied and where trust tags entered.
    pub derivations: BTreeMap<String, Vec<DerivationStep>>,
    pub root_path: Option<String>,
}

impl CheckResult {
    pub fn has_errors(&self) -> bool {
        self.diagnostics
            .iter()
            .any(|d| d.severity == Severity::Error)
    }

    pub fn ok(&self) -> bool {
        !self.has_errors() && self.violations.is_empty()
    }

    pub fn to_json(&self) -> String {
        serde_json::to_string(&self.report()).expect("serializable")
    }

    pub fn ok_with_assignment(&self, assignment: Option<&AssignmentReport>) -> bool {
        assignment.map_or_else(|| self.ok(), |a| a.complete)
    }

    pub fn report(&self) -> JsonReport<'_> {
        self.report_with_assignment(None)
    }

    pub fn report_with_assignment<'a>(
        &'a self,
        assignment: Option<&'a AssignmentReport>,
    ) -> JsonReport<'a> {
        JsonReport {
            declarations: &self.decls,
            diagnostics: &self.diagnostics,
            policy: &self.policy,
            violations: &self.violations,
            ok: self.ok_with_assignment(assignment),
            assignment,
        }
    }

    pub fn render_goal(&self, goal: &Goal) -> GoalView {
        GoalView {
            vars: goal
                .vars
                .iter()
                .map(|v| {
                    let (name, ty) = v.as_free().expect("free");
                    format!("{name} : {ty}")
                })
                .collect(),
            hyps: goal
                .hyps
                .iter()
                .map(|(n, t)| (n.to_string(), print_term(&self.env, t)))
                .collect(),
            target: print_term(&self.env, &goal.target),
        }
    }

    /// The goals after the last tactic at or before `line` inside the
    /// theorem containing that line. On a placeholder show what remains to prove.
    pub fn goals_at(&self, line: u32) -> Option<(String, Vec<GoalView>)> {
        let (name, goals, _, _) = self.cursor(line)?;
        Some((
            name.to_owned(),
            goals.iter().map(|g| self.render_goal(g)).collect(),
        ))
    }

    /// Borrow the goals and insertion indentation directly from the execution
    /// trace. A block's record follows its children, so only use its after-state
    /// once the cursor reaches the end of the block.
    fn cursor(&self, line: u32) -> Option<(&str, &[Goal], usize, bool)> {
        let (name, (_, steps)) = self
            .steps
            .iter()
            .find(|(_, (span, _))| (span.line..=span.end_line).contains(&line))?;
        // A placeholder can also be the last line of a nested block.
        // Prefer its own incoming goal over the enclosing step's result.
        if let Some(step) = steps.iter().find(|s| s.placeholder && s.span.line == line) {
            return Some((
                name,
                &step.before,
                step.span.col.saturating_sub(1) as usize,
                true,
            ));
        }
        if let Some(step) = steps.iter().rfind(|step| step.span.end_line <= line) {
            return Some((
                name,
                &step.after,
                step.span.col.saturating_sub(1) as usize,
                false,
            ));
        }
        let initial = steps
            .iter()
            .min_by_key(|s| s.span.line)
            .map_or(&[][..], |step| step.before.as_slice());
        Some((name, initial, 2, false))
    }
}

/// Collapses `a/b/../c` to `a/c`.
pub fn normalize_path(path: &str) -> String {
    let mut parts: Vec<&str> = Vec::new();
    for part in path.split('/') {
        match part {
            "" | "." => {
                if parts.is_empty() && path.starts_with('/') {
                    parts.push("");
                }
            }
            ".." => {
                if matches!(parts.last(), Some(p) if *p != ".." && !p.is_empty()) {
                    parts.pop();
                } else {
                    parts.push("..");
                }
            }
            other => parts.push(other),
        }
    }
    let joined = parts.join("/");
    if joined.is_empty() {
        ".".to_string()
    } else {
        joined
    }
}

fn directory_of(path: &str) -> String {
    match path.rfind('/') {
        Some(index) => path[..index].to_string(),
        None => ".".to_string(),
    }
}

pub struct Session<'f> {
    fs: &'f dyn FileSystem,
    library: Option<&'f FrozenLibrary>,
    opts: Options,
    env: Env,
    loaded: BTreeSet<String>,
    root_setup: Vec<String>,
    root_imports: Vec<String>,
    decls: Vec<Decl>,
    diagnostics: Vec<Diag>,
    steps: BTreeMap<String, (Span, Vec<StepRecord>)>,
    /// Tactic and theorem rules broken by root theorems, in order.
    use_violations: Vec<String>,
    /// Other violations that were also reported at a line.
    located: Vec<String>,
    derivations: BTreeMap<String, Vec<DerivationStep>>,
}

impl<'f> Session<'f> {
    pub fn new(fs: &'f dyn FileSystem, opts: Options) -> Session<'f> {
        let mut session = Session::with_env(fs, opts, prelude::base_env());
        session.library = fs.frozen_library();
        session
    }

    /// A session over a given environment (used while building the
    /// prelude itself).
    pub fn with_env(fs: &'f dyn FileSystem, opts: Options, mut env: Env) -> Session<'f> {
        if let Some(tier) = opts.tier {
            env.tier = tier;
        }
        env.arithmetic_by_hand = opts.policy.arithmetic_by_hand;
        env.symbols = opts.symbols;
        Session {
            fs,
            library: None,
            opts,
            env,
            loaded: BTreeSet::new(),
            root_imports: Vec::new(),
            root_setup: Vec::new(),
            decls: Vec::new(),
            diagnostics: Vec::new(),
            steps: BTreeMap::new(),
            use_violations: Vec::new(),
            located: Vec::new(),
            derivations: BTreeMap::new(),
        }
    }

    /// Checks a root source. `path` is used for diagnostics and import
    /// resolution.
    pub fn check(mut self, path: Option<&str>, source: &str) -> CheckResult {
        self.check_source(path, source);
        let violations = self.policy_violations();
        CheckResult {
            policy: self.opts.policy,
            root_imports: self.root_imports,
            root_setup: self.root_setup,
            decls: self.decls,
            diagnostics: self.diagnostics,
            violations,
            located_violations: {
                let mut located = self.use_violations;
                located.extend(self.located);
                located
            },
            env: self.env,
            steps: self.steps,
            derivations: self.derivations,
            root_path: path.map(str::to_string),
        }
    }

    fn check_root(&mut self, path: Option<&str>, commands: &[Command]) {
        if let Some(path) = path {
            self.loaded.insert(normalize_path(path));
        }
        let start = self.check_imports(path, commands);
        self.check_commands(path, &commands[start..]);
    }

    /// Check a leading block of imports and logic directives in source order.
    /// Custom starting environments and mutable files always use the ordinary
    /// command loop. Policies apply only to the root declarations that follow.
    fn check_imports(&mut self, path: Option<&str>, commands: &[Command]) -> usize {
        let Some(library) = self.library else {
            return 0;
        };
        let count = commands
            .iter()
            .take_while(|cmd| {
                matches!(
                    cmd,
                    Command::Import { .. } | Command::Logic(..) | Command::Mode(..)
                )
            })
            .count();
        let prefix = &commands[..count];
        if !prefix
            .iter()
            .any(|cmd| matches!(cmd, Command::Import { .. }))
        {
            return 0;
        }
        let tier = self.env.tier;
        if let Some(hit) = library.cache.borrow().as_ref().filter(|prev| {
            prev.path.as_deref() == path
                && prev.std_dir == self.opts.std_dir
                && prev.tier == tier
                && prev.prefix == prefix
        }) {
            self.env = hit.env.clone();
            self.env.arithmetic_by_hand = self.opts.policy.arithmetic_by_hand;
            self.env.symbols = self.opts.symbols;
            self.loaded = hit.loaded.clone();
            self.root_imports = hit.root_imports.clone();
            self.decls = hit.decls.clone();
            return count;
        }
        let before = self.diagnostics.len();
        self.check_commands(path, prefix);
        if self.diagnostics.len() == before {
            library.cache.replace(Some(CheckedImports {
                path: path.map(str::to_owned),
                std_dir: self.opts.std_dir.clone(),
                tier,
                prefix: prefix.to_vec(),
                env: self.env.clone(),
                loaded: self.loaded.clone(),
                root_imports: self.root_imports.clone(),
                decls: self.decls.clone(),
            }));
        }
        count
    }

    fn policy_violations(&self) -> Vec<String> {
        let mut out = Vec::new();
        for decl in &self.decls {
            if decl.is_imported {
                continue;
            }
            if self.opts.policy.deny_sorry && decl.uses_sorry {
                out.push(format!("theorem `{}` uses sorry", decl.name));
            }
            if self.opts.policy.deny_axioms && decl.status == DeclStatus::TrustedAxiom {
                out.push(format!(
                    "axiom `{}` is declared in the root file",
                    decl.name
                ));
            }
            if self.opts.policy.deny_classical && decl.mode == "classical" {
                out.push(format!("theorem `{}` uses classical reasoning", decl.name));
            }
        }
        out.extend(self.use_violations.iter().cloned());
        out
    }

    /// When the policy refuses `sorry` or classical reasoning, says where
    /// in the proof it entered, using the kernel's recording: the step
    /// that applied excluded middle, or the one that cited a classical or
    /// unfinished theorem.
    fn locate_tags(&mut self, path: Option<&str>, theorem: &str, derivation: &[DerivationStep]) {
        let policy = &self.opts.policy;
        let mut found_classical = false;
        let mut found_sorry = false;
        let mut diags = Vec::new();
        // A tactic's rules are spread over the entries that share its span.
        let ran = |span: Span, rule: &str| {
            derivation
                .iter()
                .any(|other| other.span == span && other.rules.count(rule) > 0)
        };
        for step in derivation {
            if policy.deny_classical && step.introduced.classical {
                found_classical = true;
                let how = if ran(step.span, "excluded_middle") {
                    "this step applies the law of excluded middle"
                } else {
                    "this step cites a theorem that was proved classically"
                };
                diags.push(
                    Diagnostic::new(
                        step.span,
                        format!(
                            "classical reasoning enters the proof here, and {} asks for a constructive proof",
                            policy.source_label()
                        ),
                    )
                    .note(how),
                );
            }
            if policy.deny_sorry && step.introduced.sorry {
                found_sorry = true;
                let how = if ran(step.span, "sorry") {
                    "this step leaves a goal unproved"
                } else {
                    "this step cites a theorem whose own proof is unfinished"
                };
                diags.push(
                    Diagnostic::new(
                        step.span,
                        format!(
                            "the proof is unfinished here, and {} asks for complete proofs",
                            policy.source_label()
                        ),
                    )
                    .note(how),
                );
            }
        }
        for diag in diags {
            self.diagnostics
                .push(Diag::from_diagnostic(Severity::Error, path, diag));
        }
        if found_classical {
            self.located
                .push(format!("theorem `{theorem}` uses classical reasoning"));
        }
        if found_sorry {
            self.located.push(format!("theorem `{theorem}` uses sorry"));
        }
    }

    /// Reports every tactic and imported theorem the script used that
    /// the policy does not permit, at the line where it was written.
    /// The proof itself is unaffected: these are course rules, not logic.
    /// Returns the lines where a tactic was refused, so advice about how
    /// that tactic behaved is not reported on top of the refusal.
    fn enforce_uses(
        &mut self,
        path: Option<&str>,
        theorem: &str,
        tactics: &[(&str, Span)],
        uses: &[hol_tactics::TheoremUse],
    ) -> BTreeSet<u32> {
        let mut refused_lines = BTreeSet::new();
        let policy = &self.opts.policy;
        let severity = if policy.advisory {
            Severity::Warning
        } else {
            Severity::Error
        };
        let label = policy.source_label();
        let mut reported = BTreeSet::new();
        for &(tactic, span) in tactics {
            let Some(problem) = policy.tactic_problem(tactic) else {
                continue;
            };
            let mut diag = Diagnostic::new(span, problem);
            if let Some(available) = policy.available_tactics() {
                diag = diag.note(format!(
                    "tactics available here: {}",
                    if available.is_empty() {
                        "none".to_string()
                    } else {
                        available.join(", ")
                    }
                ));
            }
            refused_lines.insert(span.line);
            self.diagnostics
                .push(Diag::from_diagnostic(severity, path, diag));
            if !policy.advisory && reported.insert(tactic.to_string()) {
                self.use_violations.push(format!(
                    "theorem `{theorem}` uses `{tactic}`, which {label} does not allow"
                ));
            }
        }
        for used in uses.iter().filter(|u| u.is_imported) {
            let name = used.name.to_string();
            let Some(problem) = policy.theorem_problem(&name) else {
                continue;
            };
            let diag = Diagnostic::new(used.span, problem).note(
                "a theorem you prove in this file may always be used, so you can state and prove this fact yourself first",
            );
            self.diagnostics
                .push(Diag::from_diagnostic(severity, path, diag));
            if !policy.advisory && reported.insert(format!("theorem {name}")) {
                self.use_violations.push(format!(
                    "theorem `{theorem}` cites `{name}`, which {label} does not allow"
                ));
            }
        }
        refused_lines
    }

    // Return the logical import name alongside the file we actually read.
    // Only a successful standard-library mapping gets a portable std/ name.
    fn resolve_import(&self, from: Option<&str>, import: &str) -> Option<(String, String, String)> {
        let raw = normalize_path(import);
        let relative = from.map(|from| normalize_path(&format!("{}/{import}", directory_of(from))));
        let candidates = relative.iter().chain(std::iter::once(&raw));
        if let Some(std_dir) = &self.opts.std_dir {
            for path in candidates.clone() {
                if let Some(tail) = path
                    .strip_prefix("std/")
                    .or_else(|| path.rsplit_once("/std/").map(|(_, tail)| tail))
                {
                    let mapped = normalize_path(&format!("{std_dir}/{tail}"));
                    if let Some(source) = self.fs.read_file(&mapped) {
                        return Some((mapped, source, format!("std/{tail}")));
                    }
                }
            }
        }
        for path in candidates {
            if let Some(source) = self.fs.read_file(path) {
                return Some((path.clone(), source, raw));
            }
        }
        None
    }

    /// The environment and diagnostics after checking, for callers that
    /// extend the environment rather than report on a file.
    pub fn into_parts(self) -> (Env, Vec<Diag>) {
        (self.env, self.diagnostics)
    }

    pub(crate) fn check_source(&mut self, path: Option<&str>, source: &str) {
        let parsed = parse_file(source);
        for error in parsed.errors {
            self.diagnostics.push(Diag::from_diagnostic(
                Severity::Error,
                path,
                Diagnostic::new(error.span, error.message),
            ));
        }
        if self.env.importing {
            self.check_commands(path, &parsed.file.commands);
        } else {
            self.root_setup = assignment::setup_text(source, &parsed.file.commands);
            self.check_root(path, &parsed.file.commands);
        }
    }

    fn check_commands(&mut self, path: Option<&str>, commands: &[Command]) {
        for command in commands {
            match command {
                Command::Import {
                    path: import,
                    alias,
                    span,
                } => {
                    self.import(path, import, alias.as_ref().map(|a| a.name.clone()), *span);
                }
                Command::Theorem { .. } => self.theorem(path, command),
                other => match elab_command(&mut self.env, other) {
                    Ok(names) => {
                        for declared in names {
                            self.record_declaration(other, &declared);
                        }
                    }
                    Err(diag) => {
                        self.diagnostics
                            .push(Diag::from_diagnostic(Severity::Error, path, diag));
                    }
                },
            }
        }
    }

    fn record_declaration(&mut self, command: &Command, name: &Name) {
        if let Command::Axiom { span, .. } = command {
            if let Some(info) = self.env.theorem_exact(name) {
                self.decls.push(Decl {
                    name: name.to_string(),
                    kind: "axiom".to_string(),
                    status: DeclStatus::TrustedAxiom,
                    mode: "constructive".to_string(),
                    axioms: vec![name.to_string()],
                    uses_sorry: false,
                    datatypes: vec![],
                    is_imported: self.env.importing,
                    line: span.line,
                    statement: print_term(&self.env, &info.statement),
                    tactics: vec![],
                    theorems: vec![],
                });
            }
        }
    }

    fn import(&mut self, from: Option<&str>, import: &str, alias: Option<String>, span: Span) {
        let Some((resolved, source, logical)) = self.resolve_import(from, import) else {
            self.diagnostics.push(Diag::from_diagnostic(
                Severity::Error,
                from,
                Diagnostic::new(span, format!("cannot find the imported file `{import}`")),
            ));
            return;
        };
        if !self.env.importing {
            self.root_imports.push(logical);
        }
        if !self.loaded.insert(resolved.clone()) {
            return;
        }
        let saved_mode = self.env.mode;
        let saved_tier = self.env.tier;
        let saved_importing = self.env.importing;
        self.env.importing = true;
        self.env.mode = Mode::Constructive;
        self.env.tier = Tier::Hol;
        if let Some(alias) = &alias {
            self.env.push_namespace(alias);
        }
        let before = self.diagnostics.len();
        self.check_source(Some(&resolved), &source);
        if alias.is_some() {
            self.env.pop_namespace();
        }
        self.env.mode = saved_mode;
        self.env.tier = saved_tier;
        self.env.importing = saved_importing;
        let count = self.diagnostics[before..]
            .iter()
            .filter(|d| d.severity == Severity::Error)
            .count();
        if count > 0 {
            self.diagnostics.push(Diag::from_diagnostic(
                Severity::Error,
                from,
                Diagnostic::new(
                    span,
                    format!(
                        "the imported file `{resolved}` has {count} error{}",
                        if count == 1 { "" } else { "s" }
                    ),
                ),
            ));
        }
    }

    fn theorem(&mut self, path: Option<&str>, command: &Command) {
        let Command::Theorem {
            name,
            params,
            statement,
            proof,
            span,
            header_span,
        } = command
        else {
            unreachable!()
        };
        let span = *span;
        let header = match elab_theorem_header(&self.env, name, params, statement, *header_span) {
            Ok(header) => header,
            Err(diag) => {
                self.diagnostics
                    .push(Diag::from_diagnostic(Severity::Error, path, diag));
                return;
            }
        };
        let statement_text = print_term(&self.env, &header.statement);
        let enclosing = hol_tactics::uses::start();
        let proved = prove(&self.env, &header, proof);
        let uses = hol_tactics::uses::finish(enclosing);
        let cited: Vec<String> = uses
            .iter()
            .filter(|u| u.is_imported)
            .map(|u| u.name.to_string())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        let tactics = policy::tactic_uses(proof);
        let importing = self.env.importing;
        let refused_lines = if importing {
            BTreeSet::new()
        } else {
            self.enforce_uses(path, &name.name, &tactics, &uses)
        };
        let (thm, steps, notes, derivation) = match proved {
            Ok(outcome) => (
                outcome.thm,
                outcome.steps,
                outcome.notes,
                Some(outcome.derivation),
            ),
            Err(failure) => {
                let mut diag = failure.diagnostic;
                diag.message = format!("theorem `{}` failed: {}", name.name, diag.message);
                if let Some(note) =
                    counterexample(&self.env, &header.statement, failure.goal.as_ref())
                {
                    diag = diag.note(note);
                }
                self.diagnostics
                    .push(Diag::from_diagnostic(Severity::Error, path, diag));
                // A failed proof leaves a hole so later proofs can still be
                // checked. The kernel propagates the hole to every dependent.
                let hole = sorry(&header.statement).expect("elaborated theorem is a proposition");
                (hole, failure.steps, failure.notes, None)
            }
        };
        for note in notes {
            if !refused_lines.contains(&note.span.line) {
                self.diagnostics
                    .push(Diag::from_diagnostic(Severity::Warning, path, note));
            }
        }
        let tags = thm.tags();
        let status = if derivation.is_none() {
            DeclStatus::Failed
        } else if tags.sorry {
            DeclStatus::Incomplete
        } else {
            DeclStatus::Accepted
        };
        let full_name = header.name.to_string();
        if !importing {
            self.steps.insert(full_name.clone(), (span, steps));
            if let Some(derivation) = derivation {
                self.locate_tags(path, &name.name, &derivation);
                self.derivations.insert(full_name.clone(), derivation);
            }
        }
        self.decls.push(Decl {
            name: full_name,
            kind: "theorem".to_string(),
            status,
            mode: if tags.classical {
                "classical"
            } else {
                "constructive"
            }
            .to_string(),
            axioms: tags.axioms.iter().map(ToString::to_string).collect(),
            uses_sorry: tags.sorry,
            datatypes: tags.datatypes.iter().map(ToString::to_string).collect(),
            is_imported: importing,
            line: span.line,
            statement: statement_text,
            tactics: distinct_tactics(tactics),
            theorems: cited,
        });
        self.env.add_theorem(TheoremInfo {
            name: header.name.clone(),
            params: header.params,
            statement: header.statement,
            status: if tags.sorry {
                Status::Incomplete
            } else {
                Status::Accepted
            },
            thm,
            is_imported: importing,
            span: Some(span),
        });
        if status != DeclStatus::Failed {
            self.env.note_declaration(header.name);
        }
    }
}

/// The search that also understands sets. Purely first-order statements
/// keep their fuller description unless formulas are shown in symbols.
fn small_world(env: &Env, statement: &Term) -> Option<String> {
    if !env.symbols && fol::first_order_countermodel(env, statement).is_some() {
        return None;
    }
    finite::finite_countermodel(env, statement)
}

/// Refuting the statement takes precedence over refuting one open goal.
/// A bad tactic can leave an impossible goal even for a valid theorem.
fn counterexample(env: &Env, statement: &Term, goal: Option<&Goal>) -> Option<String> {
    if let Some(model) = fol::propositional_countermodel(env, statement) {
        return Some(format!(
            "the statement is not a tautology: {}. No proof can close it; check the statement itself.",
            model.clause()
        ));
    }
    if let Some(model) = small_world(env, statement) {
        return Some(format!(
            "the statement is false when {model}. No proof can close it; check the statement itself."
        ));
    }
    if let Some(model) = fol::first_order_countermodel(env, statement) {
        return Some(format!(
            "the first-order statement is false in this finite world: {}. No proof can close it; check the statement itself.",
            model.describe()
        ));
    }
    if let Some(model) = arith::arithmetic_countermodel(env, statement) {
        return Some(format!(
            "the statement is false when {model}. No proof can close it; check the statement itself."
        ));
    }
    let goal = goal?;
    let formula = Term::imps(&goal.hyp_formulas(), &goal.target).ok()?;
    let reason = if let Some(model) = fol::propositional_countermodel(env, &formula) {
        format!(": {}", model.clause())
    } else if let Some(model) = small_world(env, &formula) {
        format!(": it is false when {model}")
    } else if let Some(model) = fol::first_order_countermodel(env, &formula) {
        format!(" in this finite world: {}", model.describe())
    } else {
        let model = arith::arithmetic_countermodel(env, &formula)?;
        format!(": it is false when {model}")
    };
    Some(format!("the open goal does not follow from the current hypotheses{reason}. Reconsider the earlier proof steps."))
}

/// Distinct tactic names used in a script, including nested blocks.
pub fn tactic_names(tactics: &[hol_syntax::Tactic]) -> Vec<String> {
    distinct_tactics(policy::tactic_uses(tactics))
}

fn distinct_tactics(uses: Vec<(&str, Span)>) -> Vec<String> {
    uses.into_iter()
        .map(|(name, _)| name.to_string())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect()
}

/// Convenience: check a root file from the real file system.
pub fn check_path(path: &str, opts: Options) -> Option<CheckResult> {
    let source = std::fs::read_to_string(path).ok()?;
    let fs = RealFs;
    Some(Session::new(&fs, opts).check(Some(path), &source))
}
