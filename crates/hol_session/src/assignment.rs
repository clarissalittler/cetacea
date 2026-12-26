//! Assignment manifests: the tier, policy, allowed imports, and the
//! theorem statements a submission must keep. An instructor generates a
//! manifest from the skeleton file they hand out; the checker fails a
//! submission that changes a statement, drops a theorem, or imports
//! something the assignment does not allow.

use hol_elab::TheoremInfo;
use hol_kernel::{Name, Term, TermView, Type};
use hol_syntax::Command;
use serde::{Deserialize, Serialize};

use crate::{CheckResult, Decl, DeclStatus, Policy};

#[derive(Clone, Debug, Default, Serialize, Deserialize, PartialEq, Eq)]
pub struct ManifestTheorem {
    pub name: String,
    /// The statement as the checker prints it.
    pub statement: String,
    /// Older manifests only carry the printed statement.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub signature: Option<Vec<Symbol>>,
}

impl ManifestTheorem {
    fn matches(&self, result: &CheckResult, decl: &Decl) -> bool {
        match &self.signature {
            Some(expected) => *expected == theorem_signature(result, &decl.name),
            None => self.statement == decl.statement,
        }
    }
}

/// A flat prefix encoding keeps even deeply nested terms within JSON
/// recursion limits. Parameter positions and bound indices ignore spelling.
/// Hypotheses are already premises of the elaborated statement.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum Symbol {
    TypeParams(usize),
    Param,
    TypeVar(usize),
    NamedTypeVar(String),
    Con(String, usize),
    App,
    Lam,
    Bound(u32),
    Var(usize),
    Free(String),
    Const(String),
}

fn signature(info: &TheoremInfo) -> Vec<Symbol> {
    fn ty(out: &mut Vec<Symbol>, types: &[Name], t: &Type) {
        match t {
            Type::Var(name) => out.push(
                types
                    .iter()
                    .position(|n| n == name)
                    .map_or_else(|| Symbol::NamedTypeVar(name.to_string()), Symbol::TypeVar),
            ),
            Type::Con(name, args) => {
                out.push(Symbol::Con(name.to_string(), args.len()));
                for arg in args {
                    ty(out, types, arg);
                }
            }
        }
    }
    fn term(out: &mut Vec<Symbol>, types: &[Name], vars: &[(Name, Type)], t: &Term) {
        match t.view() {
            TermView::App(f, x) => {
                out.push(Symbol::App);
                term(out, types, vars, f);
                term(out, types, vars, x);
            }
            TermView::Lam(_, domain, body) => {
                out.push(Symbol::Lam);
                ty(out, types, domain);
                term(out, types, vars, body);
            }
            TermView::Bound(i, _) => out.push(Symbol::Bound(i)),
            TermView::Free(name, t) => {
                if let Some(i) = vars.iter().position(|(n, v)| n == name && v == t) {
                    out.push(Symbol::Var(i));
                } else {
                    out.push(Symbol::Free(name.to_string()));
                    ty(out, types, t);
                }
            }
            TermView::Const(name, t) => {
                out.push(Symbol::Const(name.to_string()));
                ty(out, types, t);
            }
        }
    }

    let types = info.type_params();
    let vars = info.term_params();
    let mut out = vec![Symbol::TypeParams(types.len())];
    for (_, t) in &vars {
        out.push(Symbol::Param);
        ty(&mut out, &types, t);
    }
    term(&mut out, &types, &vars, &info.statement);
    out
}

fn theorem_signature(result: &CheckResult, name: &str) -> Vec<Symbol> {
    signature(
        result
            .env
            .theorem_exact(&Name::new(name))
            .expect("checked theorem is in the environment"),
    )
}

#[derive(Clone, Debug, Default, Serialize, Deserialize, PartialEq, Eq)]
pub struct Manifest {
    #[serde(default)]
    pub title: String,
    /// `fol`, `fol_nat`, or `hol`.
    #[serde(default)]
    pub tier: Option<String>,
    #[serde(default)]
    pub policy: Policy,
    /// Omitted means unrestricted. An explicit empty list forbids imports.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub allowed_imports: Option<Vec<String>>,
    /// Definitions and other declarations the theorems are about, as they
    /// were written, without comments. Changing one would change what the
    /// theorems say. Older manifests have none.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub setup: Vec<String>,
    #[serde(default)]
    pub theorems: Vec<ManifestTheorem>,
}

#[derive(Clone, Debug, Serialize)]
pub struct AssignmentTheoremStatus {
    pub name: String,
    pub expected: String,
    pub status: String,
}

#[derive(Clone, Debug, Serialize)]
pub struct AssignmentReport {
    pub title: String,
    pub violations: Vec<String>,
    pub theorems: Vec<AssignmentTheoremStatus>,
    pub complete: bool,
}

/// The declarations of a file other than imports, modes and theorems, each
/// on one line.
pub(crate) fn setup_text(source: &str, commands: &[Command]) -> Vec<String> {
    let lines: Vec<&str> = source.lines().collect();
    let start = |cmd: &Command| (cmd.span().line.saturating_sub(1) as usize).min(lines.len());
    let mut out = Vec::new();
    for (i, cmd) in commands.iter().enumerate() {
        if matches!(
            cmd,
            Command::Import { .. }
                | Command::Logic(..)
                | Command::Mode(..)
                | Command::Theorem { .. }
        ) {
            continue;
        }
        let end = commands.get(i + 1).map_or(lines.len(), start);
        let words: Vec<&str> = lines[start(cmd)..end.max(start(cmd))]
            .iter()
            .flat_map(|line| line.split("--").next().unwrap_or("").split_whitespace())
            .collect();
        out.push(words.join(" "));
    }
    out
}

/// Builds a manifest from a checked skeleton: every root theorem's
/// statement is pinned and the root's imports become the allowed set.
pub fn manifest_from_result(result: &CheckResult, title: &str, tier: Option<&str>) -> Manifest {
    manifest_with_policy(result, title, tier, Policy::default())
}

/// Like [`manifest_from_result`], with the rules of a course section (or
/// any other policy) written into the manifest, so the assignment is
/// graded under them wherever it is checked.
pub fn manifest_with_policy(
    result: &CheckResult,
    title: &str,
    tier: Option<&str>,
    policy: Policy,
) -> Manifest {
    Manifest {
        title: title.to_string(),
        tier: tier.map(str::to_string),
        policy: Policy {
            deny_sorry: true,
            deny_axioms: true,
            ..policy
        },
        allowed_imports: Some(result.root_imports.clone()),
        setup: result.root_setup.clone(),
        theorems: result
            .decls
            .iter()
            .filter(|d| !d.is_imported && d.kind == "theorem")
            .map(|d| ManifestTheorem {
                name: d.name.clone(),
                statement: d.statement.clone(),
                signature: Some(theorem_signature(result, &d.name)),
            })
            .collect(),
    }
}

/// Checks a submission's result against a manifest.
pub fn check_manifest(result: &CheckResult, manifest: &Manifest) -> AssignmentReport {
    let mut violations = Vec::new();
    if let Some(allowed) = &manifest.allowed_imports {
        for import in &result.root_imports {
            if !allowed.iter().any(|a| crate::normalize_path(a) == *import) {
                violations.push(format!(
                    "the import `{import}` is not allowed in this assignment"
                ));
            }
        }
    }
    for expected in &manifest.setup {
        if !result.root_setup.contains(expected) {
            violations.push(format!(
                "a definition of the assignment was changed or removed: `{expected}`"
            ));
        }
    }
    let mut theorems = Vec::new();
    let mut complete = result.ok();
    for expected in &manifest.theorems {
        let found = result
            .decls
            .iter()
            .find(|d| !d.is_imported && d.kind == "theorem" && d.name == expected.name);
        let status = match found {
            None => {
                violations.push(format!("the theorem `{}` is missing", expected.name));
                "missing".to_string()
            }
            Some(decl) if !expected.matches(result, decl) => {
                let detail = if decl.statement == expected.statement {
                    "the parameters or types differ".to_string()
                } else {
                    format!(
                        "expected `{}`, found `{}`",
                        expected.statement, decl.statement
                    )
                };
                violations.push(format!(
                    "the statement of `{}` was changed: {detail}",
                    expected.name
                ));
                "changed".to_string()
            }
            Some(decl) => {
                complete &= decl.status == DeclStatus::Accepted;
                match decl.status {
                    DeclStatus::Accepted => "accepted",
                    DeclStatus::Incomplete => "incomplete",
                    DeclStatus::TrustedAxiom => "axiom",
                    DeclStatus::Failed => "failed",
                }
                .to_string()
            }
        };
        theorems.push(AssignmentTheoremStatus {
            name: expected.name.clone(),
            expected: expected.statement.clone(),
            status,
        });
    }
    let complete = complete && violations.is_empty();
    AssignmentReport {
        title: manifest.title.clone(),
        violations,
        theorems,
        complete,
    }
}
