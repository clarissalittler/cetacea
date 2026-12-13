//! Goals and the proof state.
//!
//! A goal is a context (eigenvariables and named hypotheses) and a
//! target. A tactic replaces the current goal by subgoals together with a
//! justification: a function from the subgoals' theorems to the goal's
//! theorem. The proof state stores justifications in preorder alongside
//! the open goals. Finishing the proof runs every justification through
//! the kernel, children first.

use std::collections::BTreeSet;

use hol_kernel::{Name, Tags, Term, Thm};
use hol_syntax::Span;

#[derive(Clone, Debug)]
pub struct Goal {
    /// Eigenvariables introduced so far, in order.
    pub vars: Vec<Term>,
    /// Named hypotheses, in order of introduction.
    pub hyps: Vec<(Name, Term)>,
    pub target: Term,
}

impl Goal {
    pub fn hyp(&self, name: &str) -> Option<&Term> {
        self.hyps
            .iter()
            .rev()
            .find(|(n, _)| n.as_str() == name)
            .map(|(_, t)| t)
    }

    pub fn has_var(&self, name: &str) -> bool {
        self.vars.iter().any(|v| {
            v.as_free()
                .map(|(n, _)| n.as_str() == name)
                .unwrap_or(false)
        })
    }

    /// True when `name` is already a hypothesis or variable name.
    pub fn name_in_use(&self, name: &str) -> bool {
        self.hyp(name).is_some() || self.has_var(name)
    }

    /// Every name that a fresh binder must avoid.
    pub fn taken_names(&self) -> BTreeSet<Name> {
        let mut names: BTreeSet<Name> = self.target.free_var_names();
        for (name, hyp) in &self.hyps {
            names.insert(name.clone());
            names.extend(hyp.free_var_names());
        }
        for var in &self.vars {
            if let Some((n, _)) = var.as_free() {
                names.insert(n.clone());
            }
        }
        names
    }

    pub fn hyp_formulas(&self) -> Vec<Term> {
        self.hyps.iter().map(|(_, t)| t.clone()).collect()
    }
}

pub type Justification = Box<dyn Fn(&[Thm]) -> hol_kernel::Result<Thm>>;

// Tactics always work on the first open goal, replacing it by its
// children in order. That gives us the proof tree in preorder, so each
// justification only needs to remember how many subproofs follow it.
struct Node {
    just: Justification,
    children: usize,
    span: Span,
}

/// What the kernel did on behalf of one tactic: the primitive rules it
/// ran and any trust tags that first appear at it.
///
/// A tactic works in two phases, and both are recorded. While it runs,
/// it may build theorems directly (instantiating a cited theorem,
/// rewriting, simplifying); those entries have no `concl`. When the
/// proof is finished, each node of the proof tree runs its
/// justification; those entries carry the node's conclusion.
///
/// This is a recording for explanations and diagnostics. It plays no
/// part in checking. Rules a tactic tried on the way to an answer are
/// listed too, so it shows what the tactic did, not a minimal proof.
#[derive(Clone, Debug)]
pub struct DerivationStep {
    pub span: Span,
    /// How many times each primitive rule ran, in order of first use.
    pub rules: hol_kernel::record::RuleCounts,
    /// The theorem a proof-tree node established, when this entry is one.
    pub concl: Option<Term>,
    /// Tags on this node's theorem that none of its subproofs carried:
    /// where `classical`, `sorry`, or an axiom entered the proof.
    pub introduced: Tags,
}

fn tags_minus(all: &Tags, known: &Tags) -> Tags {
    Tags {
        classical: all.classical && !known.classical,
        sorry: all.sorry && !known.sorry,
        axioms: all.axioms.difference(&known.axioms).cloned().collect(),
        datatypes: all
            .datatypes
            .difference(&known.datatypes)
            .cloned()
            .collect(),
    }
}

fn finish_node(
    nodes: &mut std::slice::Iter<'_, Node>,
    trace: &mut Option<Vec<DerivationStep>>,
) -> hol_kernel::Result<Thm> {
    let node = nodes.next().expect("each goal was closed");
    let thms = (0..node.children)
        .map(|_| finish_node(nodes, trace))
        .collect::<hol_kernel::Result<Vec<_>>>()?;
    let Some(steps) = trace else {
        return (node.just)(&thms);
    };
    let enclosing = hol_kernel::record::start();
    let result = (node.just)(&thms);
    let rules = hol_kernel::record::finish(enclosing);
    let thm = result?;
    let known = thms
        .iter()
        .fold(Tags::none(), |acc, child| acc.union(child.tags()));
    steps.push(DerivationStep {
        span: node.span,
        rules,
        concl: Some(thm.concl().clone()),
        introduced: tags_minus(thm.tags(), &known),
    });
    Ok(thm)
}

pub struct ProofState {
    nodes: Vec<Node>,
    /// Open goals, current goal first.
    goals: Vec<Goal>,
    /// The tactic currently running; nodes closed now belong to it.
    pub at: Span,
    /// Whether to record what the kernel does. Off for imported files,
    /// whose derivations nobody will look at.
    pub recording: bool,
    /// The recording made by the last successful [`ProofState::finish`],
    /// in the order the kernel built the theorems (subproofs first).
    pub derivation: Vec<DerivationStep>,
}

impl ProofState {
    pub fn new(goal: Goal) -> ProofState {
        ProofState {
            nodes: Vec::new(),
            goals: vec![goal],
            at: Span::default(),
            recording: true,
            derivation: Vec::new(),
        }
    }

    pub fn current(&self) -> Option<&Goal> {
        self.goals.first()
    }

    pub fn open_count(&self) -> usize {
        self.goals.len()
    }

    pub fn goals(&self) -> &[Goal] {
        &self.goals
    }

    /// Replace the current goal with its subgoals in proof order.
    pub fn close(&mut self, subgoals: Vec<Goal>, just: Justification) {
        self.nodes.push(Node {
            just,
            children: subgoals.len(),
            span: self.at,
        });
        self.goals.splice(..1, subgoals);
    }

    /// Run each justification once its children have been proved.
    pub fn finish(&mut self) -> Result<Thm, String> {
        if !self.goals.is_empty() {
            return Err("the proof still has open goals".to_string());
        }
        let mut trace = self.recording.then(Vec::new);
        let mut nodes = self.nodes.iter();
        let thm = finish_node(&mut nodes, &mut trace).map_err(|e| e.to_string())?;
        debug_assert!(nodes.next().is_none());
        self.derivation = trace.unwrap_or_default();
        Ok(thm)
    }
}
