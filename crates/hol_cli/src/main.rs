//! Command-line checker for Cetacea 2.

use std::process::ExitCode;

use hol_session::{
    check_manifest, check_path, manifest_with_policy, Course, FrozenLibrary, Manifest, Options,
    Policy, Session, Severity, VirtualFs,
};
use hol_syntax::Tier;

const USAGE: &str = "usage: cetacea2 [options] FILE
       cetacea2 --course COURSE.json --list-sections
       cetacea2 --batch

checking:
  --tier fol|fol_nat|hol     logic tier when the file has no `logic` line
  --std DIR                  where `std/` imports resolve (default: lib)
  --json                     machine-readable report
  --derivation               for each finished proof, list the kernel
                             rules every tactic ran

policy:
  --strict                   no `sorry`, no root axioms
  --deny-sorry  --deny-axioms  --deny-classical
  --deny-tactics a,b         tactics that may not be used
  --allow-tactics a,b        the only tactics that may be used
  --deny-theorems p,q        imported theorems that may not be cited
                             (names or `*` patterns such as `add_*`)
  --allow-theorems p,q       the only imported theorems that may be cited
                             (`--allow-theorems none` for no library at all)
  --symbols                  show formulas as `∀ x : T, x ∈ A ∩ B` rather than
                             `forall x : T, x in inter(A, B)`
  --arithmetic-by-hand       `+`, `*` and other recursive functions do not
                             compute; proofs cite their equations
  --advisory                 report tactic and theorem rules as warnings

course sections:
  --course COURSE.json       a course definition with named sections
  --section ID               check under that section's tier and rules
  --list-sections            print each section's resolved rules

assignments:
  --make-assignment TITLE    print a manifest for the skeleton FILE
                             (includes the section's rules when one is given)
  --assignment MANIFEST.json grade FILE against a manifest

many files at once:
  --batch                    read requests from standard input, one JSON
                             object per line, and print one report per line;
                             a request has a `source` and may have a `tier`,
                             a `policy`, an `assignment` and `symbols`, and
                             can import only `std/` files";

fn usage() -> ExitCode {
    eprintln!("{USAGE}");
    ExitCode::from(2)
}

fn list(arg: Option<String>) -> Option<Vec<String>> {
    let text = arg?;
    if text == "none" {
        return Some(Vec::new());
    }
    Some(
        text.split(',')
            .map(|t| t.trim().to_string())
            .filter(|t| !t.is_empty())
            .collect(),
    )
}

fn describe_policy(policy: &Policy) -> Vec<String> {
    let mut lines = Vec::new();
    match policy.available_tactics() {
        Some(tactics) if tactics.is_empty() => lines.push("tactics: none".to_string()),
        Some(tactics) => lines.push(format!("tactics: only {}", tactics.join(", "))),
        None if policy.deny_tactics.is_empty() => lines.push("tactics: all".to_string()),
        None => lines.push(format!(
            "tactics: all except {}",
            policy.deny_tactics.join(", ")
        )),
    }
    let lists: Vec<_> = policy.theorem_allow_lists().collect();
    if lists.is_empty() {
        lines.push("library theorems: all".to_string());
    } else if lists.iter().any(|list| list.is_empty()) {
        lines.push("library theorems: none (only theorems proved in the file)".to_string());
    } else {
        let groups: Vec<_> = lists.iter().map(|list| list.join(", ")).collect();
        lines.push(format!("library theorems: only {}", groups.join(" AND ")));
    }
    if !policy.deny_theorems.is_empty() {
        lines.push(format!(
            "library theorems denied: {}",
            policy.deny_theorems.join(", ")
        ));
    }
    let mut flags = Vec::new();
    if policy.deny_sorry {
        flags.push("no sorry");
    }
    if policy.deny_axioms {
        flags.push("no root axioms");
    }
    if policy.deny_classical {
        flags.push("constructive only");
    }
    if policy.arithmetic_by_hand {
        flags.push("arithmetic by hand");
    }
    if policy.advisory {
        flags.push("advisory (warnings only)");
    }
    if !flags.is_empty() {
        lines.push(format!("also: {}", flags.join(", ")));
    }
    lines
}

/// The recorded derivation of every finished root theorem: one row per
/// tactic, in source order.
fn derivation_rows(
    result: &hol_session::CheckResult,
) -> Vec<(String, Vec<(u32, hol_session::analysis::KernelView)>)> {
    let mut theorems = Vec::new();
    for (name, recorded) in &result.derivations {
        let Some((span, steps)) = result.steps.get(name) else {
            continue;
        };
        let mut rows: Vec<(u32, hol_session::analysis::KernelView)> = steps
            .iter()
            .map(|step| {
                (
                    step.span.line,
                    hol_session::analysis::kernel_view(recorded, step.span),
                )
            })
            .collect();
        rows.sort_by_key(|(line, _)| *line);
        theorems.push((span.line, name.clone(), rows));
    }
    theorems.sort_by_key(|(line, _, _)| *line);
    theorems
        .into_iter()
        .map(|(_, name, rows)| (name, rows))
        .collect()
}

/// One line of `--batch` input.
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    source: String,
    #[serde(default)]
    tier: Option<String>,
    #[serde(default)]
    symbols: bool,
    #[serde(default)]
    policy: Option<Policy>,
    #[serde(default)]
    assignment: Option<Manifest>,
}

/// Every file of the library directory, so that a request can read
/// nothing else and an import prefix is checked only once.
fn library(dir: &str) -> std::io::Result<FrozenLibrary> {
    let mut fs = VirtualFs::default();
    for entry in std::fs::read_dir(dir)? {
        let path = entry?.path();
        if path.extension().is_some_and(|ext| ext == "ctea") {
            let name = path.file_name().unwrap_or_default().to_string_lossy();
            fs.add(&format!("{dir}/{name}"), &std::fs::read_to_string(&path)?);
        }
    }
    Ok(fs.freeze())
}

fn answer(library: &FrozenLibrary, base: &Options, line: &str) -> Result<String, String> {
    let request: Request = serde_json::from_str(line).map_err(|e| e.to_string())?;
    let mut opts = base.clone();
    if let Some(tier) = &request.tier {
        opts.tier = Some(Tier::parse(tier).ok_or(format!("unknown tier `{tier}`"))?);
    }
    opts.symbols |= request.symbols;
    let opts = opts.resolve(
        None,
        None,
        request.policy.as_ref(),
        request.assignment.as_ref(),
    )?;
    let result = Session::new(library, opts).check(Some("submission.ctea"), &request.source);
    let graded = request
        .assignment
        .as_ref()
        .map(|manifest| check_manifest(&result, manifest));
    let report = result.report_with_assignment(graded.as_ref());
    serde_json::to_string(&report).map_err(|e| e.to_string())
}

fn batch(base: Options) -> ExitCode {
    let dir = base.std_dir.clone().unwrap_or_else(|| "lib".to_string());
    let library = match library(&dir) {
        Ok(library) => library,
        Err(error) => {
            eprintln!("error: cannot read the library in `{dir}`: {error}");
            return ExitCode::from(2);
        }
    };
    for line in std::io::stdin().lines() {
        let Ok(line) = line else {
            return ExitCode::from(2);
        };
        let reply = answer(&library, &base, &line)
            .unwrap_or_else(|error| serde_json::json!({ "error": error }).to_string());
        // Standard output is flushed at the end of every line.
        println!("{reply}");
    }
    ExitCode::SUCCESS
}

/// Stack for the checking thread. Parsing, elaboration and the kernel
/// all recurse over terms, and a number is a tower of `succ`, so a
/// legitimate file can need far more stack than a main thread gets,
/// especially in a debug build. The reservation is virtual memory:
/// pages are committed only if they are used.
const CHECKER_STACK_BYTES: usize = 256 * 1024 * 1024;

fn main() -> ExitCode {
    let checker = std::thread::Builder::new()
        .name("checker".to_string())
        .stack_size(CHECKER_STACK_BYTES)
        .spawn(run);
    match checker.map(|handle| handle.join()) {
        Ok(Ok(code)) => code,
        // The checker panicked; its message is already on stderr.
        Ok(Err(_)) => ExitCode::from(101),
        Err(error) => {
            eprintln!("error: cannot start the checker thread: {error}");
            ExitCode::from(2)
        }
    }
}

fn run() -> ExitCode {
    let mut args = std::env::args().skip(1);
    let mut opts = Options {
        std_dir: Some("lib".to_string()),
        ..Options::default()
    };
    let mut flags = Policy::default();
    let mut json = false;
    let mut assignment: Option<String> = None;
    let mut make_assignment: Option<String> = None;
    let mut course_path: Option<String> = None;
    let mut section: Option<String> = None;
    let mut list_sections = false;
    let mut derivation = false;
    let mut batched = false;
    let mut file: Option<String> = None;
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "-h" | "--help" => {
                println!("{USAGE}");
                return ExitCode::SUCCESS;
            }
            "--strict" => {
                flags.deny_sorry = true;
                flags.deny_axioms = true;
            }
            "--deny-sorry" => flags.deny_sorry = true,
            "--deny-axioms" => flags.deny_axioms = true,
            "--deny-classical" => flags.deny_classical = true,
            "--arithmetic-by-hand" => flags.arithmetic_by_hand = true,
            "--symbols" => opts.symbols = true,
            "--advisory" => flags.advisory = true,
            "--deny-tactics" => match list(args.next()) {
                Some(items) => flags.deny_tactics.extend(items),
                None => return usage(),
            },
            "--allow-tactics" => match list(args.next()) {
                Some(items) => flags
                    .allow_tactics
                    .get_or_insert_with(Vec::new)
                    .extend(items),
                None => return usage(),
            },
            "--deny-theorems" => match list(args.next()) {
                Some(items) => flags.deny_theorems.extend(items),
                None => return usage(),
            },
            "--allow-theorems" => match list(args.next()) {
                Some(items) => flags
                    .allow_theorems
                    .get_or_insert_with(Vec::new)
                    .extend(items),
                None => return usage(),
            },
            "--course" => match args.next() {
                Some(path) => course_path = Some(path),
                None => return usage(),
            },
            "--section" => match args.next() {
                Some(id) => section = Some(id),
                None => return usage(),
            },
            "--list-sections" => list_sections = true,
            "--assignment" => match args.next() {
                Some(path) => assignment = Some(path),
                None => return usage(),
            },
            "--make-assignment" => match args.next() {
                Some(title) => make_assignment = Some(title),
                None => return usage(),
            },
            "--json" => json = true,
            "--batch" => batched = true,
            "--derivation" => derivation = true,
            "--std" => match args.next() {
                Some(dir) => opts.std_dir = Some(dir),
                None => return usage(),
            },
            "--no-std-map" => opts.std_dir = None,
            "--tier" => match args.next().as_deref().and_then(Tier::parse) {
                Some(tier) => opts.tier = Some(tier),
                None => return usage(),
            },
            other if other.starts_with("--") => return usage(),
            other => file = Some(other.to_string()),
        }
    }
    let unknown = flags.unknown_tactics();
    if !unknown.is_empty() {
        eprintln!("error: unknown tactic name: {}", unknown.join(", "));
        return ExitCode::from(2);
    }

    let course: Option<Course> = match &course_path {
        Some(path) => {
            let text = match std::fs::read_to_string(path) {
                Ok(text) => text,
                Err(_) => {
                    eprintln!("error: cannot read the course file `{path}`");
                    return ExitCode::from(2);
                }
            };
            match Course::parse(&text) {
                Ok(course) => Some(course),
                Err(message) => {
                    eprintln!("error: {path}: {message}");
                    return ExitCode::from(2);
                }
            }
        }
        None => None,
    };
    if list_sections {
        let Some(course) = &course else {
            eprintln!("error: --list-sections needs --course COURSE.json");
            return ExitCode::from(2);
        };
        if !course.title.is_empty() {
            println!("{}", course.title);
        }
        for entry in &course.sections {
            let resolved = course
                .resolve(&entry.id)
                .expect("a parsed course resolves every section");
            println!();
            if resolved.title.is_empty() {
                println!("{}", resolved.id);
            } else {
                println!("{}: {}", resolved.id, resolved.title);
            }
            if !resolved.description.is_empty() {
                println!("  {}", resolved.description);
            }
            println!(
                "  tier: {}",
                resolved.tier.as_deref().unwrap_or("(file default)")
            );
            for line in describe_policy(&resolved.policy) {
                println!("  {line}");
            }
        }
        return ExitCode::SUCCESS;
    }
    if batched {
        opts.policy = flags;
        return batch(opts);
    }
    let Some(file) = file else {
        return usage();
    };

    if section.is_some() && course.is_none() {
        eprintln!("error: --section needs --course COURSE.json");
        return ExitCode::from(2);
    }
    let manifest: Option<Manifest> = match &assignment {
        Some(path) => match std::fs::read_to_string(path)
            .ok()
            .and_then(|text| serde_json::from_str::<Manifest>(&text).ok())
        {
            Some(manifest) => Some(manifest),
            None => {
                eprintln!("error: cannot read the assignment manifest `{path}`");
                return ExitCode::from(2);
            }
        },
        None => None,
    };
    opts.policy = flags;
    let mut opts = match opts.resolve(course.as_ref(), section.as_deref(), None, manifest.as_ref())
    {
        Ok(opts) => opts,
        Err(message) => {
            eprintln!("error: {message}");
            return ExitCode::from(2);
        }
    };
    // Check the skeleton unrestricted and put its rules in the manifest.
    let skeleton_policy = make_assignment
        .as_ref()
        .map(|_| std::mem::take(&mut opts.policy));
    let tier_name = opts.tier.map(|t| t.name().to_string());
    let Some(result) = check_path(&file, opts) else {
        eprintln!("error: cannot read `{file}`");
        return ExitCode::from(2);
    };
    if let (Some(title), Some(policy)) = (make_assignment, skeleton_policy) {
        let manifest = manifest_with_policy(&result, &title, tier_name.as_deref(), policy);
        println!("{}", serde_json::to_string_pretty(&manifest).unwrap());
        return if result.has_errors() {
            ExitCode::from(1)
        } else {
            ExitCode::SUCCESS
        };
    }
    let report = manifest.as_ref().map(|m| check_manifest(&result, m));
    let verdict = result.report_with_assignment(report.as_ref());
    if json {
        let mut value = serde_json::to_value(&verdict).unwrap();
        if derivation {
            let mut all = serde_json::Map::new();
            for (name, steps) in derivation_rows(&result) {
                let rows: Vec<serde_json::Value> = steps
                    .into_iter()
                    .map(|(line, view)| {
                        serde_json::json!({
                            "line": line,
                            "rules": view.rules,
                            "equational_rules": view.equational,
                            "introduces": view.introduces,
                        })
                    })
                    .collect();
                all.insert(name, serde_json::Value::Array(rows));
            }
            value["derivations"] = serde_json::Value::Object(all);
        }
        println!("{value}");
    } else {
        let mut printed = false;
        for decl in result.decls.iter().filter(|d| !d.is_imported) {
            println!("{}", decl.render());
            printed = true;
        }
        if !printed && verdict.ok {
            println!("accepted file");
        }
        for diag in &result.diagnostics {
            if diag.severity == Severity::Error {
                eprintln!("{}", diag.render());
            } else {
                println!("{}", diag.render());
            }
        }
        if derivation {
            let source = std::fs::read_to_string(&file).unwrap_or_default();
            let lines: Vec<&str> = source.lines().collect();
            for (name, steps) in derivation_rows(&result) {
                println!("derivation of {name}:");
                for (line, view) in steps {
                    let text = lines
                        .get(line.saturating_sub(1) as usize)
                        .map(|l| l.trim())
                        .unwrap_or("");
                    let mut detail = view.rules.join(", ");
                    if view.equational > 0 {
                        let note = format!(
                            "{} equality step{}",
                            view.equational,
                            if view.equational == 1 { "" } else { "s" }
                        );
                        if detail.is_empty() {
                            detail = note;
                        } else {
                            detail.push_str(&format!(" (+{note})"));
                        }
                    }
                    if detail.is_empty() {
                        detail = "(uses a hypothesis as it stands)".to_string();
                    }
                    if !view.introduces.is_empty() {
                        detail.push_str(&format!("   [introduces {}]", view.introduces.join(", ")));
                    }
                    println!("  line {line:>3}  {text:<36} {detail}");
                }
            }
        }
        // Tactic and theorem rules were already reported at their lines.
        for violation in result
            .violations
            .iter()
            .filter(|v| !result.located_violations.contains(*v))
        {
            eprintln!("error: policy violation: {violation}");
        }
        if let Some(report) = &report {
            for violation in &report.violations {
                eprintln!("error: assignment violation: {violation}");
            }
            for theorem in &report.theorems {
                println!("assignment {}: {}", theorem.name, theorem.status);
            }
            println!(
                "assignment {}: {}",
                report.title,
                if report.complete {
                    "complete"
                } else {
                    "not complete"
                }
            );
        }
    }
    if verdict.ok {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}
