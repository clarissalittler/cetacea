//! WebAssembly exports for the browser UI.
//!
//! The calling convention is deliberately plain so the site needs no
//! generated glue: the host allocates a UTF-8 buffer with `c2_alloc`,
//! writes the source, calls an export, and reads back a length-prefixed
//! UTF-8 JSON response (four little-endian length bytes, then the bytes),
//! freeing both with `c2_free`. The standard library is embedded, so
//! `import ../std/prelude.ctea` and friends resolve to it.

use hol_session::{analyze, hints, Options, Policy, VirtualFs};
use hol_syntax::Tier;
use serde::Deserialize;

#[derive(Deserialize, Default)]
struct RequestOptions {
    #[serde(default)]
    tier: Option<String>,
    /// Show formulas in symbols: `x ∈ A ∩ B`.
    #[serde(default)]
    symbols: bool,
    #[serde(default)]
    deny_sorry: bool,
    #[serde(default)]
    deny_axioms: bool,
    #[serde(default)]
    deny_classical: bool,
    /// The path the source is checked as, for relative imports.
    #[serde(default)]
    path: Option<String>,
    /// An assignment manifest to check against.
    #[serde(default)]
    assignment: Option<hol_session::Manifest>,
    #[serde(default)]
    deny_tactics: Vec<String>,
    /// A complete policy, combined restrictively with the flags above.
    #[serde(default)]
    policy: Option<Policy>,
    /// A course definition and the section of it to check under.
    #[serde(default)]
    course: Option<hol_session::Course>,
    #[serde(default)]
    section: Option<String>,
}

impl RequestOptions {
    fn parse(text: &str) -> Result<RequestOptions, String> {
        serde_json::from_str(text).map_err(|error| format!("invalid checker options: {error}"))
    }

    fn options(&self) -> Result<Options, String> {
        Options {
            tier: self.tier.as_deref().and_then(Tier::parse),
            policy: Policy {
                deny_sorry: self.deny_sorry,
                deny_axioms: self.deny_axioms,
                deny_classical: self.deny_classical,
                deny_tactics: self.deny_tactics.clone(),
                ..Policy::default()
            },
            std_dir: Some("lib".to_string()),
            symbols: self.symbols,
        }
        .resolve(
            self.course.as_ref(),
            self.section.as_deref(),
            self.policy.as_ref(),
            self.assignment.as_ref(),
        )
    }

    fn path(&self) -> &str {
        self.path.as_deref().unwrap_or("main.ctea")
    }
}

/// The embedded standard library.
pub fn standard_library() -> VirtualFs {
    let mut fs = VirtualFs::default();
    fs.add(
        "lib/prelude.ctea",
        include_str!("../../../lib/prelude.ctea"),
    );
    fs.add("lib/prop.ctea", include_str!("../../../lib/prop.ctea"));
    fs.add("lib/fol.ctea", include_str!("../../../lib/fol.ctea"));
    fs.add("lib/eq.ctea", include_str!("../../../lib/eq.ctea"));
    fs.add("lib/set.ctea", include_str!("../../../lib/set.ctea"));
    fs.add("lib/nat.ctea", include_str!("../../../lib/nat.ctea"));
    fs.add(
        "lib/modular.ctea",
        include_str!("../../../lib/modular.ctea"),
    );
    fs.add("lib/fun.ctea", include_str!("../../../lib/fun.ctea"));
    fs.add("lib/list.ctea", include_str!("../../../lib/list.ctea"));
    fs.add("lib/finite.ctea", include_str!("../../../lib/finite.ctea"));
    fs.add("lib/card.ctea", include_str!("../../../lib/card.ctea"));
    fs.add("lib/graph.ctea", include_str!("../../../lib/graph.ctea"));
    fs.add("lib/count.ctea", include_str!("../../../lib/count.ctea"));
    fs.add("lib/choose.ctea", include_str!("../../../lib/choose.ctea"));
    fs.add(
        "lib/integers.ctea",
        include_str!("../../../lib/integers.ctea"),
    );
    fs.add(
        "lib/divisibility.ctea",
        include_str!("../../../lib/divisibility.ctea"),
    );
    fs.add(
        "lib/language.ctea",
        include_str!("../../../lib/language.ctea"),
    );
    fs.add("lib/gcd.ctea", include_str!("../../../lib/gcd.ctea"));
    fs.add(
        "lib/function.ctea",
        include_str!("../../../lib/function.ctea"),
    );
    fs.add(
        "lib/relation.ctea",
        include_str!("../../../lib/relation.ctea"),
    );
    fs.add("lib/hoare.ctea", include_str!("../../../lib/hoare.ctea"));
    fs.add("lib/reals.ctea", include_str!("../../../lib/reals.ctea"));
    fs.add(
        "lib/probability.ctea",
        include_str!("../../../lib/probability.ctea"),
    );
    fs.add(
        "lib/multigraph.ctea",
        include_str!("../../../lib/multigraph.ctea"),
    );
    fs.add("lib/degree.ctea", include_str!("../../../lib/degree.ctea"));
    fs.add(
        "lib/isomorphism.ctea",
        include_str!("../../../lib/isomorphism.ctea"),
    );
    fs.add(
        "lib/numbers.ctea",
        include_str!("../../../lib/numbers.ctea"),
    );
    fs.add(
        "lib/qualified_prelude.ctea",
        include_str!("../../../lib/qualified_prelude.ctea"),
    );
    fs
}

thread_local! {
    static LIBRARY: hol_session::FrozenLibrary = standard_library().freeze();
}

/// Runs the analysis on a source with JSON options; returns JSON.
pub fn analyze_json(source: &str, options: &str) -> String {
    let opts = match RequestOptions::parse(options) {
        Ok(opts) => opts,
        Err(problem) => return serde_json::json!({ "error": problem }).to_string(),
    };
    let options = match opts.options() {
        Ok(options) => options,
        Err(problem) => return serde_json::json!({ "error": problem }).to_string(),
    };
    let analysis = LIBRARY.with(|fs| {
        analyze(
            fs,
            options,
            Some(opts.path()),
            source,
            opts.assignment.as_ref(),
        )
    });
    serde_json::to_string(&analysis).unwrap_or_else(|e| format!("{{\"error\":\"{e}\"}}"))
}

/// Tactic hints at a line; returns JSON.
pub fn hints_json(source: &str, options: &str, line: u32) -> String {
    let Ok(opts) = RequestOptions::parse(options) else {
        return "[]".to_owned();
    };
    let Ok(options) = opts.options() else {
        return "[]".to_owned();
    };
    let hints = LIBRARY.with(|fs| hints(fs, options, Some(opts.path()), source, line));
    serde_json::to_string(&hints).unwrap_or_else(|e| format!("{{\"error\":\"{e}\"}}"))
}

fn response(text: String) -> *mut u8 {
    let bytes = text.into_bytes();
    let len = bytes.len() as u32;
    let mut buffer = Vec::with_capacity(bytes.len() + 4);
    buffer.extend_from_slice(&len.to_le_bytes());
    buffer.extend_from_slice(&bytes);
    let mut boxed = buffer.into_boxed_slice();
    let ptr = boxed.as_mut_ptr();
    std::mem::forget(boxed);
    ptr
}

/// # Safety
/// `ptr` must point to `len` readable bytes allocated by `c2_alloc`.
unsafe fn read(ptr: *const u8, len: usize) -> String {
    if ptr.is_null() {
        return String::new();
    }
    let slice = std::slice::from_raw_parts(ptr, len);
    String::from_utf8_lossy(slice).into_owned()
}

#[no_mangle]
pub extern "C" fn c2_alloc(len: usize) -> *mut u8 {
    let mut buffer = Vec::<u8>::with_capacity(len.max(1));
    let ptr = buffer.as_mut_ptr();
    std::mem::forget(buffer);
    ptr
}

/// # Safety
/// `ptr` must come from `c2_alloc` or a response, with the same `len`
/// (for responses, the payload length plus four).
#[no_mangle]
pub unsafe extern "C" fn c2_free(ptr: *mut u8, len: usize) {
    if !ptr.is_null() {
        drop(Vec::from_raw_parts(ptr, 0, len.max(1)));
    }
}

#[no_mangle]
pub extern "C" fn c2_version() -> *mut u8 {
    response(format!("\"{}\"", env!("CARGO_PKG_VERSION")))
}

/// # Safety
/// Both pointers must be valid for their lengths.
#[no_mangle]
pub unsafe extern "C" fn c2_analyze(
    source_ptr: *const u8,
    source_len: usize,
    options_ptr: *const u8,
    options_len: usize,
) -> *mut u8 {
    let source = read(source_ptr, source_len);
    let options = read(options_ptr, options_len);
    response(analyze_json(&source, &options))
}

/// # Safety
/// Both pointers must be valid for their lengths.
#[no_mangle]
pub unsafe extern "C" fn c2_hints(
    source_ptr: *const u8,
    source_len: usize,
    options_ptr: *const u8,
    options_len: usize,
    line: u32,
) -> *mut u8 {
    let source = read(source_ptr, source_len);
    let options = read(options_ptr, options_len);
    response(hints_json(&source, &options, line))
}
