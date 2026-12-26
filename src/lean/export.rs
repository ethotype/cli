//! Compile a trusted local rule or proof and return only checked data.
//!
//! Lean files can run code while they are compiled. The unmodified verifier checks the result again in a new
//! process, which never sees the author's modules.
use super::{Limit, Log, check, compiler, modules};
use crate::{
    composition,
    content::{hex, sha256},
    error::{Error, Kind, Result},
    identity, inputs, invalid, lean_source,
    models::{self, Encoding, Export, Layer, Rule, Shelf},
    need,
    sys::{self, Limits, TempDir},
    toolchain::{self, Lean},
};
use std::{
    ffi::{OsStr, OsString},
    fmt::Write,
    path::{Path, PathBuf},
    time::{Duration, Instant},
};

/// The author's model: a trusted source file and the export that rules pin. On a model in several parts there
/// can be libraries, from the lowest one upwards: each a trusted source file and the library that a proof names.
#[derive(Debug, Clone, Copy)]
pub struct Own<'a> {
    pub source: &'a Path,
    pub definitions: Export<'a>,
    pub libraries: &'a [(PathBuf, Layer)],
}

impl Own<'_> {
    /// The libraries without their sources, as the verifier gets them.
    fn layers(&self) -> Vec<Layer> {
        self.libraries.iter().map(|(_, layer)| layer.clone()).collect()
    }
}

/// How Lean 4.36 and 4.37 begin the message that a term does not have the expected type, without the first letter,
/// which earlier versions wrote small.
const MISMATCH: &str = "ype mismatch";
/// The option of Lean that lets the elaborator unfold a `match` like any other definition.
const UNFOLDED: &str = "smartUnfolding=false";
/// The time that a second compilation of a proof has at least.
const MORE: Duration = Duration::from_secs(60);

/// An error without a text, because Lean has already printed the reason.
fn printed() -> Error {
    invalid!("")
}

/// Add the reason to the messages, unless Lean did.
pub fn explain(err: &Error, log: &mut Log) {
    if !err.text.is_empty() {
        log.say(&format!("Export failed: {err}"));
    }
}

/// A private folder in which the author's files are modules.
struct Workshop<'a> {
    lean: &'static Lean,
    work: TempDir,
    log: &'a mut Log,
    limit: Limit,
}

impl<'a> Workshop<'a> {
    fn new(lean: &'static Lean, log: &'a mut Log, limit: Limit) -> Result<Self> {
        Ok(Self { lean, work: TempDir::new()?, log, limit })
    }

    fn path(&self, name: &str) -> PathBuf {
        self.work.path().join(name)
    }

    fn write(&self, name: &str, data: &[u8]) -> Result<PathBuf> {
        let path = self.path(name);
        sys::create_new(&path, data)?;
        Ok(path)
    }

    fn copy(&self, source: &Path, name: &str) -> Result<PathBuf> {
        self.write(name, &std::fs::read(source).map_err(|err| Error::file(source, err))?)
    }

    fn compile(&mut self, title: &Path, sources: &[PathBuf]) -> Result {
        modules::stage(self.lean, self.work.path(), self.log, self.limit)?;
        self.log.say(&format!("Compiling {}…", title.file_name().unwrap_or_default().to_string_lossy()));
        let packer = self.write("PccPack.lean", lean_source!("PccPack.lean"))?;
        for source in std::iter::once(&packer).chain(sources) {
            if !modules::compile(self.lean, source, self.work.path(), self.log, self.limit)? {
                return Err(printed());
            }
        }
        Ok(())
    }

    /// Compile the proof of a developer, after everything that it imports.
    ///
    /// The table of a rule has a `match` written out as the `casesOn` of its type. Lean's elaborator keeps the
    /// `match` of a theorem folded, which it calls smart unfolding. So it does not see that a theorem about the
    /// rule proves `Target.property`, and reports a type mismatch. The kernel folds nothing, and it is the kernel
    /// that compares the theorem with the rule, see Prove.lean. So a proof that Lean refuses with a type mismatch
    /// is compiled once more without smart unfolding. What Lean accepts then is checked like every other proof.
    ///
    /// A proof that Lean accepts the first time is compiled as it always was, so its table stays the same. One
    /// that Lean refuses both times has the messages of the first time, and the second one costs it no more
    /// than `MORE` or four times as long as the first.
    fn compile_proof(&mut self, proof: &Path) -> Result {
        let (mut first, started) = (Log::quiet(), Instant::now());
        let passed = modules::compile(self.lean, proof, self.work.path(), &mut first, self.limit)?;
        if !passed && first.text().contains(MISMATCH) {
            let limit = self.limit.within(MORE.max(4 * started.elapsed()));
            let mut second = Log::quiet();
            let again = modules::compile_with(self.lean, proof, self.work.path(), &[UNFOLDED], &mut second, limit);
            if again.is_ok_and(|passed| passed) {
                self.log.pass(&second);
                self.log.say(
                    "Lean reported a type mismatch in this proof and accepted it without smart unfolding. Ethotype \
                     goes on with that: the kernel compares the theorem with the rule, and it folds no match. For \
                     your editor, put set_option smartUnfolding false in before the theorem.",
                );
                return Ok(());
            }
        }
        self.log.pass(&first);
        if passed { Ok(()) } else { Err(printed()) }
    }

    /// The output of Prove.lean with these arguments.
    fn produce(&mut self, args: &[OsString]) -> Result<Vec<u8>> {
        let program = self.write("Prove.lean", lean_source!("Prove.lean"))?;
        self.run(&program, args)
    }

    fn run(&mut self, program: &Path, args: &[OsString]) -> Result<Vec<u8>> {
        let mut command = compiler(self.lean, self.work.path())?;
        command.current_dir(self.work.path()).arg("--run").arg(program).args(args);
        let (status, output) = self.log.run(&mut command, self.limit, Limits::default(), true)?;
        if status.success() { Ok(output) } else { Err(printed()) }
    }

    /// The sources of the author's model and libraries as modules, and what tells the Lean programs to load the
    /// texts that the checker has in their place.
    fn own(&self, own: Own) -> Result<(Vec<PathBuf>, Vec<OsString>)> {
        let (mut sources, mut args) = (vec![model(self, own.source)?.1], own.definitions.args());
        for (at, (source, layer)) in own.libraries.iter().enumerate() {
            sources.push(model(self, source)?.1);
            let path = self.write(&format!("library-{at}.ndjson"), &layer.library.text()?)?;
            args.extend(Shelf { cid: &layer.cid, path: &path }.args());
        }
        Ok((sources, args))
    }

    /// Ask the verifier about the table that Prove.lean wrote.
    fn check(&mut self, question: check::Question, definitions: Option<Export>) -> Result<String> {
        check::ask(question, definitions, self.log, self.limit)
            .map_err(|err| if err.kind == Kind::Invalid { invalid!("{REJECTED}") } else { err })
    }
}

const REJECTED: &str = "Wallet rejected the exported table";

/// The Lean that will check what an author makes with this model. It also compiles it.
fn lean(own: Option<Own>) -> &'static Lean {
    own.map_or(&toolchain::FIRST, |own| own.definitions.encoding.lean())
}

/// The module name of a source file. It becomes part of generated Lean code.
fn module(source: &Path) -> Option<&str> {
    let name = source.file_stem()?.to_str()?;
    let start = |c: char| c.is_alphabetic() || c == '_';
    let valid = source.extension()? == OsStr::new("lean")
        && name.starts_with(start)
        && name.chars().all(|c| start(c) || c.is_numeric());
    valid.then_some(name)
}

fn model<'a>(shop: &Workshop, source: &'a Path) -> Result<(&'a str, PathBuf)> {
    let name = module(source).ok_or_else(|| invalid!("Expected Name.lean with the definitions of the model"))?;
    Ok((name, shop.copy(source, &format!("{name}.lean"))?))
}

/// The definitions in an author's model, as data.
pub fn define(source: &Path, log: &mut Log, limit: Limit) -> Result<Vec<u8>> {
    let mut shop = Workshop::new(Encoding::V0.lean(), log, limit)?;
    let (name, file) = model(&shop, source)?;
    shop.compile(source, &[file])?;
    let listed = shop.produce(&["definitions".into(), name.into()])?;
    let listed = String::from_utf8(listed).map_err(|_| invalid!("Invalid names in {name}.lean"))?;
    let mut command = shop.lean.command("leanexport")?;
    super::imports(&mut command, shop.work.path())?;
    command.current_dir(shop.work.path());
    command.args([name, "Bytecode", "--"]).args(listed.split_whitespace());
    let (status, output) = shop.log.run(&mut command, limit, Limits::default(), true)?;
    if status.success() { Ok(output) } else { Err(printed()) }
}

/// The definitions in an author's model as data for a model in several parts: everything that they need,
/// apart from what Init and Std of the Lean for such models declare. `models::cut` makes the parts.
pub fn define_large(source: &Path, log: &mut Log, limit: Limit) -> Result<Vec<u8>> {
    let mut shop = Workshop::new(Encoding::V1.lean(), log, limit)?;
    let (name, file) = model(&shop, source)?;
    shop.compile(source, &[file])?;
    let program = shop.write("PccExport.lean", lean_source!("PccExport.lean"))?;
    let result = shop.path("definitions.ndjson");
    shop.run(&program, &[name.into(), result.clone().into()])?;
    sys::read_limited(&result, models::MAX_LARGE)?.ok_or_else(|| invalid!("The definitions in {name} exceed 96 MiB"))
}

/// The text of a library: what these declarations of an author's file need, with the proofs of theorems. It leaves
/// out what Init and Std, the model and the libraries below declare. `models::cut` makes the parts.
///
/// `rules` are the tables of rules that the library is for. The types that such a rule brings are written as the
/// rule has them, under the names of their shapes, wherever the author's file uses types of its own with these shapes.
pub fn define_library(
    own: Own,
    source: &Path,
    roots: &[&str],
    rules: &[Rule],
    log: &mut Log,
    limit: Limit,
) -> Result<Vec<u8>> {
    let mut shop = Workshop::new(lean(Some(own)), log, limit)?;
    let (mut sources, mut args) = shop.own(own)?;
    let (name, file) = model(&shop, source)?;
    sources.push(file);
    shop.compile(source, &sources)?;
    let program = shop.write("PccExport.lean", lean_source!("PccExport.lean"))?;
    let result = shop.path("library.ndjson");
    for (at, rule) in rules.iter().enumerate() {
        args.extend(["--for".into(), shop.write(&format!("rule-{at}.expr"), rule)?.into()]);
    }
    args.extend(["library".into(), name.into(), result.clone().into()]);
    args.extend(roots.iter().map(OsString::from));
    shop.run(&program, &args)?;
    sys::read_limited(&result, models::MAX_LARGE)?.ok_or_else(|| invalid!("The library from {name} exceeds 96 MiB"))
}

/// A rule as its author wrote it.
#[derive(Debug)]
pub struct Authored {
    pub table: Vec<u8>,
    /// Whether the rule uses the author's model.
    pub own: bool,
    /// The rule as Lean prints it.
    pub text: String,
    /// For a rule that brings types: the names of their shapes with what the author called them. No part of the rule.
    pub names: Option<Vec<u8>>,
}

/// Compile Name.lean, which defines Name. inputs are the sources of its arguments.
pub fn author(source: &Path, inputs: &[String], own: Option<Own>, log: &mut Log, limit: Limit) -> Result<Authored> {
    let mut shop = Workshop::new(lean(own), log, limit)?;
    let mut args = vec![];
    let mut sources = vec![];
    if let Some(own) = own {
        sources.push(model(&shop, own.source)?.1);
        args.extend(own.definitions.args());
    }
    let name = module(source).ok_or_else(|| invalid!("Expected Name.lean defining Name"))?;
    let header = String::from_utf8_lossy(&inputs::header(inputs)?).into_owned();
    sources.push(shop.copy(source, "Question.lean")?);
    shop.compile(source, &sources)?;
    let result = shop.path("result.pcc");
    args.extend(["author".into(), name.into(), header.into(), result.clone().into()]);
    let used = shop.produce(&args)? == b"MODEL\n";
    let definitions = own.map(|own| own.definitions).filter(|_| used);
    let table = read(&result, models::MAX_EXPR)?;
    let rule = Rule::plain(table.clone());
    let text = shop.check(check::Question::Inspect { rule: &rule, name: None }, definitions)?;
    let names = shop.path("result.pcc.names");
    let names = if inputs::typed(&table) && names.is_file() { Some(read(&names, models::MAX_EXPR)?) } else { None };
    Ok(Authored { table, own: definitions.is_some(), text, names })
}

fn read(path: &Path, limit: usize) -> Result<Vec<u8>> {
    sys::read_limited(path, limit)?.ok_or_else(|| invalid!("{REJECTED}. It exceeds {limit} bytes"))
}

/// Write the premises for Target.lean. Returns their references and declarations.
fn premises(shop: &Workshop, rule: &Rule, components: &[(usize, Rule)]) -> Result<(Vec<String>, String)> {
    need!(
        (1..=composition::MAX_PREMISES).contains(&components.len()) && models::select(rule)? == models::bytecode(),
        "Expected 1–8 premises in the Bytecode model"
    );
    let (paths, _) = inputs::split(&inputs::names(rule)?);
    let (mut refs, mut declarations) = (vec![], String::new());
    for (i, (index, term)) in components.iter().enumerate() {
        let binding = composition::bind(&paths, *index, term)?;
        refs.push(composition::reference(&binding, &identity::property_id(term)?));
        shop.write(&format!("p{i}.expr"), term)?;
        let args = "Nat → ".repeat(2 * (binding.len() - 1));
        let _ = writeln!(declarations, "def p{i} : Demo.Code → {args}Prop := premise% {i}");
    }
    Ok((refs, declarations))
}

/// The module that a proof imports. It holds the rule and the exact runtime. The author's model takes the place of
/// ExitModel, like in the verifier.
///
/// `more` are further modules to import: the files of the author's libraries, for a rule that brings types. The
/// rule is then stated with the author's types that have the shapes of those types, and such a file declares them.
fn target(model: &str, more: &[&str], declarations: &str, arguments: usize, bytes: bool) -> String {
    let mut import = String::from(if model.is_empty() { "ExitModel" } else { model });
    for module in more {
        let _ = write!(import, "\nimport {module}");
    }
    // Plain bytes are one list with a term for each byte. Lean reads it to the depth that the verifier allows, and
    // does not compile it into a program, which no proof needs.
    let runtime = if bytes {
        "set_option maxRecDepth 8192 in\nnoncomputable def runtime : ByteArray := runtimeBytes%"
    } else {
        "def runtime : Demo.Code := runtimeCode%"
    };
    format!(
        "import Predicate\nimport Bytecode\nimport {import}\nnamespace Target\n\
         {runtime}\n{declarations}def property : {} → {}Prop := predicate% {model}\nend Target\n",
        if bytes { "ByteArray" } else { "Demo.Code" },
        "Nat → ".repeat(arguments)
    )
}

/// Compile a proof for exactly this runtime. Returns the table and the answer of the verifier.
/// components are premises, each with the index of the code that it is about.
pub fn proof(
    rule: &Rule,
    code: &[u8],
    source: &Path,
    components: &[(usize, Rule)],
    own: Option<Own>,
    log: &mut Log,
    limit: Limit,
) -> Result<(Vec<u8>, String)> {
    let mut shop = Workshop::new(lean(own), log, limit)?;
    let (mut args, mut sources): (Vec<OsString>, _) = (vec![], vec![]);
    let mut name = "";
    // With libraries, the proof can name what they declare, and it is a proof-v3.
    let layers = own.map(|own| own.layers()).unwrap_or_default();
    if let Some(own) = own {
        name = module(own.source).unwrap_or_default();
        (sources, args) = shop.own(own)?;
    }
    let digest = hex(&sha256(code));
    shop.write("predicate.expr", rule)?;
    shop.write("runtime.hex", hex(code).as_bytes())?;
    let (paths, scalars) = inputs::split(&inputs::names(rule)?);
    need!(paths.is_empty() || !components.is_empty(), "code:SLOT rules require --using INDEX:PROPERTY ...");
    let linked = !components.is_empty();
    let bytes = inputs::plain_bytes(rule);
    need!(!(bytes && linked), "A rule about plain bytes cannot use premises yet");
    need!(layers.is_empty() || !linked, "A proof that names a library cannot use premises yet");
    let (refs, declarations) = if linked { premises(&shop, rule, components)? } else { Default::default() };
    let arguments = 2 * paths.len() + scalars.len();
    let libraries = own.filter(|_| inputs::typed(rule)).map(|own| own.libraries).unwrap_or_default();
    let more: Vec<&str> = libraries.iter().filter_map(|(source, _)| module(source)).collect();
    sources.push(shop.write("Target.lean", target(name, &more, &declarations, arguments, bytes).as_bytes())?);
    let proof = shop.copy(source, "Proof.lean")?;
    shop.compile(source, &sources)?;
    shop.compile_proof(&proof)?;
    let result = shop.path("evidence.pcc");
    let kind = if linked { "link" } else { "certificate" };
    args.extend([kind.into(), "runtime.hex".into(), digest.clone().into()]);
    args.extend(refs.into_iter().map(OsString::from));
    args.push(result.clone().into());
    shop.produce(&args)?;
    // The verifier checks the same bytes that are returned.
    let table = read(&result, composition::MAX_PROOF)?;
    let answer = if linked {
        shop.write("digest", digest.as_bytes())?;
        let folder = shop.work.path().to_path_buf();
        shop.check(check::Question::Link { action: "link-validate", folder: &folder }, None)?
    } else {
        let (action, libraries) = ("validate", &layers[..]);
        let question = check::Question::Proof { action, rule, code, proof: &table, values: &[], libraries };
        shop.check(question, own.map(|own| own.definitions))?
    };
    need!((answer == "CHECKED") == (arguments > 0 || linked), "Unexpected verifier response");
    Ok((table, answer))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn module_names() {
        assert_eq!(module(Path::new("/a b/Size_1.lean")), Some("Size_1"));
        for bad in ["Size.txt", "1Size.lean", "A-b.lean", "A.b.lean", "A b.lean", ".lean", "Size", "A\nB.lean"] {
            assert_eq!(module(Path::new(bad)), None, "{bad}");
        }
    }

    #[test]
    fn generated_module() {
        assert_eq!(
            target("", &[], "", 0, false),
            "import Predicate\nimport Bytecode\nimport ExitModel\nnamespace Target\n\
             def runtime : Demo.Code := runtimeCode%\ndef property : Demo.Code → Prop := predicate% \nend Target\n"
        );
        assert_eq!(
            target("Own", &[], "def p0 : Demo.Code → Prop := premise% 0\n", 2, false),
            "import Predicate\nimport Bytecode\nimport Own\nnamespace Target\n\
             def runtime : Demo.Code := runtimeCode%\ndef p0 : Demo.Code → Prop := premise% 0\n\
             def property : Demo.Code → Nat → Nat → Prop := predicate% Own\nend Target\n"
        );
        assert_eq!(
            target("Own", &[], "", 1, true),
            "import Predicate\nimport Bytecode\nimport Own\nnamespace Target\n\
             set_option maxRecDepth 8192 in\nnoncomputable def runtime : ByteArray := runtimeBytes%\n\
             def property : ByteArray → Nat → Prop := predicate% Own\nend Target\n"
        );
        // For a rule that brings types, the files of the libraries declare the author's types.
        assert_eq!(
            target("Own", &["Low", "Top"], "", 0, true),
            "import Predicate\nimport Bytecode\nimport Own\nimport Low\nimport Top\nnamespace Target\n\
             set_option maxRecDepth 8192 in\nnoncomputable def runtime : ByteArray := runtimeBytes%\n\
             def property : ByteArray → Prop := predicate% Own\nend Target\n"
        );
    }

    #[test]
    fn premises_are_checked_before_anything_runs() {
        let mut log = Log::quiet();
        let shop = Workshop::new(&toolchain::FIRST, &mut log, Limit::none()).unwrap();
        let rule = Rule::plain("predicate-v1 code:1 storage:0\n");
        let (leaf, own) = (Rule::plain("predicate-v1\n"), Rule::plain("predicate-v1 code:0\n"));
        let (refs, text) = premises(&shop, &rule, &[(1, leaf.clone()), (0, leaf.clone())]).unwrap();
        let key = identity::property_id(&leaf).unwrap();
        assert_eq!(refs, [format!("1:{key}"), format!("0:{key}")]);
        assert_eq!(text, "def p0 : Demo.Code → Prop := premise% 0\ndef p1 : Demo.Code → Prop := premise% 1\n");
        let many = vec![(0, leaf.clone()); 9];
        for bad in [&[][..], &many, &[(2, leaf)], &[(0, own)]] {
            let mut log = Log::quiet();
            let shop = Workshop::new(&toolchain::FIRST, &mut log, Limit::none()).unwrap();
            assert!(premises(&shop, &rule, bad).is_err());
        }
        let exit = Rule::plain("predicate-v1 code:1\nc Exit.State\n");
        assert!(premises(&shop, &exit, &[(1, Rule::plain("predicate-v1\n"))]).is_err());
        // A premise is about a Demo.Code, so a rule about plain bytes is none.
        let refused = premises(&shop, &rule, &[(1, Rule::plain("predicate-v2\n"))]).unwrap_err();
        assert_eq!(refused.text, "A rule about plain bytes cannot be a premise yet");
    }
}
