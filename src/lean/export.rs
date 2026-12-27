//! Compile a trusted local rule or proof and return only checked data.
//!
//! Lean files can run code while they are compiled. The unmodified checker reads the result again in a new
//! process, which never sees the author's modules.
use super::{
    Limit, Log, author,
    check::{self, Folder},
    compiler, modules,
};
use crate::{
    composition,
    content::{hex, sha256},
    error::{Error, Kind, Result},
    identity, inputs, invalid, lean_source, limits,
    models::{Library, Rule, Text},
    need,
    sys::{self, Limits, TempDir},
};
use std::{
    ffi::{OsStr, OsString},
    fmt::Write,
    path::{Path, PathBuf},
    sync::Arc,
    time::{Duration, Instant},
};

/// The author's model and the libraries on it, from the lowest one upwards: each a trusted source file and the text
/// that a rule or a proof names.
#[derive(Debug, Clone, Default)]
pub struct Own<'a> {
    /// None if the model has no parts.
    pub source: Option<&'a Path>,
    pub model: Arc<Text>,
    pub libraries: &'a [(PathBuf, Arc<Library>)],
}

/// How Lean 4.37 begins the message that a term does not have the expected type, without the first letter, which
/// earlier versions wrote small.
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
    work: TempDir,
    log: &'a mut Log,
    limit: Limit,
}

impl<'a> Workshop<'a> {
    fn new(log: &'a mut Log, limit: Limit) -> Result<Self> {
        Ok(Self { work: TempDir::new()?, log, limit })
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
        modules::stage(self.work.path(), self.log, self.limit)?;
        modules::stage_tools(self.work.path(), self.log, self.limit)?;
        self.log.say(&format!("Compiling {}…", title.file_name().unwrap_or_default().to_string_lossy()));
        for source in sources {
            if !modules::compile(source, self.work.path(), self.log, self.limit)? {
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
        let passed = modules::compile(proof, self.work.path(), &mut first, self.limit)?;
        if !passed && first.text().contains(MISMATCH) {
            let limit = self.limit.within(MORE.max(4 * started.elapsed()));
            let mut second = Log::quiet();
            let again = modules::compile_with(proof, self.work.path(), &[], &[UNFOLDED], &mut second, limit);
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

    /// The output of one of our Lean programs with these arguments.
    fn run(&mut self, name: &str, program: &[u8], args: &[OsString]) -> Result<Vec<u8>> {
        let program = self.write(name, program)?;
        let mut command = compiler(&[self.work.path()])?;
        command.current_dir(self.work.path()).arg("--run").arg(program).args(args);
        let (status, output) = self.log.run(&mut command, self.limit, Limits::default(), true)?;
        if status.success() { Ok(output) } else { Err(printed()) }
    }

    /// The sources of the author's model and libraries as modules, and what tells the Lean programs to load the
    /// texts that the checker has in their place.
    fn own(&self, own: &Own) -> Result<(Vec<PathBuf>, Vec<OsString>)> {
        let (mut sources, mut args) = (vec![], vec![]);
        if let Some(source) = own.source {
            sources.push(self.module(source)?.1);
            args.extend(["--model".into(), self.write("model.ndjson", &own.model.unpack()?)?.into()]);
        }
        let layers: Vec<_> = own.libraries.iter().map(|(_, library)| library.clone()).collect();
        for (at, layer) in identity::stack(&own.model, &layers)?.iter().enumerate() {
            sources.push(self.module(&own.libraries[at].0)?.1);
            let path = self.write(&format!("library-{at}.ndjson"), &layer.library.text.unpack()?)?;
            args.extend(["--library".into(), (&layer.cid).into(), path.into()]);
        }
        Ok((sources, args))
    }

    /// A source file as a module of its own name.
    fn module<'s>(&self, source: &'s Path) -> Result<(&'s str, PathBuf)> {
        let name = module(source).ok_or_else(|| invalid!("Expected Name.lean with Lean definitions"))?;
        Ok((name, self.copy(source, &format!("{name}.lean"))?))
    }

    /// What PccExport.lean writes with these arguments, kind first and what follows the output last.
    fn text(&mut self, mut args: Vec<OsString>, kind: &str, name: &str, roots: &[&str]) -> Result<Vec<u8>> {
        let result = self.path("definitions.ndjson");
        args.extend([kind.into(), result.clone().into(), name.into()]);
        args.extend(roots.first().map(|_| "/".into()));
        args.extend(roots.iter().map(OsString::from));
        self.run("Author.lean", author::PROGRAM, &args)?;
        sys::read_limited(&result, limits::TEXT)?.ok_or_else(|| invalid!("The definitions in {name} exceed 96 MiB"))
    }
}

/// Whether the checker accepts what one of our Lean programs wrote.
fn accepted(answer: Result<String>) -> Result<String> {
    answer.map_err(|err| if err.kind == Kind::Invalid { invalid!("{REJECTED}") } else { err })
}

const REJECTED: &str = "The checker refuses the exported table";

/// The module name of a source file. It becomes part of generated Lean code.
fn module(source: &Path) -> Option<&str> {
    let name = source.file_stem()?.to_str()?;
    let start = |c: char| c.is_alphabetic() || c == '_';
    let valid = source.extension()? == OsStr::new("lean")
        && name.starts_with(start)
        && name.chars().all(|c| start(c) || c.is_numeric());
    valid.then_some(name)
}

/// The text of a model: everything that the definitions in an author's file need, apart from what Init and Std of the
/// pinned Lean declare. `Text::cut` makes the parts.
pub fn define(source: &Path, log: &mut Log, limit: Limit) -> Result<Vec<u8>> {
    let mut shop = Workshop::new(log, limit)?;
    let (name, file) = shop.module(source)?;
    shop.compile(source, &[file])?;
    shop.text(vec![], "model", name, &[])
}

/// The text of a library: what these declarations of an author's file need, with the proofs of theorems. It leaves
/// out what Init and Std, the model and the libraries below declare. `Text::cut` makes the parts.
///
/// `rules` are the rules that the library is for. The types that such a rule brings are written as the rule has
/// them, under the names of their shapes, wherever the author's file uses types of its own with these shapes.
pub fn define_library(
    own: &Own,
    source: &Path,
    roots: &[&str],
    rules: &[Rule],
    log: &mut Log,
    limit: Limit,
) -> Result<Vec<u8>> {
    let mut shop = Workshop::new(log, limit)?;
    let (mut sources, mut args) = shop.own(own)?;
    let (name, file) = shop.module(source)?;
    sources.push(file);
    shop.compile(source, &sources)?;
    for (at, rule) in rules.iter().enumerate() {
        args.extend(["--for".into(), shop.write(&format!("rule-{at}.expr"), rule)?.into()]);
    }
    shop.text(args, "library", name, roots)
}

/// A rule as its author wrote it.
#[derive(Debug)]
pub struct Authored {
    /// On the author's model if it needs that one, and otherwise on the model without parts.
    pub rule: Rule,
    /// The rule as Lean prints it.
    pub text: String,
    /// For a rule that brings types: the names of their shapes with what the author called them. No part of the rule.
    pub names: Option<Vec<u8>>,
}

/// Compile Name.lean, which defines Name. inputs are the sources of its arguments.
pub fn author(source: &Path, inputs: &[String], own: &Own, log: &mut Log, limit: Limit) -> Result<Authored> {
    let mut shop = Workshop::new(log, limit)?;
    let (mut sources, mut args) = shop.own(own)?;
    let name = module(source).ok_or_else(|| invalid!("Expected Name.lean defining Name"))?;
    let header = String::from_utf8_lossy(&inputs::header(inputs)?).into_owned();
    sources.push(shop.copy(source, "Question.lean")?);
    shop.compile(source, &sources)?;
    let result = shop.path("result.pcc");
    args.extend(["author".into(), name.into(), header.into(), result.clone().into()]);
    let used = shop.run("Prove.lean", lean_source!("Prove.lean"), &args)? == b"MODEL\n";
    let table = read(&result, limits::RULE)?;
    let rule = if used { Rule::new(table, own.model.clone()) } else { Rule::plain(table) };
    let question = check::Question::Inspect { rule: &rule, name: None };
    let text = accepted(check::ask(question, shop.log, shop.limit))?;
    let names = if rule.brings_types() { Some(read(&shop.path("result.pcc.names"), limits::RULE)?) } else { None };
    Ok(Authored { rule, text, names })
}

fn read(path: &Path, limit: usize) -> Result<Vec<u8>> {
    sys::read_limited(path, limit)?.ok_or_else(|| invalid!("{REJECTED}. It exceeds {limit} bytes"))
}

/// Write the premises for Target.lean. Returns their references and declarations.
fn premises(shop: &Workshop, rule: &Rule, components: &[(usize, Rule)], model: &str) -> Result<(Vec<String>, String)> {
    need!(components.len() <= limits::PREMISES, "Expected at most {} premises", limits::PREMISES);
    let (paths, _) = inputs::split(&inputs::names(rule)?);
    let (mut refs, mut declarations) = (vec![], String::new());
    for (i, (index, term)) in components.iter().enumerate() {
        need!(term.model() == rule.model(), "A premise is a rule on the same model as the rule that is proved with it");
        let binding = composition::bind(&paths, *index, term)?;
        refs.push(composition::reference(&binding, &identity::property_id(term)?));
        shop.write(&format!("p{i}.expr"), term)?;
        let _ = writeln!(declarations, "def p{i} : {}", declared(binding.len(), 0, &format!("p{i}"), model));
    }
    Ok((refs, declarations))
}

/// The type of a rule about so many contracts and values, and its table as a term.
fn declared(codes: usize, scalars: usize, file: &str, model: &str) -> String {
    let (codes, scalars) = ("ByteArray → ".repeat(codes), "Nat → ".repeat(scalars));
    format!("{codes}{scalars}Prop := rule% \"{file}.expr\" {model}").trim_end().into()
}

/// The module that a proof imports. It holds the rule, the exact contract and the premises. `more` are the files of
/// the author's libraries. A rule that brings types is stated with the author's types that have the shapes of
/// those types, and such a file declares them.
///
/// The contract is one list with a term for each byte. Lean reads it to the depth that the checker allows, and does not
/// compile it into a program, which no proof needs.
fn target(model: &str, more: &[&str], declarations: &str, rule: &str) -> String {
    let imports = std::iter::once(&"Predicate").chain([&model].into_iter().filter(|name| !name.is_empty()));
    let imports: String = imports.chain(more).map(|name| format!("import {name}\n")).collect();
    format!(
        "{imports}namespace Target\nset_option maxRecDepth {} in\nnoncomputable def runtime : ByteArray := contract%\n\
         {declarations}def property : {rule}\nend Target\n",
        limits::DEPTH
    )
}

/// Compile a proof for exactly this contract. Returns the table and its claim, which the checker has confirmed.
/// components are premises, each with the number of the contract that it is about.
pub fn proof(
    rule: &Rule,
    code: &[u8],
    source: &Path,
    components: &[(usize, Rule)],
    own: &Own,
    log: &mut Log,
    limit: Limit,
) -> Result<(Vec<u8>, String)> {
    need!(*rule.model() == own.model, "The definitions of the author are not the model of this rule");
    let mut shop = Workshop::new(log, limit)?;
    let name = own.source.and_then(module).unwrap_or_default();
    let (mut sources, mut args) = shop.own(own)?;
    shop.write("predicate.expr", rule)?;
    shop.write("runtime.hex", hex(code).as_bytes())?;
    let (paths, scalars) = inputs::split(&inputs::names(rule)?);
    let (refs, declarations) = premises(&shop, rule, components, name)?;
    let more: Vec<&str> = own.libraries.iter().filter_map(|(source, _)| module(source)).collect();
    let stated = declared(1 + paths.len(), scalars.len(), "predicate", name);
    sources.push(shop.write("Target.lean", target(name, &more, &declarations, &stated).as_bytes())?);
    let proof = shop.copy(source, "Proof.lean")?;
    shop.compile(source, &sources)?;
    shop.compile_proof(&proof)?;
    let result = shop.path("evidence.pcc");
    args.extend(["proof".into(), hex(&sha256(code)).into(), result.clone().into()]);
    args.extend(refs.into_iter().map(OsString::from));
    shop.run("Prove.lean", lean_source!("Prove.lean"), &args)?;
    // The checker reads the same bytes that are returned.
    let table = read(&result, limits::PROOF)?;
    let libraries: Vec<_> = own.libraries.iter().map(|(_, library)| library.clone()).collect();
    let mut folder = Folder::new(&[code.to_vec()], &[])?;
    folder.add(rule, &table, &[0], &[])?;
    for (at, (_, term)) in components.iter().enumerate() {
        folder.premise(at, term)?;
    }
    let claim = folder.question("validate", &own.model, &libraries)?;
    let claim = accepted(check::ask(claim, shop.log, shop.limit))?;
    Ok((table, claim))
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
        let runtime = "set_option maxRecDepth 8192 in\nnoncomputable def runtime : ByteArray := contract%\n";
        assert_eq!(declared(1, 0, "predicate", ""), "ByteArray → Prop := rule% \"predicate.expr\"");
        assert_eq!(
            target("", &[], "", &declared(1, 0, "predicate", "")),
            format!(
                "import Predicate\nnamespace Target\n{runtime}\
                 def property : ByteArray → Prop := rule% \"predicate.expr\"\nend Target\n"
            )
        );
        let premise = "def p0 : ByteArray → Prop := rule% \"p0.expr\" Own\n";
        assert_eq!(
            target("Own", &["Low", "Top"], premise, &declared(2, 1, "predicate", "Own")),
            format!(
                "import Predicate\nimport Own\nimport Low\nimport Top\nnamespace Target\n{runtime}{premise}\
                 def property : ByteArray → ByteArray → Nat → Prop := rule% \"predicate.expr\" Own\nend Target\n"
            )
        );
    }

    #[test]
    fn premises_are_checked_before_anything_runs() {
        let mut log = Log::quiet();
        let shop = Workshop::new(&mut log, Limit::none()).unwrap();
        let rule = Rule::plain("pcc-rule-v1 code:1 storage:0\n");
        let (leaf, own) = (Rule::plain("pcc-rule-v1\n"), Rule::plain("pcc-rule-v1 code:0\n"));
        let (refs, text) = premises(&shop, &rule, &[(1, leaf.clone()), (0, leaf.clone())], "").unwrap();
        let key = identity::property_id(&leaf).unwrap();
        assert_eq!(refs, [format!("1:{key}"), format!("0:{key}")]);
        assert_eq!(
            text,
            "def p0 : ByteArray → Prop := rule% \"p0.expr\"\ndef p1 : ByteArray → Prop := rule% \"p1.expr\"\n"
        );
        // Too many, about a contract that the rule does not name, with a value, and on another model.
        let many = vec![(0, leaf.clone()); 9];
        let model = Arc::new(Text::cut(b"other\n").unwrap());
        let other = Rule::new("pcc-rule-v1\n", model);
        for bad in [&many, &[(2, leaf)][..], &[(0, own)], &[(0, rule.clone())], &[(0, other)]] {
            let mut log = Log::quiet();
            let shop = Workshop::new(&mut log, Limit::none()).unwrap();
            assert!(premises(&shop, &rule, bad, "").is_err());
        }
    }
}
