//! The project of an author: rules, a model and libraries of its own, and proofs about contracts.
//!
//! `ethotype build` compiles trusted sources and writes blocks, exactly as they are published. What it says about a
//! proof comes from the check of a wallet, which reads the blocks and nothing else. Publishing never compiles a project.
use crate::{
    cache,
    catalog::{self, Catalog, Said},
    composition::{self, Claim, Header},
    content::{Codec, cid, cid_of, hex, sha256},
    display::{self, figure},
    document::{Document, Proof},
    error::{Error, Kind, Result},
    identity, inputs, invalid, ipfs, json,
    lean::{
        self, Limit, Log,
        author::{Below, Bench, Named, Stated, Steps, Wanted},
        check::{self, Folder, Question},
        modules::{checker_key, tools_key},
        runtime::read_runtime,
    },
    library, limits,
    models::{self, Library, Rule, Text},
    need, property_dag,
    publication::{self, Part, Whole},
    say,
    sys::{self, TempDir, progress},
    toolchain,
    verifier::{self, Evidence, Verdict},
};
use form::{Contract, Entry, Form, Source, camel};
use modules::{LIBRARY, Lean, MODEL};
use note::{Note, Proved, listed};
use serde_json::{Value, json};
use start::{Sheet, Starter};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    os::unix::fs::MetadataExt,
    path::{Path, PathBuf},
    sync::{Arc, Mutex, PoisonError},
    time::UNIX_EPOCH,
};
use store::{Memory, Store};

pub mod form;
mod generated;
mod modules;
mod note;
mod parcel;
pub mod start;
mod store;

pub use parcel::{Code, Parcel};

const STARTER: &str = "-- Example only. Replace this with the condition your application needs.
-- The definition must match the filename. If you rename SizeLimit,
-- rename SizeLimit.lean as well and update the path in ethotype.toml.
def SizeLimit (code : ByteArray) : Prop := code.size < 512
";
/// So many lines of a rule are printed by a build.
const SHOWN: usize = 40;
/// Seconds for one step of a build that Lean does alone. The author watches it and can end it.
const WAIT: u64 = 900;
/// The modules with the texts of a model and of a library. The names are ours, so that no file has them.
const MODEL_TEXT: &str = "EthotypeModelText";
const LIBRARY_TEXT: &str = "EthotypeLibraryText";
/// The module with a rule of the project on the text of its model.
const QUESTION: &str = "Question";

/// The private notes about the projects of this user.
const PROJECTS: &str = "projects";
const BUILDS: &str = "builds";
/// What the checker says of a text that takes more steps than its limit, see lean/EthotypeCodec.lean.
const OUT_OF_STEPS: &str = "it takes more steps than a check has";
const CHANGED: &str = "Project changed. Run ethotype build again";
const UNBUILT: &str = "The rules in this directory are not compiled yet. Run ethotype build if you trust them";

pub type Terms = BTreeMap<String, Rule>;

/// Digests of the notes about the builds of this process.
static BUILT: Mutex<BTreeSet<String>> = Mutex::new(BTreeSet::new());

/// Every path below is relative to the current directory. Tests use another one.
const HERE: &str = "";

/// ethotype init
pub fn init() -> Result {
    create(Path::new(HERE))?;
    mark(Path::new(HERE), cache::notes(PROJECTS).as_deref());
    say!(
        "Created ethotype.toml and SizeLimit.lean, a first rule called size-limit. Edit it as you like.\n\
         Then prove it for a contract with ethotype prove size-limit RUNTIME.hex"
    );
    Ok(())
}

fn create(here: &Path) -> Result {
    let files = [(catalog::FILE, "[properties]\nsize-limit = \"SizeLimit.lean\"\n"), ("SizeLimit.lean", STARTER)];
    for (name, _) in files {
        need!(!sys::present(&here.join(name)), "Refusing to overwrite {name}");
    }
    files.iter().try_for_each(|(name, text)| sys::create_new(&here.join(name), text.as_bytes()))
}

/// ethotype init RULE. A project for proofs about a published rule, with everything that a proof can rest on. Returns the
/// text for the user.
pub fn adopt(choice: &Choice, library: Option<&(String, Vec<Arc<Library>>)>) -> Result<String> {
    let here = Path::new(HERE);
    let text = adopt_in(here, choice, library)?;
    mark(here, cache::notes(PROJECTS).as_deref());
    Ok(text)
}

fn adopt_in(here: &Path, choice: &Choice, library: Option<&(String, Vec<Arc<Library>>)>) -> Result<String> {
    let path = here.join(catalog::FILE);
    need!(!sys::present(&path), "Refusing to overwrite {}", catalog::FILE);
    let mut sheet = Sheet { text: "[properties]\n".into() };
    let label = choose(here, &mut sheet, choice, &|_| {})?;
    if let Some((key, libraries)) = library {
        let store = Store::new(here);
        for library in libraries {
            store.library(library)?;
        }
        sheet.library(key)?;
    }
    sheet.save(&path, None, sys::USUAL)?;
    let more = if library.is_some() { " and the library that other proofs use" } else { "" };
    Ok(format!(
        "Created {} with the rule {label}{more}. All of their blocks are here now.\n\
         Prove the rule for a contract with ethotype prove {label} RUNTIME.hex",
        catalog::FILE
    ))
}

/// A block that a build of the project in this directory has written.
pub fn block(key: &str, limit: usize) -> Option<Vec<u8>> {
    Store::new(Path::new(HERE)).block(key, limit)
}

/// Such a block, or a published one.
pub fn get(key: &str, limit: usize) -> Result<Vec<u8>> {
    block(key, limit).map_or_else(|| ipfs::get(key, limit), Ok)
}

/// The CID of the names for a rule of the last build. Whoever wrote the note, ethotype show finds out whether they fit.
pub fn names(key: &str) -> Option<String> {
    let note = Note::parse(&Store::new(Path::new(HERE)).note()?)?;
    let label = note.rules.iter().find(|(label, rule)| *rule == key && note.names.contains_key(*label))?.0;
    note.names.get(label).cloned()
}

/// Name to property CID.
pub fn entries(terms: &Terms) -> Result<BTreeMap<String, String>> {
    terms.iter().map(|(name, rule)| Ok((name.clone(), identity::property_id(rule)?))).collect()
}

/// The rules with their descriptions from ethotype.toml. The names are only in the note.
pub fn described(terms: &Terms) -> Result<Catalog> {
    let here = Path::new(HERE);
    let own = Store::new(here).note().and_then(|raw| Note::parse(&raw)).and_then(|note| note.model);
    let (result, said) = catalog_in(here, terms, &BTreeMap::new(), own.as_deref())?;
    library::saw(catalog::FILE, Some(&result), &said.proofs);
    Ok(result)
}

/// The catalog of a project, and what ethotype.toml says beside the rules. `own` is the model that the file names.
fn catalog_in(
    here: &Path,
    terms: &Terms,
    names: &BTreeMap<String, String>,
    own: Option<&str>,
) -> Result<(Catalog, Said)> {
    let (notes, mut said) = catalog::extras(&here.join(catalog::FILE))?;
    let mut catalog = Catalog::new(entries(terms)?, notes, names.clone())?;
    // A table [[models]] that names no model is about the model of this project, if a rule here is on it. A rule that
    // uses none of its definitions is on the model without parts, and a published rule can be on any model.
    let own = own.filter(|own| terms.values().any(|rule| identity::model_cid(rule.model()) == *own));
    said.models = catalog::models(said.models.take(), own)?;
    catalog.models = catalog::noted(said.models.as_deref().unwrap_or_default());
    Ok((catalog, said))
}

/// What a project says in a document: its rules, its proofs with the code that they are about, and what ethotype.toml has
/// beside them. The proofs of others that the file names are not here, because a build reads nothing from outside.
fn part_in(
    here: &Path,
    terms: &Terms,
    names: &BTreeMap<String, String>,
    proofs: &[Proved],
    store: &Store,
    own: Option<&str>,
) -> Result<(Part, Vec<String>)> {
    let (catalog, said) = catalog_in(here, terms, names, own)?;
    let model = |label: &str| Ok(identity::model_cid(terms[label].model()));
    let row = |proof: &&Proved| {
        let row = Proof::of(&store.get(&proof.proof, limits::BLOCK)?)?;
        Ok(Proof { code: cid_of(&row.contract), ..row })
    };
    let part = Part {
        whole: false,
        rules: Some(publication::rules(&catalog, &model)?),
        replaced: said.replaced,
        withdrawn: said.withdrawn,
        places: said.places,
        models: said.models,
        proofs: listed(proofs).iter().map(row).collect::<Result<_>>()?,
        indexers: said.indexers,
    };
    Ok((part, said.proofs))
}

/// The document of a project alone.
fn whole_in(part: &Part, store: &Store) -> Result<Whole> {
    publication::make(Document::default(), part, &|key, limit| store.get(key, limit))
}

fn key(parts: &[String]) -> String {
    Memory::key(&parts.iter().map(String::as_str).collect::<Vec<_>>())
}

/// What these modules come from: files of the project, and for each module that Ethotype writes what ethotype.toml has
/// for it. `roots` as in [`modules::closure`].
fn origins(here: &Path, roots: &[PathBuf], form: &Form, modules: &[String]) -> Result<Vec<String>> {
    let (files, others) = modules::closure(here, roots, modules)?;
    let mut parts: Vec<String> = files.into_iter().map(|(name, digest)| format!("{name} {digest}")).collect();
    for name in others {
        // A build says what is wrong with a name that ethotype.toml does not have.
        let from = match modules::generated(&name).then(|| generated::kind(form, &name)) {
            Some(Ok(generated::Kind::Contract(contract))) => digest(&here.join(&form.contracts[contract].code))?,
            Some(Ok(generated::Kind::Rule(label))) => format!("{:?}", form.rules[label]),
            _ => String::new(),
        };
        parts.push(format!("{name} {from}"));
    }
    Ok(parts)
}

/// Everything that the rules of a project come from, as one digest.
fn sources(here: &Path, roots: &[PathBuf], form: &Form) -> Result<String> {
    let mut modules = vec![];
    for entry in form.rules.values() {
        if let Entry::Lean { file, .. } = entry {
            modules.extend(form::module(file));
        }
    }
    if let Source::Lean(items) = &form.model {
        modules.extend(form::modules(here, items, "model")?);
    }
    let mut parts = vec![tools_key(), format!("{:?}", form.model), format!("{:?} {:?}", form.rules, form.names)];
    parts.extend(origins(here, roots, form, &modules)?);
    for name in modules::plan(here) {
        parts.push(format!("{} {}", name.display(), digest(&here.join(&name))?));
    }
    if !roots.is_empty() {
        // Lake has named them for this folder. A copy of the project has its own.
        parts.push(format!("{:?} {roots:?}", real(here)?));
    }
    Ok(key(&parts))
}

/// What ethotype.toml says about proofs, and the bytes of all contracts, as one digest.
fn contracts(here: &Path, form: &Form) -> Result<String> {
    let mut parts = vec![format!("{:?} {:?}", form.contracts, form.library)];
    for contract in form.contracts.values() {
        parts.push(digest(&here.join(&contract.code))?);
    }
    Ok(key(&parts))
}

/// This folder, whatever the current directory is.
fn real(here: &Path) -> std::io::Result<PathBuf> {
    if here == Path::new(HERE) { Path::new(".") } else { here }.canonicalize()
}

/// The SHA-256 of a file, or nothing if there is none.
fn digest(path: &Path) -> Result<String> {
    if !path.is_file() {
        return Ok(String::new());
    }
    Ok(hex(&sha256(&fs::read(path).map_err(|err| Error::file(path, err))?)))
}

/// A digest of this folder. Another project at the same path is another folder.
fn place(here: &Path) -> Option<String> {
    let folder = real(here).ok()?;
    let info = fs::metadata(&folder).ok()?;
    // Not every file system knows this time.
    let made = info.created().ok().and_then(|time| time.duration_since(UNIX_EPOCH).ok()).unwrap_or_default();
    let words = [info.dev(), info.ino()].map(|number| number.to_string());
    Some(hex(&sha256(&[folder.as_os_str().as_encoded_bytes(), format!("\0{words:?} {made:?}").as_bytes()].concat())))
}

/// Note privately that this user has created this project or asked for its code to be run.
fn mark(here: &Path, root: Option<&Path>) {
    if let (Some(root), Some(place)) = (root, place(here)) {
        // Without this note, the user has to ask again.
        let _ = cache::write(root, &place, b"");
    }
}

/// Compiling a project runs its code. So only what the user asked for does that in a project from somewhere else.
fn known(here: &Path, root: Option<&Path>) -> bool {
    root.zip(place(here)).is_some_and(|(root, place)| root.join(place).is_file())
}

/// Something that a build has to do besides the rules: the library, or the theorems of one file about a contract.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Step {
    /// The name of the contract, or None for the library.
    contract: Option<String>,
    file: String,
    /// A digest of everything that it comes from, apart from the rules and the model.
    digest: String,
}

fn steps(here: &Path, roots: &[PathBuf], form: &Form) -> Result<Vec<Step>> {
    let (mut library, mut found) = (vec![format!("{:?}", form.library)], vec![]);
    if let Source::Lean(items) = &form.library {
        library.extend(origins(here, roots, form, &form::modules(here, items, "library")?)?);
        found.push(Step { contract: None, file: String::new(), digest: key(&library) });
    }
    for (name, contract) in &form.contracts {
        let code = digest(&here.join(&contract.code))?;
        for (file, theorem) in &contract.proofs {
            let mut parts = vec![name.clone(), code.clone(), file.clone(), format!("{theorem:?}"), key(&library)];
            parts.extend(origins(here, roots, form, &Vec::from_iter(form::module(file)))?);
            found.push(Step { contract: Some(name.clone()), file: file.clone(), digest: key(&parts) });
        }
    }
    Ok(found)
}

/// Note privately that this user made this build here. A project from somewhere else could bring a note that does not
/// match its own sources.
fn remember(root: Option<&Path>, note: &str) {
    let digest = hex(&sha256(note.as_bytes()));
    if let Some(root) = root {
        // Without this note the next command compiles again.
        let _ = cache::write(root, &digest, b"");
    }
    BUILT.lock().unwrap_or_else(PoisonError::into_inner).insert(digest);
}

fn made_here(root: Option<&Path>, note: &str) -> bool {
    let digest = hex(&sha256(note.as_bytes()));
    root.is_some_and(|root| root.join(&digest).is_file())
        || BUILT.lock().unwrap_or_else(PoisonError::into_inner).contains(&digest)
}

/// The rules of the last build, if this user made it here and it matches the sources.
pub fn read() -> Result<Terms> {
    Ok(last(Path::new(HERE), cache::notes(BUILDS).as_deref())?.2)
}

/// The last build, if this user made it here and its rules match the sources.
fn last(here: &Path, root: Option<&Path>) -> Result<(Form, Note, Terms)> {
    let store = Store::new(here);
    let form = Form::read(here)?;
    let Some(raw) = store.note() else {
        return Err(outdated(UNBUILT));
    };
    if !made_here(root, &raw) {
        return Err(outdated(
            "The rules in this directory were compiled somewhere else. Run ethotype build if you trust them",
        ));
    }
    let note = Note::parse(&raw).ok_or_else(|| invalid!("Invalid project build. Run ethotype build again"))?;
    let changed = || outdated(CHANGED);
    if note.sources != sources(here, &note.roots, &form)? {
        return Err(changed());
    }
    let mut terms = Terms::new();
    for (label, key) in &note.rules {
        // A block that somebody removed or changed is written again.
        let rule = property_dag::read(&|key, limit| store.get(key, limit), key).map_err(|_| changed())?;
        terms.insert(label.clone(), rule);
    }
    // A proof that somebody removed is built again too. What is wrong in ethotype.toml is not a change of the project.
    let own = note.model.as_deref();
    catalog_in(here, &terms, &note.names, own)?;
    let whole =
        part_in(here, &terms, &note.names, &note.proofs, &store, own).and_then(|(part, _)| whole_in(&part, &store));
    if whole.and_then(|whole| whole.key()).ok().as_ref() != Some(&note.document) {
        return Err(changed());
    }
    Ok((form, note, terms))
}

/// Everything that `ethotype publish` sends, if the last build has checked all of the project as it is now.
pub fn parcel() -> Result<Parcel> {
    parcel_in(Path::new(HERE), cache::notes(BUILDS).as_deref())
}

fn parcel_in(here: &Path, root: Option<&Path>) -> Result<Parcel> {
    let (form, note, terms) = last(here, root)?;
    for Step { contract, file, digest } in steps(here, &note.roots, &form)? {
        let what =
            contract.map_or("The library has".into(), |contract| format!("The proofs in {file} about {contract} have"));
        need!(note.passed.contains(&digest), "{what} not passed since the last change. Run ethotype build again");
    }
    // What ethotype.toml lists no more has no step, and the note still has its proof.
    if note.contracts != contracts(here, &form)? {
        return Err(outdated(CHANGED));
    }
    let store = Store::new(here);
    let (part, others) = part_in(here, &terms, &note.names, &note.proofs, &store, note.model.as_deref())?;
    Parcel::new(here, &form, &note, part, others, &|key, limit| store.get(key, limit))
}

fn outdated(text: &str) -> Error {
    Error::new(Kind::Outdated, text)
}

/// The rules as they are now. In a project of this user, compiles them if they changed, like any build tool does.
pub fn current() -> Result<Terms> {
    match read() {
        Err(err) if err.kind == Kind::Outdated && known(Path::new(HERE), cache::notes(PROJECTS).as_deref()) => {
            toolchain::require()?;
            progress("Building the rules in ethotype.toml…");
            let mut work = Work::new(Path::new(HERE), true)?;
            work.rules()?;
            work.save(false)?;
            Ok(work.terms)
        }
        result => result,
    }
}

/// Whether ethotype.toml in this directory names Lean files or contracts.
pub fn authored() -> Result<bool> {
    let path = Path::new(catalog::FILE);
    if !path.is_file() {
        return Ok(false);
    }
    let whole = catalog::document(&catalog::read_text(path)?)?;
    let rules = whole["properties"].as_table();
    Ok(whole.contains_key("contracts") || rules.is_some_and(|rules| rules.values().any(catalog::own)))
}

/// Build all rules and proofs. Returns the CID of the document. An error names every proof that is not done, and the rest is
/// there nevertheless.
pub fn build() -> Result<String> {
    mark(Path::new(HERE), cache::notes(PROJECTS).as_deref());
    let mut work = Work::new(Path::new(HERE), false)?;
    let contracts: Vec<Contract> = work.form.contracts.values().cloned().collect();
    let proofs: Vec<&(String, Option<String>)> = contracts.iter().flat_map(|contract| &contract.proofs).collect();
    if work.lean.lake() {
        let mut modules = vec![];
        for (source, key) in [(&work.form.model, "model"), (&work.form.library, "library")] {
            if let Source::Lean(items) = source {
                modules.extend(form::modules(work.here, items, key)?);
            }
        }
        for entry in work.form.rules.values() {
            if let Entry::Lean { file, .. } = entry {
                modules.extend(form::module(file));
            }
        }
        if generated::wanted(work.here, &work.lean.roots, &modules)?.is_empty() {
            work.ahead(&modules)?;
        }
    }
    work.rules()?;
    work.save(false)?;
    let names: Vec<String> = work.form.contracts.keys().cloned().collect();
    let mut problems = vec![];
    // A published library is only there for proofs.
    if !proofs.is_empty() || matches!(work.form.library, Source::Lean(_)) {
        work.library()?;
    }
    if !proofs.is_empty() {
        if work.lean.lake() {
            let modules: Vec<String> = proofs.iter().filter_map(|(file, _)| form::module(file)).collect();
            work.generate(&modules)?;
            work.ahead(&modules)?;
        }
        for name in names {
            problems.extend(work.contract(&name, None)?);
        }
    }
    let key = work.save(true)?;
    need!(problems.is_empty(), "{}", problems.join("\n\n"));
    Ok(key)
}

/// ethotype env lean FILE. Compile what this trusted file imports from the project, and run Lean on it.
pub fn env(source: &Path) -> Result<i32> {
    need!(
        source.extension().is_some_and(|ending| ending == "lean") && source.is_file(),
        "Expected a trusted local .lean file"
    );
    let here = Path::new(HERE);
    let mut project = None;
    if here.join(catalog::FILE).is_file() {
        let text = fs::read_to_string(source).map_err(|err| Error::file(source, err))?;
        // The checker's own modules are there for every file.
        let own = |name: &String| !modules::shipped(name) && !lean::modules::ours(name);
        let imports: Vec<String> = modules::header(&text).0.into_iter().filter(own).collect();
        if !imports.is_empty() {
            // The user named one file to run, and not what it imports.
            if !known(here, cache::notes(PROJECTS).as_deref()) {
                return Err(outdated(UNBUILT));
            }
            let mut work = Work::new(here, true)?;
            work.supply(&imports)?;
            work.compile(&imports)?;
            project = Some(work);
        }
    }
    // The project keeps its folders until Lean is done.
    lean::env(source, project.as_ref().map_or(&[], |work| &work.lean.folders))
}

/// What `ethotype prove` is asked for: a rule of the project by its name, or a published one.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Choice {
    Own(String),
    /// The name that it gets here, and the domain or the document that it comes from.
    Published {
        rule: Rule,
        /// What its publisher calls the definitions in it.
        names: Option<Vec<u8>>,
        label: String,
        source: Option<String>,
    },
}

/// ethotype prove, with a theorem in a file of this project. Whatever the project lacks for it is written: the rule
/// and the contract in ethotype.toml, and a first theorem. Returns the text for the user.
pub fn prove(choice: &Choice, contract: &str) -> Result<String> {
    prove_in(Path::new(HERE), choice, contract)
}

fn prove_in(here: &Path, choice: &Choice, contract: &str) -> Result<String> {
    let path = here.join(catalog::FILE);
    let old = if sys::present(&path) { Some(catalog::read_text(&path)?) } else { None };
    let mut sheet = Sheet { text: old.clone().unwrap_or_else(|| "[properties]\n".into()) };
    let label = choose(here, &mut sheet, choice, &progress)?;
    let name = target(here, &mut sheet, contract)?;
    sheet.save(&path, old.as_deref(), sys::USUAL)?;
    mark(here, cache::notes(PROJECTS).as_deref());
    let mut work = Work::new(here, true)?;
    work.rules()?;
    work.library()?;
    let form = work.form.clone();
    let rule = work.terms[&label].clone();
    let module = match &form.rules[&label] {
        Entry::Lean { file, .. } => form::module(file).unwrap_or_default(),
        Entry::Cid(_) => format!("{}.{}", modules::GENERATED, camel(&label)),
    };
    let starter = Starter::new(&label, &rule, &module, &name);
    let first = starter.as_ref().map(Starter::file).unwrap_or_default();
    // Only a file that imports the rule can have a theorem about it. What else the author works on does not matter.
    let mut about = vec![];
    for (file, _) in &form.contracts[&name].proofs {
        let (files, others) = modules::closure(here, &work.lean.roots, &Vec::from_iter(form::module(file)))?;
        if (files.contains_key(&modules::file(&module)) || others.contains(&module)) && !about.contains(file) {
            about.push(file.clone());
        }
    }
    // The author's own theorems come first. Only without one there is something to begin.
    if !about.contains(&first) {
        let mut problems = vec![];
        for file in &about {
            progress(&format!("Compiling and checking {file}…"));
            problems.extend(work.contract(&name, Some(file))?);
        }
        if let Some(text) = work.shown(&label, &name, contract)? {
            return Ok(text);
        }
        need!(problems.is_empty(), "{}", problems.join("\n\n"));
        let starter = starter.as_ref().map_err(Error::clone)?;
        let before = Sheet { text: catalog::read_text(&path)? };
        let mut after = before.clone();
        // The author can have changed the first theorem, so that it no longer imports this rule.
        if !form.contracts[&name].proofs.iter().any(|(file, _)| *file == first) {
            after.proof(&name, &first)?;
        }
        if !sys::present(&here.join(&first)) {
            sys::create_new(&here.join(&first), starter.text(true).as_bytes())?;
            progress(&format!("Created {first}, a first theorem that lets Lean compute the answer."));
        }
        after.save(&path, Some(&before.text), sys::USUAL)?;
        work.reload()?;
    }
    progress(&format!("Compiling and checking {first}…"));
    let attempt = |work: &mut Work| -> Result<Option<String>> {
        let problems = work.contract(&name, Some(&first))?;
        need!(problems.is_empty(), "{}", problems.join("\n\n"));
        work.shown(&label, &name, contract)
    };
    let answer = attempt(&mut work).or_else(|err| {
        let more = format!("This proof is not enough. Edit {first} and run the same command again.");
        let failed = if err.kind == Kind::Invalid { invalid!("{err}\n\n{more}") } else { err };
        let Ok(starter) = &starter else { return Err(failed) };
        let file = here.join(&first);
        let now = fs::read_to_string(&file).map_err(|err| Error::file(&file, err))?;
        // As long as nobody has changed the first theorem, try the opposite claim too. Never replace anything else.
        let other = match [true, false].map(|holds| starter.text(holds)) {
            [yes, no] if now == yes && starter.values.is_empty() => no,
            [yes, no] if now == no && starter.values.is_empty() => yes,
            _ => return Err(failed),
        };
        if failed.kind != Kind::Invalid {
            return Err(failed);
        }
        fs::write(&file, other)?;
        work.reload()?;
        attempt(&mut work).map_err(|other| {
            let _ = fs::write(&file, &now);
            if other.kind == Kind::Invalid { failed } else { other }
        })
    })?;
    answer.ok_or_else(|| invalid!("{first} has no theorem about {label} and {name}. Write one, or remove the file"))
}

/// The rule in ethotype.toml, by its label.
fn choose(here: &Path, sheet: &mut Sheet, choice: &Choice, say: &dyn Fn(&str)) -> Result<String> {
    let form = Form::parse(here, &sheet.text)?;
    let (rule, names, label, source) = match choice {
        Choice::Own(label) => {
            need!(form.rules.contains_key(label), "No property named {label} in {}", catalog::FILE);
            return Ok(label.clone());
        }
        Choice::Published { rule, names, label, source } => (rule, names, label, source),
    };
    let key = &identity::property_id(rule)?;
    let label = match start::known(&form, key) {
        Some(label) => label.to_string(),
        None => {
            need!(
                !form.rules.contains_key(label) && !form.contracts.contains_key(label),
                "{label} is something else in {}. Add the rule under another name, such as\nother-{label} = \"{key}\"",
                catalog::FILE
            );
            let names = names.as_ref().map(|names| cid(names, Codec::Raw));
            sheet.rule(label, key, source.as_deref(), names.as_deref())?;
            say(&format!("Added the rule {label} to {}.", catalog::FILE));
            label.clone()
        }
    };
    // Whoever asks for a rule has its blocks, and from now on this project has them too.
    let store = Store::new(here);
    store.create()?;
    store.rule(rule)?;
    if let Some(names) = names {
        store.put(names, Codec::Raw)?;
    }
    if !rule.model().parts().is_empty() && form.model == Source::None {
        sheet.model(&identity::model_cid(rule.model()))?;
        say(&format!("Added the model of {label} to {}.", catalog::FILE));
    }
    Ok(label)
}

/// The contract in ethotype.toml, by its name there. It is given by that name or by a file with its bytecode.
fn target(here: &Path, sheet: &mut Sheet, contract: &str) -> Result<String> {
    let form = Form::parse(here, &sheet.text)?;
    if form.contracts.contains_key(contract) {
        return Ok(contract.into());
    }
    let given = here.join(contract);
    need!(
        given.is_file(),
        "Expected the name of a contract in {} or a file with runtime hex, and {contract} is neither",
        catalog::FILE
    );
    let code = read_runtime(&given)?;
    let folder = real(here)?;
    let given_at = given.canonicalize()?;
    let inside = given_at.strip_prefix(&folder).ok().and_then(Path::to_str).filter(|file| file.ends_with(".hex"));
    let file = match inside {
        Some(file) => file.to_string(),
        None => {
            // A project has all that its build needs, so that somebody else can repeat it.
            let stem = given.file_stem().unwrap_or_default().to_string_lossy().into_owned();
            let file = format!("{stem}.hex");
            let copy = here.join(&file);
            if sys::present(&copy) {
                need!(
                    sys::regular(&copy) && read_runtime(&copy).is_ok_and(|known| known == code),
                    "{file} in this project is another contract than {contract}. Copy the new one here under a name \
                     of its own, or over the old one, and name that file"
                );
            } else {
                sys::create_new(&copy, (hex(&code) + "\n").as_bytes())?;
                progress(&format!("Copied {contract} to {file} in this project."));
            }
            file
        }
    };
    if let Some((name, _)) = form.contracts.iter().find(|(_, known)| known.code == file) {
        return Ok(name.clone());
    }
    let name = start::contract_name(&form, Path::new(&file));
    sheet.contract(&name, &file)?;
    progress(&format!("Added the contract {name} to {}.", catalog::FILE));
    Ok(name)
}

/// Proofs of the last build about exactly this contract, for a rule by its name here or by its CID.
pub fn proofs(reference: &str, code: &[u8]) -> Vec<(PathBuf, Vec<u8>)> {
    proofs_in(Path::new(HERE), reference, code)
}

fn proofs_in(here: &Path, reference: &str, code: &[u8]) -> Vec<(PathBuf, Vec<u8>)> {
    let store = Store::new(here);
    let digest = hex(&sha256(code));
    let label = reference.rsplit('/').next().unwrap_or(reference);
    // These are suggestions like every other proof, whoever wrote the note. The checker decides.
    let proofs = store.note().and_then(|note| Note::parse(&note)).unwrap_or_default().proofs;
    let found = proofs
        .into_iter()
        .filter(|proof| proof.digest == digest && [&proof.label, &proof.property].contains(&&label.to_string()));
    found.filter_map(|proof| Some((store.path(&proof.proof), store.block(&proof.proof, limits::BLOCK)?))).collect()
}

/// One build.
struct Work<'a> {
    here: &'a Path,
    quiet: bool,
    form: Form,
    store: Store,
    memory: Memory,
    lean: Lean,
    bench: Option<Bench>,
    /// Folders without a place in the cache.
    kept: Vec<TempDir>,
    below: Below,
    model: String,
    /// Digests from before anything is compiled, see [`sources`] and [`contracts`].
    sources: String,
    contracts: String,
    terms: Terms,
    /// The CIDs of the names for the definitions of these rules.
    names: BTreeMap<String, String>,
    steps: Vec<Step>,
    proved: Vec<Proved>,
    /// The digests of the steps that are done.
    passed: BTreeSet<String>,
}

/// Run something that Lean says a lot about. In a quiet build its messages appear only with an error.
fn heard<T>(quiet: bool, run: impl FnOnce(&mut Log) -> Result<T>) -> Result<T> {
    let mut log = if quiet { Log::quiet() } else { Log::Live };
    run(&mut log).map_err(|err| {
        let said = lean::shorten(&log.text());
        if err.kind != Kind::Invalid || said.is_empty() { err } else { invalid!("{said}\n{err}") }
    })
}

/// What wallets get from a proof with this claim, for a rule with values. Nothing about any other proof.
fn answers(claim: Claim) -> Option<&'static str> {
    match claim {
        Claim::If => Some(
            "This is a one-way proof. Wallets get PASS from it for the inputs that it covers, UNKNOWN for all others, \
             and never FAIL.",
        ),
        Claim::Iff => Some("This proof decides the rule for all inputs. Wallets get PASS or FAIL from it."),
        Claim::Pass | Claim::Fail => None,
    }
}

/// So much of a limit.
fn of(number: u64, most: u64, what: &str) -> String {
    format!("{} of {} {what} ({} %)", figure(number), figure(most), (100 * number).div_ceil(most))
}

impl<'a> Work<'a> {
    fn new(here: &'a Path, quiet: bool) -> Result<Self> {
        let form = Form::read(here)?;
        let store = Store::new(here);
        store.create()?;
        let mut lean = Lean::new(here, Limit::seconds(WAIT))?;
        heard(quiet, |log| lean.prepare(log, if quiet { Limit::seconds(WAIT) } else { Limit::none() }))?;
        Ok(Self {
            here,
            quiet,
            sources: sources(here, &lean.roots, &form)?,
            contracts: contracts(here, &form)?,
            // From before anything is compiled. So a step with a file that changes meanwhile does not count.
            steps: steps(here, &lean.roots, &form)?,
            form,
            store,
            memory: Memory::new(),
            lean,
            bench: None,
            kept: vec![],
            below: Below::default(),
            model: identity::model_cid(&Text::default()),
            terms: Terms::new(),
            names: BTreeMap::new(),
            proved: vec![],
            passed: BTreeSet::new(),
        })
    }

    fn say(&self, text: &str) {
        if !self.quiet {
            progress(text);
        }
    }

    /// The tools, for one more step.
    fn bench(&mut self) -> Result<&mut Bench> {
        if self.bench.is_none() {
            self.bench = Some(heard(self.quiet, |log| Bench::new(log, Limit::seconds(WAIT)))?);
        }
        let bench = self.bench.as_mut().ok_or_else(|| invalid!("Lean has no tools"))?;
        bench.limit = Limit::seconds(WAIT);
        Ok(bench)
    }

    /// Blocks from this project, and otherwise from wherever a published one is.
    fn fetch(&self, key: &str, limit: usize) -> Result<Vec<u8>> {
        self.store.block(key, limit).map_or_else(|| ipfs::get(key, limit), Ok)
    }

    fn compile(&mut self, modules: &[String]) -> Result {
        let (lean, limit) = (&mut self.lean, if self.quiet { Limit::seconds(WAIT) } else { Limit::none() });
        heard(self.quiet, |log| lean.compile(modules, log, limit))
    }

    fn ahead(&mut self, modules: &[String]) -> Result {
        let (lean, quiet) = (&mut self.lean, self.quiet);
        heard(quiet, |log| lean.ahead(modules, log, Limit::none()))
    }

    /// Write the note about what is there now. Returns the CID of the document. Without `whole` it keeps the proofs of
    /// an earlier build for everything that this one has not proved.
    fn save(&self, whole: bool) -> Result<String> {
        need!(
            sources(self.here, &self.lean.roots, &Form::read(self.here)?)? == self.sources,
            "Project changed while building. Run ethotype build again"
        );
        let (root, rules) = (cache::notes(BUILDS), entries(&self.terms)?);
        let old = self.store.note().filter(|note| !whole && made_here(root.as_deref(), note));
        let old = old.and_then(|note| Note::parse(&note)).unwrap_or_default();
        let new = |old: &Proved| !self.proved.iter().any(|new| old.contract == new.contract && old.label == new.label);
        let there = |old: &Proved| {
            rules.get(&old.label) == Some(&old.property)
                && self.code(&old.contract).is_ok_and(|code| hex(&sha256(&code)) == old.digest)
        };
        // A file that this build has read says all that it has to say, and ethotype.toml which theorems count.
        let read = |old: &Proved| {
            let same = |step: &&Step| step.contract.as_ref() == Some(&old.contract) && step.file == old.file;
            self.steps.iter().filter(same).any(|step| self.passed.contains(&step.digest))
        };
        let wanted = |old: &Proved| {
            let proofs = self.form.contracts.get(&old.contract).map(|contract| &contract.proofs);
            let named = |theorem: &Option<String>| theorem.as_ref().is_none_or(|name| *name == old.theorem);
            proofs.into_iter().flatten().any(|(file, theorem)| *file == old.file && named(theorem))
        };
        let mut proofs = self.proved.clone();
        proofs.extend(old.proofs.into_iter().filter(|old| new(old) && there(old) && wanted(old) && !read(old)));
        proofs.sort_by(|a, b| (&a.contract, &a.label).cmp(&(&b.contract, &b.label)));
        // What passed with other rules, another model or other packages has to pass again.
        let same = old.sources == self.sources;
        let mut passed = if same { old.passed } else { BTreeSet::new() };
        passed.extend(self.passed.clone());
        passed.retain(|digest| self.steps.iter().any(|step| step.digest == *digest));
        // The folder has everything that a publication sends, and that is also the code of each contract with a proof.
        for proof in &proofs {
            if let Some(code) = self.code(&proof.contract).ok().filter(|code| hex(&sha256(code)) == proof.digest) {
                self.store.put(&code, Codec::Raw)?;
            }
        }
        let library = self.below.libraries.last().map(|library| identity::library_cid(library));
        let own = (self.form.model != Source::None).then(|| self.model.clone());
        let (part, _) = part_in(self.here, &self.terms, &self.names, &proofs, &self.store, own.as_deref())?;
        let whole = whole_in(&part, &self.store)?;
        for page in &whole.pages {
            self.store.put(&page.raw()?, Codec::Dag)?;
        }
        let key = self.store.put(&whole.raw()?, Codec::Dag)?;
        let note = Note {
            document: key.clone(),
            model: own,
            library: library.or(old.library.filter(|key| match &self.form.library {
                Source::None => false,
                Source::Cid(named) => named == key,
                Source::Lean(_) => same,
            })),
            names: self.names.clone(),
            passed,
            proofs,
            rules,
            sources: self.sources.clone(),
            contracts: self.contracts.clone(),
            roots: self.lean.roots.clone(),
        };
        self.store.save(&note.json())?;
        remember(root.as_deref(), &note.json());
        Ok(key)
    }

    /// Read ethotype.toml again after an edit that changes no rule.
    fn reload(&mut self) -> Result {
        self.form = Form::read(self.here)?;
        self.sources = sources(self.here, &self.lean.roots, &self.form)?;
        self.contracts = contracts(self.here, &self.form)?;
        self.steps = steps(self.here, &self.lean.roots, &self.form)?;
        Ok(())
    }

    /// Note that a step has passed: one file about a contract or all of them, or without a contract the library.
    fn pass(&mut self, contract: Option<&str>, only: Option<&str>) {
        let done = |step: &&Step| step.contract.as_deref() == contract && only.is_none_or(|only| only == step.file);
        self.passed.extend(self.steps.iter().filter(done).map(|step| step.digest.clone()));
    }

    /// Note a proof of this rule and this contract and say where it is, if there is one.
    fn shown(&self, label: &str, contract: &str, given: &str) -> Result<Option<String>> {
        let Some(proof) = self.proved.iter().find(|proof| proof.label == label && proof.contract == contract) else {
            return Ok(None);
        };
        self.save(false)?;
        if let Some(text) = answers(proof.claim) {
            progress(text);
        }
        let (codes, scalars) = inputs::split(&inputs::names(&self.terms[label])?);
        let wallet: Vec<&str> = scalars.iter().filter_map(|name| name.strip_prefix("wallet:")).collect();
        // Anything else is on the chain.
        let file = codes.is_empty() && wallet.len() == scalars.len();
        let code = &self.form.contracts[contract].code;
        let target = if !file {
            "ADDRESS"
        } else if given == contract {
            code
        } else {
            given
        };
        let mut hint = ["ethotype", "check", label, target].map(String::from).to_vec();
        hint.extend(wallet.iter().flat_map(|name| ["--input".into(), format!("{name}=VALUE")]));
        Ok(Some(format!(
            "CHECKED {} proof={} property={} runtime_sha256={}\nGet the verdict with\n{}",
            proof.theorem,
            proof.proof,
            proof.property,
            proof.digest,
            hint.iter().map(|word| display::shell(word)).collect::<Vec<_>>().join(" ")
        )))
    }

    /// The modules of a list in ethotype.toml, compiled, and a digest of all that they come from.
    fn listed(&mut self, items: &[String], key: &str) -> Result<(Vec<String>, String)> {
        let modules = form::modules(self.here, items, key)?;
        self.generate(&modules)?;
        self.compile(&modules)?;
        let stamps = modules.iter().map(|module| self.lean.stamp(module)).collect::<Result<Vec<_>>>()?;
        let parts: Vec<&str> = modules.iter().chain(&stamps).map(String::as_str).collect();
        Ok((modules.clone(), Memory::key(&parts)))
    }

    /// What these modules import and no file of the author has: a published model or library, rules and contracts.
    fn supply(&mut self, modules: &[String]) -> Result {
        let (files, others) = modules::closure(self.here, &self.lean.roots, modules)?;
        // A file of that name does not count once ethotype.toml names a published one.
        let needs = |name: &str, source: &Source| {
            others.contains(name) || matches!(source, Source::Cid(_)) && files.contains_key(&modules::file(name))
        };
        let library = needs(LIBRARY, &self.form.library);
        if library || needs(MODEL, &self.form.model) || others.iter().any(|name| modules::generated(name)) {
            self.define()?;
        }
        if library {
            self.library()?;
        }
        self.generate(modules)
    }

    /// The model, with all of its blocks in the project.
    fn define(&mut self) -> Result {
        let text = match self.form.model.clone() {
            Source::None => return Ok(()),
            Source::Cid(key) => {
                let text = property_dag::model_text(&|key, limit| self.fetch(key, limit), &key)?;
                self.store.model(&text)?;
                text
            }
            Source::Lean(items) => {
                let (modules, stamp) = self.listed(&items, "model")?;
                let note = Memory::key(&["model", &tools_key(), &stamp]);
                let known = self.memory.get(&note);
                let store = self.store.clone();
                let known =
                    known.and_then(|key| property_dag::model_text(&|key, limit| store.get(key, limit), &key).ok());
                if let Some(text) = known {
                    text
                } else {
                    self.say("Writing the model…");
                    let more = self.lean.folders.clone();
                    let (text, left) = self.bench()?.export(false, &Below::default(), &[], &modules, &more)?;
                    self.left(&left, "model");
                    self.memory.put(&note, &self.store.model(&text)?);
                    text
                }
            }
        };
        self.model = identity::model_cid(&text);
        self.below.model = Arc::new(text);
        self.layers(&self.below.clone(), "the model")?;
        if matches!(self.form.model, Source::Cid(_)) && !self.lean.lake() && self.form.authored() {
            let (folder, key) = (self.model_text()?, self.model.clone());
            self.lean.give(MODEL, &folder, &key);
        }
        Ok(())
    }

    fn left(&self, names: &[String], what: &str) {
        if let Some(first) = names.first() {
            let more = if names.len() > 1 { format!(" and {} more", names.len() - 1) } else { String::new() };
            self.say(&format!(
                "The {what} leaves out {first}{more}. Tactics, notation and what rests on another axiom are for authors \
                 only."
            ));
        }
    }

    /// Let the checker load these layers, which it keeps for all that follows, and show their size.
    /// `what` names the uppermost one in an error.
    fn layers(&mut self, below: &Below, what: &str) -> Result {
        let mut cids = vec![];
        if !below.model.parts().is_empty() {
            cids.push(("model", identity::model_cid(&below.model), &*below.model, limits::MODEL_STEPS));
        }
        for layer in &identity::stack(&below.model, &below.libraries)? {
            let at = cids.len() - usize::from(!below.model.parts().is_empty());
            let steps = if at == 0 { limits::LIBRARY_STEPS } else { limits::UPPER_STEPS };
            cids.push(("library", layer.cid.clone(), &below.libraries[at].text, steps));
        }
        let key = |cid: &str| Memory::key(&["steps", &checker_key(), cid]);
        if cids.iter().any(|(_, cid, _, _)| self.memory.get(&key(cid)).is_none()) {
            self.say("Checking the definitions as a wallet does…");
            let ask = |again: bool| {
                let question = Question::Layers { model: &below.model, libraries: &below.libraries, again };
                heard(true, |log| check::ask(question, log, Limit::seconds(limits::WAIT))).map_err(|err| {
                    if err.kind == Kind::Invalid { invalid!("No wallet could load this.\n{err}") } else { err }
                })
            };
            let mut answer = match ask(false) {
                // The layers below passed before, so it is the uppermost one that takes too much.
                Err(err) if err.kind == Kind::Invalid && err.text.contains(OUT_OF_STEPS) => {
                    let most = cids.last().map_or(0, |(_, _, _, most)| *most);
                    let used = self.bench()?.cost(below).filter(|used| *used > most);
                    let much = used.map_or_else(
                        || format!("It takes more than the {} steps that a check has", figure(most)),
                        |used| display::above(used, most, "steps of the kernel"),
                    );
                    return Err(invalid!("No wallet could load {what}. {much}.\n{}", err.text));
                }
                answer => answer?,
            };
            // An earlier check has kept a layer, and nobody has noted its steps.
            if cids
                .iter()
                .zip(answer.trim_start_matches("LAYERS ").split(' '))
                .any(|((_, cid, _, _), steps)| steps == "-" && self.memory.get(&key(cid)).is_none())
            {
                answer = ask(true)?;
            }
            for ((_, cid, _, _), steps) in cids.iter().zip(answer.trim_start_matches("LAYERS ").split(' ')) {
                if steps != "-" {
                    self.memory.put(&key(cid), steps);
                }
            }
        }
        // Only the uppermost one is new here.
        if let Some((what, cid, text, most)) = cids.last() {
            let size: usize = text.blocks().iter().map(Vec::len).sum();
            let steps = self.memory.get(&key(cid)).and_then(|steps| steps.parse().ok());
            let steps = steps.map_or(String::new(), |steps| format!("{}, ", of(steps, *most, "steps")));
            let parts = text.parts().len();
            self.say(&format!(
                "{what} {cid}\n  {steps}{parts} of {} parts, {} bytes",
                limits::PARTS,
                figure(size as u64)
            ));
        }
        Ok(())
    }

    /// A folder of the cache that these parts name, filled once.
    fn folder(&mut self, parts: &[&str], fill: impl FnOnce(&mut Self, &Path) -> Result) -> Result<PathBuf> {
        let root = cache::directory("texts").filter(|root| cache::prepare(root).is_ok());
        if let Some(root) = &root {
            cache::tidy(root, modules::UNUSED);
        }
        let place = root.as_ref().map(|root| root.join(Memory::key(parts)));
        if let Some(place) = place.as_ref().filter(|place| place.is_dir()) {
            cache::mark(place);
            return Ok(place.clone());
        }
        let work = root.as_ref().map_or_else(TempDir::new, |root| TempDir::within(root, "tmp"))?;
        fill(self, work.path())?;
        if let Some(place) = place
            && (fs::rename(work.path(), &place).is_ok() || place.is_dir())
        {
            return Ok(place);
        }
        let path = work.path().to_path_buf();
        self.kept.push(work);
        Ok(path)
    }

    /// The model as a module that has what a wallet has. A project that names a published model imports it as `Model`.
    fn model_text(&mut self) -> Result<PathBuf> {
        let (key, text) = (self.model.clone(), self.below.model.clone());
        self.folder(&["model", &tools_key(), &key], |work, folder| {
            let out = folder.join(format!("{MODEL_TEXT}.olean"));
            work.bench()?.module(MODEL_TEXT, false, None, &[&text], &out, &[])?;
            alias(folder, MODEL, MODEL_TEXT, &[folder.into()])
        })
    }

    /// The same for a published library, with those that it rests on.
    fn library_text(&mut self) -> Result<PathBuf> {
        let libraries = self.below.libraries.clone();
        let model = if self.below.model.parts().is_empty() { None } else { Some(self.model_text()?) };
        let key = libraries.last().map_or(String::new(), |library| identity::library_cid(library));
        let rests = Below { model: self.below.model.clone(), libraries: vec![] };
        self.folder(&["library", &tools_key(), &key], |work, folder| {
            let more: Vec<_> = model.into_iter().collect();
            let below = more.first().map(|_| (MODEL_TEXT, &rests));
            let texts: Vec<&Text> = libraries.iter().map(|library| &library.text).collect();
            let out = folder.join(format!("{LIBRARY_TEXT}.olean"));
            work.bench()?.module(LIBRARY_TEXT, true, below, &texts, &out, &more)?;
            alias(folder, LIBRARY, LIBRARY_TEXT, &[&[folder.into()], &more[..]].concat())
        })
    }

    /// Write the files below `Ethotype` that these modules import.
    fn generate(&mut self, modules: &[String]) -> Result {
        let wanted = generated::wanted(self.here, &self.lean.roots, modules)?;
        if !wanted.is_empty() {
            generated::table(self.here)?;
        }
        for module in wanted {
            let text = match generated::kind(&self.form, &module)? {
                generated::Kind::Table => continue,
                generated::Kind::Contract(name) => {
                    let file = &self.form.contracts[name].code;
                    generated::contract(name, file, &self.code(name)?)
                }
                generated::Kind::Rule(label) => {
                    let label = label.to_string();
                    let rule = self.published(&label)?;
                    let imports = if rule.model().parts().is_empty() { vec![] } else { self.imports(&label, &rule)? };
                    let key = identity::property_id(&rule)?;
                    self.given(&label, &key)?;
                    let names = self.names.get(&label).map(|names| self.store.get(names, limits::NAMES)).transpose()?;
                    generated::rule(&label, &key, &rule, names.as_deref(), &imports)?
                }
            };
            generated::write(self.here, &module, &text)?;
        }
        Ok(())
    }

    fn code(&self, contract: &str) -> Result<Vec<u8>> {
        code_in(self.here, &self.form, contract)
    }

    /// The modules with the definitions that a published rule names.
    fn imports(&self, label: &str, rule: &Rule) -> Result<Vec<String>> {
        let own = identity::model_cid(rule.model());
        need!(
            self.form.model != Source::None,
            "The rule {label} is about a model of its own, and ethotype.toml names none. Write this line at the top:\n\
             model = \"{own}\""
        );
        need!(
            own == self.model,
            "The rule {label} is on the model {own}, and this project is on {}. A theorem can only name a rule on the \
             model of its project",
            self.model
        );
        match &self.form.model {
            Source::Lean(items) => form::modules(self.here, items, "model"),
            _ => {
                need!(
                    !self.lean.lake() || self.here.join(modules::file(MODEL)).is_file(),
                    "Lake builds this project, and Lake cannot build a published model. Write a file {MODEL}.lean \
                     that imports the Lean modules which this model was made from. Ethotype compares them with it"
                );
                Ok(vec![MODEL.into()])
            }
        }
    }

    /// A rule that ethotype.toml names by its CID, with all of its blocks in the project.
    fn published(&mut self, label: &str) -> Result<Rule> {
        if let Some(rule) = self.terms.get(label) {
            return Ok(rule.clone());
        }
        let Some(Entry::Cid(key)) = self.form.rules.get(label) else {
            return Err(invalid!("{label} is no published rule"));
        };
        let rule = property_dag::read(&|key, limit| self.fetch(key, limit), key)?;
        self.store.rule(&rule)?;
        self.terms.insert(label.into(), rule.clone());
        Ok(rule)
    }

    /// All rules of the project.
    fn rules(&mut self) -> Result {
        self.define()?;
        for (label, entry) in self.form.rules.clone() {
            match entry {
                Entry::Cid(key) => {
                    self.published(&label)?;
                    // The catalog of this project lists it too, so it has to be a rule.
                    let note = Memory::key(&["inspected", &tools_key(), &key]);
                    if self.memory.get(&note).is_none() {
                        let question = Question::Inspect { rule: &self.terms[&label], names: None, name: None };
                        heard(true, |log| check::ask(question, log, Limit::seconds(limits::WAIT)))
                            .map_err(|err| Error { text: format!("The published rule {label}: {err}"), ..err })?;
                        self.memory.put(&note, "");
                    }
                    self.given(&label, &key)?;
                    self.say(&format!("{label} {key} (published)"));
                }
                Entry::Lean { file, inputs } => {
                    let rule = self.rule(&label, &file, &inputs)?;
                    self.terms.insert(label, rule);
                }
            }
        }
        Ok(())
    }

    /// The names that ethotype.toml has for a published rule, if they fit it. They only help to read the rule, so a
    /// build goes on without them.
    fn given(&mut self, label: &str, key: &str) -> Result {
        let Some(names) = self.form.names.remove(label) else { return Ok(()) };
        let left_out = |why: &str| progress(&format!("The names for {label} are left out. {why}"));
        let raw = match self.fetch(&names, limits::NAMES) {
            Ok(raw) => raw,
            Err(err) => {
                left_out(&err.text);
                return Ok(());
            }
        };
        let note = Memory::key(&["named", &tools_key(), key, &names]);
        if self.memory.get(&note).is_none() {
            if let Err(why) = lean::named(&self.terms[label], &raw)? {
                left_out(&format!("They do not fit it: {why}."));
                return Ok(());
            }
            self.memory.put(&note, "");
        }
        self.store.put(&raw, Codec::Raw)?;
        self.names.insert(label.into(), names);
        Ok(())
    }

    /// Compile a rule of this project against the text of its model. The project itself reads the same file with
    /// its Lean modules, and the kernel compares the two.
    fn rule(&mut self, label: &str, file: &str, inputs: &[String]) -> Result<Rule> {
        let module = form::module(file).unwrap_or_default();
        let name = module.rsplit('.').next().unwrap_or_default().to_string();
        let source = fs::read_to_string(self.here.join(file)).map_err(|err| Error::file(file, err))?;
        let (imports, end) = modules::header(&source);
        let imports: Vec<String> = imports.into_iter().filter(|import| !modules::shipped(import)).collect();
        if let Some(import) = imports.first() {
            need!(
                self.form.model != Source::None,
                "{file} imports {import}. A rule can name what its model has, and this project has no model. Write \
                 the modules with those definitions at the top of ethotype.toml, such as model = [\"{import}\"]"
            );
        }
        self.compile(std::slice::from_ref(&module))?;
        let own = self.lean.stamp(&module)?;
        let note = Memory::key(&["rule", &tools_key(), &self.model, &module, &inputs.join(" "), &own, &source]);
        if let Some(found) = self.memory.get(&note)
            && let [key, names, text] = found.splitn(3, '\n').collect::<Vec<_>>()[..]
            && let Ok(rule) = property_dag::read(&|key, limit| self.store.get(key, limit), key)
            && (names.is_empty() || self.store.block(names, limits::NAMES).is_some())
        {
            if !names.is_empty() {
                self.names.insert(label.into(), names.into());
            }
            self.show(label, &rule, text)?;
            return Ok(rule);
        }
        let (model, more) = (self.below.model.clone(), self.lean.folders.clone());
        let work = TempDir::new()?;
        let mut folders = vec![work.path().to_path_buf()];
        if self.form.model != Source::None {
            let (texts, key) = (self.model_text()?, self.model.clone());
            // A rule names its model by the modules of the project. Each of these names is the text of the model, and
            // stays that for the next build. They are in one folder that comes before the text, because Lean looks for
            // all modules with the same first part in the first folder that has one of them.
            if !imports.is_empty() {
                let named = self.folder(&["alias", &tools_key(), &key, &imports.join(" ")], |_, folder| {
                    let folders = [folder.into(), texts.clone()];
                    imports.iter().try_for_each(|import| alias(folder, import, MODEL_TEXT, &folders))
                })?;
                folders.push(named);
            }
            folders.push(texts);
        }
        // The text of a model has no programs, so nothing on it can be compiled into one.
        let changed = format!("{} noncomputable section{}", &source[..end], &source[end..]);
        let changed = if end == 0 { format!("noncomputable section {source}") } else { changed };
        let question = modules::file(QUESTION);
        fs::write(work.path().join(&question), changed)?;
        let out = work.path().join(format!("{QUESTION}.olean"));
        let mut said = Log::quiet();
        let options = ["relaxedAutoImplicit=false"];
        let done = lean::compile(work.path(), &question, &out, &folders, &options, &mut said, Limit::seconds(WAIT))?;
        if !done {
            let why = self.bench()?.missing(&model, &module, &name, &more)?;
            let said = lean::shorten(&said.text()).replace(&question, file);
            let said: String = said.lines().take(12).map(|line| format!("  {line}\n")).collect();
            return Err(invalid!(
                "Lean accepts {file} with the modules of your project, and not with the model as it is published.\n\
                 {}\n\nOn the published model Lean says:\n{}",
                why.trim_end(),
                said.trim_end()
            ));
        }
        let rejected = |err: Error| if err.kind == Kind::Invalid { invalid!("Rejected {file}\n{err}") } else { err };
        let (rule, names) = self.bench()?.rule(&model, QUESTION, &name, inputs, &folders).map_err(rejected)?;
        need!(inputs::names(&rule)? == inputs, "Unexpected predicate input declarations");
        // Without a model and Lake, the two are the same file on the same modules.
        if self.form.model != Source::None || self.lean.lake() {
            self.bench()?.agrees(&model, &module, &name, &rule, &more).map_err(rejected)?;
        }
        let mut named = None;
        if let Some(raw) = names {
            match lean::named(&rule, &raw)? {
                Ok(text) => named = Some((self.store.put(&raw, Codec::Raw)?, text)),
                Err(why) => progress(&format!("ethotype show {label} will have no names of definitions: {why}.")),
            }
        }
        let (names, text) = match named {
            Some((names, text)) => (names, text),
            None => {
                let question = Question::Inspect { rule: &rule, names: None, name: None };
                let ask = |log: &mut Log| check::ask(question, log, Limit::seconds(limits::WAIT));
                (String::new(), heard(true, ask).map_err(rejected)?)
            }
        };
        let key = self.store.rule(&rule)?;
        if !names.is_empty() {
            self.names.insert(label.into(), names.clone());
        }
        self.memory.put(&note, &format!("{key}\n{names}\n{text}"));
        self.show(label, &rule, &text)?;
        Ok(rule)
    }

    /// What the table of a rule says, if no build of this project has said it yet. Authors compare it with what they
    /// meant.
    fn show(&self, label: &str, rule: &Rule, text: &str) -> Result {
        if self.quiet {
            return Ok(());
        }
        let raw = identity::predicate(rule)?;
        let key = cid(&raw, Codec::Dag);
        let note = Memory::key(&["shown", &place(self.here).unwrap_or_default(), label]);
        if self.memory.get(&note).as_ref() != Some(&key) {
            self.say(&display::quoted(&beginning(text.trim_end(), label)));
            self.memory.put(&note, &key);
        }
        self.say(&format!("{label} {key} ({} + {} bytes)", raw.len(), rule.len()));
        Ok(())
    }

    /// The library of the project, for the proofs about all contracts.
    fn library(&mut self) -> Result {
        match self.form.library.clone() {
            Source::None => return Ok(()),
            Source::Cid(key) => {
                let rule = Rule::new(vec![], self.below.model.clone());
                self.below.libraries = property_dag::libraries(&|key, limit| self.fetch(key, limit), &key, &rule)?;
                for library in &self.below.libraries {
                    self.store.library(library)?;
                }
                if !self.lean.lake() {
                    // The module of the library has the model as data, with the names that the author's files have.
                    need!(
                        !matches!(self.form.model, Source::Lean(_)),
                        "A Lean file cannot import a published library together with the files of its model. Name the \
                         model by its CID too, and write import {MODEL} in the files that use it:\nmodel = \"{}\"",
                        self.model
                    );
                    let folder = self.library_text()?;
                    self.lean.give(LIBRARY, &folder, &key);
                }
            }
            Source::Lean(items) => {
                let (modules, stamp) = self.listed(&items, "library")?;
                let rules: Vec<Rule> = self.terms.values().filter(|rule| rule.brings_types()).cloned().collect();
                let types = rules.iter().map(|rule| hex(&sha256(rule))).collect::<Vec<_>>().join(" ");
                let note = Memory::key(&["library", &tools_key(), &self.model, &stamp, &types]);
                let store = self.store.clone();
                let read = |key: String| -> Option<Vec<Arc<Library>>> {
                    let rule = Rule::new(vec![], self.below.model.clone());
                    property_dag::libraries(&|key, limit| store.get(key, limit), &key, &rule).ok()
                };
                self.below.libraries = match self.memory.get(&note).and_then(read) {
                    Some(libraries) => libraries,
                    None => {
                        self.say("Writing the library…");
                        let (below, more) = (self.below.clone(), self.lean.folders.clone());
                        let rules: Vec<&Rule> = rules.iter().collect();
                        let (text, left) = self.bench()?.export(true, &below, &rules, &modules, &more)?;
                        self.left(&left, "library");
                        let library = Library::new(&self.model, text)?;
                        self.memory.put(&note, &self.store.library(&library)?);
                        vec![Arc::new(library)]
                    }
                };
            }
        }
        self.layers(&self.below.clone(), "the library of this project")?;
        self.pass(None, None);
        Ok(())
    }

    /// The rules that a theorem of this project can name, with the names of their definitions.
    fn named(&self) -> Vec<(String, &String, &Rule)> {
        let name = |label: &String| match &self.form.rules[label] {
            Entry::Cid(_) => camel(label),
            Entry::Lean { file, .. } => Path::new(file).file_stem().unwrap_or_default().to_string_lossy().into_owned(),
        };
        let usable = |rule: &Rule| rule.model().parts().is_empty() || *rule.model() == self.below.model;
        self.terms.iter().filter(|(_, rule)| usable(rule)).map(|(label, rule)| (name(label), label, rule)).collect()
    }

    /// Read the theorems about a contract, write its library and its proofs, and check each proof from its blocks.
    /// `only` is one of its files. Returns what is wrong.
    fn contract(&mut self, name: &str, only: Option<&str>) -> Result<Vec<String>> {
        let Contract { proofs, .. } = self.form.contracts[name].clone();
        let proofs: Vec<_> = proofs.into_iter().filter(|(file, _)| only.is_none_or(|only| only == file)).collect();
        if proofs.is_empty() {
            return Ok(vec![]);
        }
        let code = self.code(name)?;
        let modules: Vec<String> = proofs.iter().filter_map(|(file, _)| form::module(file)).collect();
        self.generate(&modules)?;
        self.compile(&modules)?;
        let stamps = modules.iter().map(|module| self.lean.stamp(module)).collect::<Result<Vec<_>>>()?;
        let known = self.named();
        let mut parts = vec!["contract".to_string(), tools_key(), hex(&sha256(&code)), self.model.clone()];
        parts.push(format!("{:?} {:?}", proofs, self.form.library == Source::None));
        parts.extend(self.below.libraries.last().map(|library| identity::library_cid(library)));
        parts.extend(stamps);
        for (name, label, rule) in &known {
            parts.push(format!("{name} {label} {}", identity::property_id(rule)?));
        }
        let note = Memory::key(&parts.iter().map(String::as_str).collect::<Vec<_>>());
        let found = self.memory.get(&note).and_then(|text| Built::parse(&text));
        let here = |built: &Built| {
            built
                .library
                .iter()
                .chain(built.proofs.iter().map(|proof| &proof.block))
                .all(|key| self.store.block(key, limits::BLOCK).is_some())
        };
        let built = match found.filter(here) {
            Some(built) => built,
            None => {
                let built = self.state(name, &code, &proofs)?;
                self.memory.put(&note, &built.json());
                built
            }
        };
        let mut below = self.below.clone();
        if let Some(key) = &built.library {
            let rule = Rule::new(vec![], self.below.model.clone());
            below.libraries = property_dag::libraries(&|key, limit| self.store.get(key, limit), key, &rule)?;
        }
        self.say(&format!("{name}, {} bytes", figure(code.len() as u64)));
        if built.library.is_some() {
            self.layers(&below, &format!("the library of {name}"))?;
        }
        let mut problems = built.problems;
        for proof in built.proofs {
            problems.extend(self.check(name, &code, &proof, &below)?);
        }
        if problems.is_empty() {
            self.pass(Some(name), only);
        }
        Ok(problems)
    }

    fn state(&mut self, name: &str, code: &[u8], proofs: &[(String, Option<String>)]) -> Result<Built> {
        self.say(&format!("Reading the proofs about {name}…"));
        let (below, more) = (self.below.clone(), self.lean.folders.clone());
        let terms = self.terms.clone();
        let known: Vec<(String, String)> =
            self.named().into_iter().map(|(name, label, _)| (name, label.clone())).collect();
        let named: Vec<Named> = known.iter().map(|(name, label)| Named { name, rule: &terms[label] }).collect();
        let wanted: Vec<Wanted> = proofs
            .iter()
            .map(|(file, theorem)| Wanted { module: form::module(file).unwrap_or_default(), theorem: theorem.clone() })
            .collect();
        let own = self.form.library != Source::None;
        let read = self.bench()?.proofs(&below, &named, code, &wanted, own, &more);
        let read = read.map_err(|err| Error { text: format!("The proofs about {name}: {}", err.text), ..err })?;
        let mut chain: Vec<String> =
            identity::stack(&below.model, &below.libraries)?.into_iter().map(|layer| layer.cid).collect();
        let mut library = None;
        if let Some(text) = read.library {
            let base = chain.last().unwrap_or(&self.model);
            let key = self.store.library(&Library::new(base, Text::cut(&text)?)?)?;
            chain.push(key.clone());
            library = Some(key);
        }
        let mut built = Built { library, proofs: vec![], problems: read.problems };
        for stated in read.proofs {
            let (name, label) = &known[stated.rule];
            // The same definition with other inputs is another rule, and the theorem says the same about it.
            let rows = |label: &String| terms[label].iter().skip_while(|c| **c != b'\n').copied().collect::<Vec<u8>>();
            let same = |other: &&(String, String)| other.0 == *name && rows(&other.1) == rows(label);
            for (_, label) in known.iter().filter(same) {
                // Its first line names the rule, so each rule has a block of its own.
                let block = self.write(&stated, label, code, &known, &chain)?;
                built.proofs.push(BuiltProof {
                    file: modules::file(&stated.module),
                    label: label.clone(),
                    theorem: stated.theorem.clone(),
                    block: block.clone(),
                });
            }
        }
        Ok(built)
    }

    /// The block of a proof of this rule.
    fn write(
        &self,
        stated: &Stated,
        label: &str,
        code: &[u8],
        known: &[(String, String)],
        chain: &[String],
    ) -> Result<String> {
        let mut premises = vec![];
        for (rule, contracts) in &stated.premises {
            premises.push((contracts.clone(), identity::property_id(&self.terms[&known[*rule].1])?));
        }
        let library = stated.level.checked_sub(1).and_then(|at| chain.get(at)).cloned();
        let header = Header { claim: stated.claim, library, evaluator: stated.evaluator, premises };
        let raw = format!("{}\n{}", header.line(&identity::property_id(&self.terms[label])?, code), stated.rows);
        need!(
            raw.len() <= limits::PROOF,
            "The proof {} is too long. {}. Give the project a library, with a line such as library = [\"Lemmas\"] \
             above [properties], and its steps move into a library for this contract",
            stated.theorem,
            display::above(raw.len() as u64, limits::PROOF as u64, "bytes")
        );
        self.store.put(&models::deflate(raw.as_bytes(), 6), Codec::Raw)
    }

    /// Check a proof from its blocks, as a wallet does, and show what it costs. Returns what is wrong.
    fn check(&mut self, contract: &str, code: &[u8], proof: &BuiltProof, below: &Below) -> Result<Option<String>> {
        let BuiltProof { file, label, theorem, block } = proof;
        let property = identity::property_id(&self.terms[label])?;
        let note = Memory::key(&["check", &checker_key(), &property, block]);
        let known = self.memory.get(&note).and_then(|text| parse_checked(&text));
        let (claim, steps) = match known {
            Some(known) => known,
            None => {
                let store = self.store.clone();
                let claim = match checked(&|key, limit| store.get(key, limit), &property, code, block) {
                    Ok(claim) => claim,
                    Err(err) if err.kind != Kind::Invalid => return Err(err),
                    Err(err) => {
                        return Ok(Some(format!(
                            "{theorem} is no proof of {label} for a wallet. {}",
                            lean::shorten(&err.text)
                        )));
                    }
                };
                let steps = self.count(&property, code, block, below)?;
                self.memory.put(&note, &checked_note(claim, steps));
                (claim, steps)
            }
        };
        let answer = match claim {
            Claim::Pass => "PASS",
            Claim::Fail => "FAIL",
            Claim::Iff => "PASS or FAIL for all values",
            Claim::If => "PASS for some values",
        };
        let row = steps
            .row
            .map_or(String::new(), |row| format!("\n  one row of values: {}", of(row, limits::ROW_STEPS, "steps")));
        self.say(&format!(
            "  {label}: {answer}, by {theorem}\n  proof {block}\n  {}{row}",
            of(steps.proof, limits::STEPS, "steps")
        ));
        self.proved.push(Proved {
            contract: contract.into(),
            file: file.clone(),
            label: label.clone(),
            property,
            claim,
            proof: block.clone(),
            digest: hex(&sha256(code)),
            theorem: theorem.clone(),
        });
        Ok(None)
    }

    /// The steps of a proof that the checker has accepted.
    fn count(&mut self, property: &str, code: &[u8], block: &str, below: &Below) -> Result<Steps> {
        let store = self.store.clone();
        let get = |key: &str, limit: usize| store.get(key, limit);
        let rule = property_dag::read(&get, property)?;
        let raw = composition::unpack(&get(block, limits::BLOCK)?)?;
        let header = Header::read(&raw, property, code)?;
        let premises =
            header.premises.iter().map(|(_, key)| property_dag::read(&get, key)).collect::<Result<Vec<_>>>()?;
        let (_, scalars) = inputs::split(&inputs::names(&rule)?);
        // Different values of the size of an address.
        let values: Vec<String> = (0..scalars.len()).map(|at| ((1 << 127) - 1 - at as u128).to_string()).collect();
        let plain = Below::default();
        let below = if rule.model().parts().is_empty() { &plain } else { below };
        self.bench()?.count(below, &rule, code, &raw, &premises, &values)
    }
}

fn code_in(here: &Path, form: &Form, contract: &str) -> Result<Vec<u8>> {
    let contract = form.contracts.get(contract).ok_or_else(|| invalid!("No contract named {contract}"))?;
    let path = here.join(&contract.code);
    read_runtime(&path)
        .map_err(|err| if err.kind == Kind::Invalid { invalid!("{}: {err}", path.display()) } else { err })
}

/// So much of a rule that the rest of a build stays on the screen.
fn beginning(text: &str, label: &str) -> String {
    let count = text.lines().count();
    if count <= SHOWN {
        return text.into();
    }
    let first = text.lines().take(SHOWN).collect::<Vec<_>>().join("\n");
    format!("{first}\n… and {} more lines. Read all of it with ethotype show {label}", figure((count - SHOWN) as u64))
}

/// A module that is nothing but another one.
fn alias(folder: &Path, module: &str, of: &str, folders: &[PathBuf]) -> Result {
    let name = modules::file(module);
    let path = folder.join(&name);
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).map_err(|err| Error::file(parent, err))?;
    }
    fs::write(&path, format!("import {of}\n"))?;
    let done = lean::compile(
        folder,
        &name,
        &path.with_extension("olean"),
        folders,
        &[],
        &mut Log::quiet(),
        Limit::seconds(WAIT),
    )?;
    need!(done, "Lean could not read the text of the model");
    Ok(())
}

/// The check of a wallet, with nothing but blocks. Returns what the proof shows.
fn checked(get: property_dag::Get, property: &str, code: &[u8], proof: &str) -> Result<Claim> {
    let rule = property_dag::read(get, property)?;
    let block = get(proof, limits::BLOCK)?;
    let raw = composition::unpack(&block)?;
    let header = Header::read(&raw, property, code)?;
    let libraries = match &header.library {
        Some(named) => property_dag::libraries(get, named, &rule)?,
        None => vec![],
    };
    let codes = [code.to_vec()];
    if !header.claim.tests() && header.premises.is_empty() && inputs::names(&rule)?.is_empty() {
        let evidence = Evidence { positions: vec![0], rule: rule.clone(), proof: block, libraries: libraries.clone() };
        let verdicts = verifier::verify(property, &codes, &[vec![]], &[evidence])?;
        match verdicts[..] {
            [Verdict::Pass] => return Ok(Claim::Pass),
            [Verdict::Fail] => return Ok(Claim::Fail),
            // Ask once more, for the reason.
            _ => {}
        }
    }
    // For values and premises, a wallet brings its own. The checker proves the statement for all of them.
    let mut folder = Folder::new(&codes, &[])?;
    folder.add(&rule, &raw, &[0], &[])?;
    for (at, (_, key)) in header.premises.iter().enumerate() {
        let premise = property_dag::read(get, key)?;
        need!(premise.model() == rule.model(), "A premise is a rule on the same model, and {key} is on another one");
        folder.premise(at, &premise)?;
    }
    let mut log = Log::quiet();
    let question = folder.question("validate", rule.model(), &libraries)?;
    let answer = check::ask(question, &mut log, Limit::seconds(limits::WAIT))
        .map_err(|err| if err.kind == Kind::Invalid { invalid!("The checker says: {}", log.text()) } else { err })?;
    need!(answer == header.claim.name(), "The checker gave an unexpected answer");
    need!(
        header.claim.tests() || !header.premises.is_empty() || !inputs::names(&rule)?.is_empty(),
        "A wallet would answer UNKNOWN"
    );
    Ok(header.claim)
}

fn checked_note(claim: Claim, steps: Steps) -> String {
    let row = steps.row.map_or("-".into(), |row| row.to_string());
    format!("{} {} {} {} {row}", claim.name(), steps.rule, steps.statement, steps.proof)
}

fn parse_checked(text: &str) -> Option<(Claim, Steps)> {
    let [claim, rule, statement, proof, row] = text.split(' ').collect::<Vec<_>>()[..] else { return None };
    let claim = Claim::ALL.into_iter().find(|known| known.name() == claim)?;
    let row = if row == "-" { None } else { Some(row.parse().ok()?) };
    Some((
        claim,
        Steps { rule: rule.parse().ok()?, statement: statement.parse().ok()?, proof: proof.parse().ok()?, row },
    ))
}

/// What came of the theorems about a contract, before any check.
#[derive(Debug, Default, PartialEq, Eq)]
struct Built {
    library: Option<String>,
    proofs: Vec<BuiltProof>,
    problems: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct BuiltProof {
    /// The file with the theorem.
    file: String,
    label: String,
    theorem: String,
    /// The CID of the proof.
    block: String,
}

impl Built {
    fn json(&self) -> String {
        let proofs =
            self.proofs.iter().map(|BuiltProof { file, label, theorem, block }| json!([label, theorem, block, file]));
        let proofs: Vec<Value> = proofs.collect();
        json::canonical(&json!({"library": self.library, "proofs": proofs, "problems": self.problems}))
    }

    fn parse(text: &str) -> Option<Self> {
        let value = json::parse(text.as_bytes()).ok()?;
        let word = |value: &Value| value.as_str().map(String::from);
        let proof = |value: &Value| {
            let [label, theorem, block, file] = [0, 1, 2, 3].map(|at| word(&value[at]));
            Some(BuiltProof { file: file?, label: label?, theorem: theorem?, block: block? })
        };
        Some(Self {
            library: word(&value["library"]),
            proofs: value["proofs"].as_array()?.iter().map(proof).collect::<Option<_>>()?,
            problems: value["problems"].as_array()?.iter().map(word).collect::<Option<_>>()?,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::symlink;

    const TERM: &str = "ethotype-rule-v1\nc ByteArray\nc True\nl 0 1\n";
    const OWN: &str = "ethotype-rule-v1\nc ByteArray\nc Own.fact\nl 0 1\n";

    fn folder() -> TempDir {
        let folder = TempDir::new().unwrap();
        create(folder.path()).unwrap();
        folder
    }

    #[test]
    fn scaffold() {
        let folder = folder();
        let here = folder.path();
        let text = fs::read_to_string(here.join("SizeLimit.lean")).unwrap();
        assert!(text.contains("(code : ByteArray)") && !text.contains("import"));
        assert_eq!(create(here).unwrap_err().text, "Refusing to overwrite ethotype.toml");
        let form = Form::read(here).unwrap();
        assert_eq!(form.rules["size-limit"], Entry::Lean { file: "SizeLimit.lean".into(), inputs: vec![] });
        let other = TempDir::new().unwrap();
        symlink("nowhere", other.path().join("SizeLimit.lean")).unwrap();
        assert_eq!(create(other.path()).unwrap_err().text, "Refusing to overwrite SizeLimit.lean");
        assert_eq!(fs::read_dir(other.path()).unwrap().count(), 1);
    }

    #[test]
    fn only_a_project_of_this_user_is_known() {
        let (work, notes) = (TempDir::new().unwrap(), TempDir::new().unwrap());
        let root = Some(notes.path());
        let here = work.path().join("project");
        fs::create_dir(&here).unwrap();
        assert!(!known(&here, root));
        mark(&here, root);
        assert!(known(&here, root) && !known(work.path(), root) && !known(&here, None));
        fs::write(here.join("new"), "").unwrap();
        assert!(known(&here, root));
        // Another project that came to the same place.
        fs::rename(&here, work.path().join("aside")).unwrap();
        fs::create_dir(&here).unwrap();
        assert!(!known(&here, root) && !known(&work.path().join("aside"), root));
    }

    #[test]
    fn a_long_rule_is_cut() {
        let text = |count: usize| (0..count).map(|line| line.to_string()).collect::<Vec<_>>().join("\n");
        assert_eq!(beginning(&text(SHOWN), "x"), text(SHOWN));
        let cut = beginning(&text(SHOWN + 1234), "size-limit");
        let last = "… and 1,234 more lines. Read all of it with ethotype show size-limit";
        assert_eq!(cut, format!("{}\n{last}", text(SHOWN)));
    }

    /// A project with two rules, one of them on a model, and a proof.
    fn example(here: &Path) -> (Terms, Vec<Proved>) {
        let text: Vec<u8> = (0..100_000).flat_map(|i| format!("{i:011}\n").into_bytes()).collect();
        let model = Arc::new(Text::cut(&text).unwrap());
        let terms = Terms::from([("own".into(), Rule::new(OWN, model)), ("plain".into(), Rule::plain(TERM))]);
        for (name, text) in [
            (
                "ethotype.toml",
                "model = [\"Own\"]\n[properties]\nown = \"Rule.lean\"\nplain = \"Plain.lean\"\n\
                 [contracts.token]\ncode = \"token.hex\"\nproofs = [\"Token.lean\"]\n",
            ),
            ("token.hex", "0001"),
            ("Token.lean", "import Plain"),
            ("Own.lean", "-- model"),
            ("Rule.lean", "import Own"),
            ("Plain.lean", "-- rule"),
        ] {
            fs::write(here.join(name), text).unwrap();
        }
        let store = Store::new(here);
        store.create().unwrap();
        terms.values().for_each(|rule| drop(store.rule(rule).unwrap()));
        store.put(&[0, 1], Codec::Raw).unwrap();
        let header = Header { claim: Claim::Fail, library: None, evaluator: None, premises: vec![] };
        let property = identity::property_id(&terms["plain"]).unwrap();
        let block = models::deflate(format!("{}\n", header.line(&property, &[0, 1])).as_bytes(), 6);
        let proof = Proved {
            contract: "token".into(),
            file: "Token.lean".into(),
            label: "plain".into(),
            property,
            claim: Claim::Fail,
            proof: store.put(&block, Codec::Raw).unwrap(),
            digest: hex(&sha256(&[0, 1])),
            theorem: "Token.plain".into(),
        };
        (terms, vec![proof])
    }

    #[test]
    fn a_build_counts_while_nothing_changes() {
        let (folder, notes) = (TempDir::new().unwrap(), TempDir::new().unwrap());
        let (here, root) = (folder.path(), Some(notes.path()));
        let (terms, proofs) = example(here);
        let build = || {
            let form = Form::read(here).unwrap();
            let store = Store::new(here);
            let own = identity::model_cid(terms["own"].model());
            let (part, _) = part_in(here, &terms, &BTreeMap::new(), &proofs, &store, Some(&own)).unwrap();
            let note = Note {
                document: whole_in(&part, &store).unwrap().key().unwrap(),
                model: Some(own),
                passed: steps(here, &[], &form).unwrap().into_iter().map(|step| step.digest).collect(),
                proofs: proofs.clone(),
                rules: entries(&terms).unwrap(),
                sources: sources(here, &[], &form).unwrap(),
                contracts: contracts(here, &form).unwrap(),
                ..Note::default()
            };
            Store::new(here).save(&note.json()).unwrap();
            note.json()
        };
        let read = || last(here, root).map(|(_, _, terms)| terms);
        let outdated = || read().unwrap_err();
        assert_eq!((outdated().kind, outdated().text.contains("not compiled yet")), (Kind::Outdated, true));
        let whole = build();
        // A build that this user has not made here.
        assert!(outdated().text.contains("somewhere else"));
        assert!(parcel_in(here, root).unwrap_err().text.contains("somewhere else"));
        remember(root, &whole);
        assert_eq!(read().unwrap(), terms);
        // Its proofs are found by the contract and the name or the CID of the rule.
        let property = &proofs[0].property;
        for (reference, code, count) in [
            ("plain", [0, 1], 1),
            (property, [0, 1], 1),
            ("x.org/plain", [0, 1], 1),
            ("own", [0, 1], 0),
            ("plain", [0, 2], 0),
        ] {
            assert_eq!(proofs_in(here, reference, &code).len(), count, "{reference}");
        }
        // Any source, also one that a rule only imports, and the texts for the catalog.
        for (name, text) in [
            ("Own.lean", "-- other"),
            ("Rule.lean", "import Own -- other"),
            ("lean-toolchain", "other"),
            ("lake-manifest.json", "other"),
            ("ethotype.toml", "indexers = []\nmodel = [\"Own\"]\n[properties]\nplain = \"Plain.lean\"\n"),
        ] {
            assert!(parcel_in(here, root).is_ok());
            let old = fs::read(here.join(name)).ok();
            fs::write(here.join(name), text).unwrap();
            assert_eq!(outdated().text, "Project changed. Run ethotype build again", "{name}");
            assert_eq!(parcel_in(here, root).unwrap_err().text, outdated().text);
            match old {
                Some(old) => fs::write(here.join(name), old).unwrap(),
                None => fs::remove_file(here.join(name)).unwrap(),
            }
            assert_eq!(read().unwrap(), terms);
        }
        // The rules come from the note that this user has, and their blocks from anywhere.
        let own = identity::property_id(&terms["own"]).unwrap();
        for (from, to) in [(property.as_str(), own.as_str()), ("\"plain\":\"", "\"plainer\":\"")] {
            Store::new(here).save(&whole.replace(from, to)).unwrap();
            assert!(outdated().text.contains("somewhere else"), "{from}");
        }
        Store::new(here).save(&whole).unwrap();
        let block = Store::new(here).path(&own);
        fs::write(&block, "other").unwrap();
        assert_eq!(outdated().kind, Kind::Outdated);
        Store::new(here).rule(&terms["own"]).unwrap();
        for bad in ["", "[]", "1", "{}", "null"] {
            Store::new(here).save(bad).unwrap();
            remember(root, bad);
            assert!(read().is_err() && proofs_in(here, "plain", &[0, 1]).is_empty());
        }
    }

    #[test]
    fn all_blocks_behind_the_document_are_published() {
        let (folder, notes) = (TempDir::new().unwrap(), TempDir::new().unwrap());
        let (here, root) = (folder.path(), Some(notes.path()));
        let (terms, mut proofs) = example(here);
        // This process remembers its builds, and another test must not take this one for its own.
        proofs[0].theorem = "Token.published".into();
        let form = Form::read(here).unwrap();
        let store = Store::new(here);
        // Two rules with the same names have one block of them.
        let words = store.put(b"names", Codec::Raw).unwrap();
        let names: BTreeMap<_, _> = terms.keys().map(|label| (label.clone(), words.clone())).collect();
        let model = identity::model_cid(terms["own"].model());
        let named = Some(model.as_str());
        let (part, others) = part_in(here, &terms, &names, &proofs, &store, named).unwrap();
        let code = cid(&[0, 1], Codec::Raw);
        // Names, rules and models are in one row, and so are a proof and the code that it is about.
        let rows = part.rules.as_ref().unwrap();
        assert_eq!(rows.iter().map(|rule| &*rule.name).collect::<Vec<_>>(), ["own", "plain"]);
        assert_eq!(rows[0].rule, identity::property_id(&terms["own"]).unwrap());
        assert_eq!((&rows[0].model, &rows[0].names), (&model, &Some(words)));
        assert_eq!((part.proofs.len(), &part.proofs[0].proof), (1, &proofs[0].proof));
        assert_eq!((&part.proofs[0].contract, &part.proofs[0].code), (&proofs[0].digest, &Some(code.clone())));
        assert_eq!((part.whole, part.places.is_none(), others.len()), (false, true, 0));
        let whole = whole_in(&part, &store).unwrap();
        assert!(whole.document.block(&proofs[0].proof).is_some() && whole.document.block(&code).is_none());
        let key = store.put(&whole.raw().unwrap(), Codec::Dag).unwrap();
        let note = Note {
            document: key.clone(),
            model: Some(model.clone()),
            names: names.clone(),
            passed: steps(here, &[], &form).unwrap().into_iter().map(|step| step.digest).collect(),
            proofs: proofs.clone(),
            rules: entries(&terms).unwrap(),
            sources: sources(here, &[], &form).unwrap(),
            contracts: contracts(here, &form).unwrap(),
            ..Note::default()
        };
        let save = |note: &Note| {
            store.save(&note.json()).unwrap();
            remember(root, &note.json());
        };
        save(&note);
        let parcel = parcel_in(here, root).unwrap();
        assert_eq!(parcel.codes, [Code { contract: "token".into(), key: code.clone(), size: 2 }]);
        assert!(parcel.evidence);
        assert_eq!(parcel.summary, "the model, 2 rules, 1 file of names for show, 1 proof");
        assert_eq!((&parcel.part, &parcel.document), (&part, &key));
        assert!(parcel.others.is_empty() && parcel.foreign.is_empty());
        // The project has no other blocks but the code and its own document.
        let mut sent = parcel.blocks.clone();
        assert_eq!(sent.last(), Some(&proofs[0].proof));
        assert!(!sent.contains(&code));
        sent.extend([code.clone(), key]);
        sent.sort();
        let mut there: Vec<_> = fs::read_dir(here.join(".ethotype/blocks"))
            .unwrap()
            .map(|entry| entry.unwrap().file_name().into_string().unwrap())
            .collect();
        there.sort();
        assert_eq!(sent, there);
        // A theorem or a contract that has changed has to pass again, and what Ethotype writes does not count.
        let again =
            "The proofs in Token.lean about token have not passed since the last change. Run ethotype build again";
        for (name, text) in [("Token.lean", "import Plain -- other"), ("token.hex", "0002")] {
            let old = fs::read(here.join(name)).unwrap();
            fs::write(here.join(name), text).unwrap();
            assert_eq!(parcel_in(here, root).unwrap_err().text, again, "{name}");
            fs::write(here.join(name), old).unwrap();
        }
        generated::write(here, "Ethotype.Token", "-- generated").unwrap();
        assert_eq!(parcel_in(here, root).unwrap(), parcel);
        save(&Note { passed: BTreeSet::new(), ..note.clone() });
        assert_eq!(parcel_in(here, root).unwrap_err().text, again);
        // A block that is gone or damaged. The document is made of the proof, so then it takes a new build too.
        save(&note);
        let block = store.get(&proofs[0].proof, 4096).unwrap();
        for (key, data, why) in [
            (&code, vec![0, 1], format!("{code} is missing")),
            (&proofs[0].proof, block, "Project changed. Run ethotype build again".into()),
        ] {
            fs::write(store.path(key), "other").unwrap();
            let err = parcel_in(here, root).unwrap_err().text;
            assert!(err.contains(&why), "{err}");
            fs::write(store.path(key), data).unwrap();
            assert_eq!(parcel_in(here, root).unwrap(), parcel);
        }
        // What ethotype.toml says beside the rules is in the document, and the proofs of others are only named here.
        let text = fs::read_to_string(here.join("ethotype.toml")).unwrap();
        let (own, foreign) = (&rows[0].model, cid(b"foreign", Codec::Raw));
        let more = format!(
            "proofs = [\"{foreign}\"]\nindexers = [\"https://index.example.org\"]\n{text}\n[[places]]\n\
             chain = \"eip155:1\"\nfrom = 7\nmodel = \"{own}\"\n"
        );
        fs::write(here.join("ethotype.toml"), more).unwrap();
        assert_eq!(parcel_in(here, root).unwrap_err().text, "Project changed. Run ethotype build again");
        let (part, others) = part_in(here, &terms, &names, &proofs, &store, named).unwrap();
        assert_eq!((part.proofs.len(), others), (1, vec![foreign]));
        assert_eq!((part.places.unwrap()[0].from, part.indexers.unwrap().len()), (7, 1));
        // A table about a model that names none is about the model of this project, whatever its CID is by now.
        let text = fs::read_to_string(here.join("ethotype.toml")).unwrap();
        let table = "[[models]]\nname = \"own-evm\"\ngaps = \"It has no gas.\"\n";
        fs::write(here.join("ethotype.toml"), format!("{text}{table}")).unwrap();
        let (part, _) = part_in(here, &terms, &names, &proofs, &store, named).unwrap();
        let said = part.models.clone().unwrap();
        assert_eq!((said.len(), &said[0].model, &*said[0].name), (1, own, "own-evm"));
        assert_eq!(whole_in(&part, &store).unwrap().document.models, said);
        assert_eq!(catalog_in(here, &terms, &names, named).unwrap().0.models[own]["gaps"], "It has no gas.");
        // A published rule can be on the model of somebody else, also one whose name comes first.
        let other = Arc::new(Text::cut(b"another model\n").unwrap());
        let mut more = terms.clone();
        more.insert("a-first".into(), Rule::new(OWN, other.clone()));
        let described = |terms: &Terms, own| catalog_in(here, terms, &BTreeMap::new(), own).map(|(catalog, _)| catalog);
        assert_eq!(described(&more, named).unwrap().models.keys().collect::<Vec<_>>(), [own]);
        // Without a model of its own, or with one that no rule here is on, the table is about nothing.
        let lacks = "The table [[models]] for own-evm lacks model. It can only be left out in a project, where a rule \
                     uses the definitions of the project's own model";
        let unused = identity::model_cid(&Text::cut(b"a third model\n").unwrap());
        for own in [None, Some(unused.as_str())] {
            assert_eq!(described(&more, own).unwrap_err().text, lacks);
        }
        // The same model once more by its CID would be two words about one thing.
        fs::write(here.join("ethotype.toml"), format!("{text}{table}[[models]]\nmodel = \"{own}\"\nname = \"x\"\n"))
            .unwrap();
        let twice = part_in(here, &terms, &names, &proofs, &store, named).unwrap_err().text;
        assert_eq!(twice, "There are two tables [[models]] for the model of this project");
    }

    #[test]
    fn the_code_of_each_contract_with_a_proof_is_sent() {
        let folder = TempDir::new().unwrap();
        let here = folder.path();
        let (terms, proofs) = example(here);
        let store = Store::new(here);
        let more = "[contracts.twin]\ncode = \"twin.hex\"\nproofs = [\"Token.lean\"]\n\
                    [contracts.other]\ncode = \"other.hex\"\nproofs = [\"Token.lean\"]\n\
                    [contracts.idle]\ncode = \"idle.hex\"\n";
        let text = fs::read_to_string(here.join("ethotype.toml")).unwrap();
        fs::write(here.join("ethotype.toml"), text + more).unwrap();
        for (name, code) in [("twin.hex", "0x0001\n"), ("other.hex", "030405"), ("idle.hex", "06")] {
            fs::write(here.join(name), code).unwrap();
        }
        let form = Form::read(here).unwrap();
        let about = |contract: &str, bytes: &[u8]| {
            let header = Header { claim: Claim::Fail, library: None, evaluator: None, premises: vec![] };
            let block = models::deflate(format!("{}\n", header.line(&proofs[0].property, bytes)).as_bytes(), 6);
            let (proof, digest) = (store.put(&block, Codec::Raw).unwrap(), hex(&sha256(bytes)));
            Proved { contract: contract.into(), proof, digest, ..proofs[0].clone() }
        };
        let parcel = |proofs: Vec<Proved>| {
            let note = Note { rules: entries(&terms).unwrap(), proofs, ..Note::default() };
            Parcel::new(here, &form, &note, Part::default(), vec![], &|key, limit| store.get(key, limit))
        };
        let code = |contract: &str, bytes: &[u8]| Code {
            contract: contract.into(),
            key: cid(bytes, Codec::Raw),
            size: bytes.len(),
        };
        // Without a proof about it no code is sent, whatever ethotype.toml has.
        let rules = parcel(vec![]).unwrap();
        assert_eq!((&rules.codes, rules.evidence), (&vec![], false));
        // Two contracts with the same bytes name one block, and the proof is one too.
        let (twin, other) = (about("twin", &[0, 1]), about("other", &[3, 4, 5]));
        let one = parcel(vec![proofs[0].clone(), twin.clone()]).unwrap();
        assert_eq!((one.codes, one.evidence), (vec![code("token", &[0, 1]), code("twin", &[0, 1])], true));
        // Several proofs about one contract send its code once.
        let all = vec![other.clone(), other, proofs[0].clone(), twin];
        assert!(parcel(all.clone()).unwrap_err().text.contains(&format!("{} is missing", code("", &[3, 4, 5]).key)));
        store.put(&[3, 4, 5], Codec::Raw).unwrap();
        let whole = parcel(all).unwrap();
        let expected = [code("other", &[3, 4, 5]), code("token", &[0, 1]), code("twin", &[0, 1])];
        assert_eq!(whole.codes, expected);
        // Nobody finds the code among the blocks that are always sent, so it can be left out.
        assert!(!expected.iter().any(|code| whole.blocks.contains(&code.key)));
    }

    #[test]
    fn a_contract_gets_a_name_and_a_file_in_the_project() {
        let (folder, other) = (TempDir::new().unwrap(), TempDir::new().unwrap());
        let here = folder.path();
        let mut sheet = Sheet { text: "[properties]\n".into() };
        fs::create_dir(here.join("out")).unwrap();
        for (path, text) in [(here.join("a.hex"), "0x00\n"), (here.join("out/B.hex"), "01"), (here.join("x.txt"), "02")]
        {
            fs::write(path, text).unwrap();
        }
        assert_eq!(target(here, &mut sheet, "a.hex").unwrap(), "a");
        // The same contract by its name, by its file and by the whole path of it.
        let known = sheet.text.clone();
        for given in ["a", "./a.hex", "out/../a.hex", &here.join("a.hex").to_string_lossy()] {
            assert_eq!(target(here, &mut sheet, given).unwrap(), "a", "{given}");
        }
        assert_eq!(sheet.text, known);
        assert_eq!(target(here, &mut sheet, "out/B.hex").unwrap(), "b");
        assert!(sheet.text.ends_with("[contracts.a]\ncode = \"a.hex\"\n\n[contracts.b]\ncode = \"out/B.hex\"\n"));
        // A file from anywhere else is copied, and never over another contract.
        let far = other.path().join("MyToken.json.bin");
        fs::write(&far, "0x6001").unwrap();
        for _ in 0..2 {
            assert_eq!(target(here, &mut sheet, &far.to_string_lossy()).unwrap(), "my-token-json");
        }
        assert_eq!(fs::read_to_string(here.join("MyToken.json.hex")).unwrap(), "6001\n");
        fs::write(&far, "0x6002").unwrap();
        let err = target(here, &mut sheet, &far.to_string_lossy()).unwrap_err().text;
        assert!(err.starts_with("MyToken.json.hex in this project is another contract than "), "{err}");
        assert_eq!(target(here, &mut sheet, "x.txt").unwrap(), "x");
        assert!(here.join("x.hex").is_file());
        for (given, text) in [("c", "and c is neither"), ("out", "and out is neither"), ("ethotype.toml", "neither")] {
            assert!(target(here, &mut sheet, given).unwrap_err().text.contains(text), "{given}");
        }
        fs::write(here.join("bad.hex"), "0x0").unwrap();
        assert!(target(here, &mut sheet, "bad.hex").unwrap_err().text.contains("runtime hex"));
    }

    #[test]
    fn a_published_rule_gets_a_name_and_its_blocks() {
        let (folder, example_folder) = (TempDir::new().unwrap(), TempDir::new().unwrap());
        let here = folder.path();
        let (terms, _) = example(example_folder.path());
        let (own, plain) = (&terms["own"], &terms["plain"]);
        let mut sheet = Sheet { text: "[properties]\n".into() };
        let far = |rule: &Rule, label: &str| Choice::Published {
            rule: rule.clone(),
            names: (label == "own").then(|| b"names".to_vec()),
            label: label.into(),
            source: Some("example.org".into()),
        };
        assert_eq!(choose(here, &mut sheet, &far(plain, "plain"), &|_| {}).unwrap(), "plain");
        assert!(!sheet.text.contains("model"));
        assert_eq!(choose(here, &mut sheet, &far(own, "own"), &|_| {}).unwrap(), "own");
        let (key, model) = (identity::property_id(own).unwrap(), identity::model_cid(own.model()));
        assert!(sheet.text.starts_with(&format!("model = \"{model}\"\n\n[properties]\n")), "{}", sheet.text);
        // Its names come along. A build looks at them, and nothing else does.
        let names = cid(b"names", Codec::Raw);
        let line = format!("\nown = {{ cid = \"{key}\", source = \"example.org\", names = \"{names}\" }}\n");
        assert!(sheet.text.contains(&line), "{}", sheet.text);
        assert_eq!(Store::new(here).block(&names, 100).unwrap(), b"names");
        // The same rule under any name, and its blocks are there.
        let known = sheet.text.clone();
        assert_eq!(choose(here, &mut sheet, &far(own, "other"), &|_| {}).unwrap(), "own");
        assert_eq!(choose(here, &mut sheet, &Choice::Own("own".into()), &|_| {}).unwrap(), "own");
        assert_eq!(sheet.text, known);
        let store = Store::new(here);
        assert_eq!(property_dag::read(&|key, limit| store.get(key, limit), &key).unwrap(), *own);
        let other = Rule::plain(TERM.replace("True", "False"));
        let err = choose(here, &mut sheet, &far(&other, "plain"), &|_| {}).unwrap_err().text;
        assert!(err.contains("plain is something else in ethotype.toml") && err.contains("other-plain = "), "{err}");
        assert!(choose(here, &mut sheet, &Choice::Own("absent".into()), &|_| {}).is_err());
    }

    #[test]
    fn only_own_builds_count() {
        let folder = TempDir::new().unwrap();
        let root = Some(folder.path());
        // No other test uses these texts.
        let (ours, foreign) = ("{\"catalog\":\"ours\"}", "{\"catalog\":\"foreign\"}");
        assert!(!made_here(root, ours) && !made_here(None, ours));
        // Without a cache, a build counts in this process only.
        remember(None, ours);
        assert!(made_here(None, ours) && !made_here(root, foreign));
        // Another process left this note.
        fs::write(folder.path().join(hex(&sha256(foreign.as_bytes()))), "").unwrap();
        assert!(made_here(root, foreign) && !made_here(None, foreign));
    }

    #[test]
    fn projects_name_lean_files() {
        for (text, want) in [
            ("a = \"X.lean\"", true),
            ("a = { file = \"X.lean\" }", true),
            ("a = \"bafy\"", false),
            ("a = { cid = \"bafy\" }", false),
        ] {
            assert_eq!(text.parse::<toml::Table>().unwrap().values().any(catalog::own), want, "{text}");
        }
    }

    #[test]
    fn notes_of_proofs() {
        let steps = Steps { rule: 1, statement: 2, proof: 3, row: None };
        for (claim, steps) in [(Claim::Pass, steps), (Claim::If, Steps { row: Some(4), ..steps })] {
            assert_eq!(parse_checked(&checked_note(claim, steps)), Some((claim, steps)));
        }
        for bad in ["", "PASS", "PASS 1 2 3", "PASS 1 2 3 x", "UNKNOWN 1 2 3 -"] {
            assert_eq!(parse_checked(bad), None);
        }
        let proof =
            BuiltProof { file: "T.lean".into(), label: "a".into(), theorem: "T.a".into(), block: "bafk".into() };
        for library in [None, Some("bafy".to_string())] {
            let built = Built { library, proofs: vec![proof.clone()], problems: vec!["no \"sorry\"".into()] };
            assert_eq!(Built::parse(&built.json()), Some(built));
        }
        assert_eq!(Built::parse("{}"), None);
    }

    #[test]
    fn shares_of_a_limit() {
        for (number, text) in [(0, "0"), (999, "999"), (1000, "1,000"), (19_103_734, "19,103,734")] {
            assert_eq!(figure(number), text);
        }
        assert_eq!(of(1, 5_000_000, "steps"), "1 of 5,000,000 steps (1 %)");
        assert_eq!(of(5_000_000, 5_000_000, "steps"), "5,000,000 of 5,000,000 steps (100 %)");
    }
}
