//! The Lean tools of an author: from compiled modules to texts and tables, and from a text back to a module.
//!
//! They import the modules of a project, which can run code while they are imported. So nothing that they write is
//! trusted. The checker reads it again in a process of its own, which gets the blocks and nothing else.
use super::{Limit, Log, check, compiler, modules};
use crate::{
    composition::Claim,
    content::{hex, sha256},
    display,
    error::{Error, Result},
    inputs, invalid, json, limits,
    models::{Library, Rule, Text},
    sys::{self, Limits, TempDir},
};
use serde_json::{Value, json};
use std::{
    ffi::OsString,
    path::{Path, PathBuf},
    sync::Arc,
};

/// lean/EthotypeStated.lean says which commands it has.
pub(super) const PROGRAM: &[u8] =
    b"import EthotypeStated\nexample := keepImports%\nunsafe def main := Ethotype.Checker.Author.main\n";

/// What a rule or a proof rests on: a model, and libraries from the lowest one upwards.
#[derive(Debug, Clone, Default)]
pub struct Below {
    pub model: Arc<Text>,
    pub libraries: Vec<Arc<Library>>,
}

/// A rule for the tools: the name of its definition in the project, and its table.
pub struct Named<'a> {
    pub name: &'a str,
    pub rule: &'a Rule,
}

/// A module with theorems, and the one of them to publish if the author has named one.
pub struct Wanted {
    pub module: String,
    pub theorem: Option<String>,
}

/// What a theorem of the author says, as a table that lacks its first line.
#[derive(Debug, Clone)]
pub struct Stated {
    /// Its rule, by the place among those that were given.
    pub rule: usize,
    /// The module that has it.
    pub module: String,
    pub theorem: String,
    pub claim: Claim,
    /// How many libraries it needs, counted from the lowest one.
    pub level: usize,
    pub evaluator: Option<usize>,
    /// For each premise its rule, and the contracts that it is about.
    pub premises: Vec<(usize, Vec<usize>)>,
    pub rows: String,
}

/// What came of the theorems about one contract.
#[derive(Debug, Default)]
pub struct Read {
    /// The text of a library with everything that these proofs need above the layers below.
    pub library: Option<Vec<u8>>,
    pub proofs: Vec<Stated>,
    /// What cannot be published, and why.
    pub problems: Vec<String>,
}

/// The kernel's steps for a rule, its statement about a contract, a proof, and one row of values.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Steps {
    pub rule: u64,
    pub statement: u64,
    pub proof: u64,
    pub row: Option<u64>,
}

/// A private folder with the tools.
pub struct Bench {
    work: TempDir,
    checker: Option<PathBuf>,
    pub limit: Limit,
    places: usize,
}

impl Bench {
    pub fn new(log: &mut Log, limit: Limit) -> Result<Self> {
        let work = TempDir::new()?;
        let checker = modules::stage(work.path(), log, limit)?;
        modules::stage_tools(work.path(), log, limit)?;
        sys::create_new(&work.path().join("Author.lean"), PROGRAM)?;
        Ok(Self { work, checker, limit, places: 0 })
    }

    /// A folder that nothing else uses.
    fn place(&mut self) -> Result<PathBuf> {
        self.places += 1;
        let folder = self.work.path().join(format!("place-{}", self.places));
        std::fs::create_dir(&folder).map_err(|err| Error::file(&folder, err))?;
        Ok(folder)
    }

    fn file(&mut self, name: &str, data: &[u8]) -> Result<PathBuf> {
        let path = self.place()?.join(name);
        sys::create_new(&path, data)?;
        Ok(path)
    }

    /// Run the program on these layers. `more` are folders with the author's modules. An error has what the
    /// program said.
    fn run(&mut self, below: &Below, more: &[PathBuf], args: Vec<OsString>) -> Result<String> {
        let work = self.place()?;
        let mut said = Log::quiet();
        let checker = self.checker.as_deref();
        let (layers, _staged) =
            check::below(&work, checker, &below.model, &below.libraries, false, &mut said, self.limit)?;
        // Lean takes the first module of a name that it finds. So a project cannot replace a module of the tools.
        let mut folders = vec![self.work.path().to_path_buf(), work];
        folders.extend_from_slice(more);
        let mut command = compiler(&folders)?;
        command.current_dir(self.work.path());
        // A type with many constructors takes a deep stack to write.
        command.args(["-s", "262144", "--run", "Author.lean"]).args(layers).args(args);
        let mut said = Log::quiet();
        let (status, output) = said.run(&mut command, self.limit, Limits::default(), true)?;
        if status.success() {
            return String::from_utf8(output).map_err(|_| invalid!("Lean gave an unexpected answer"));
        }
        let text = said.text();
        Err(invalid!("{}", text.strip_prefix("uncaught exception: ").unwrap_or(&text)))
    }

    /// The text of what these modules define, and for a library also of what they prove. With it come the names
    /// that no text can have, such as tactics.
    pub fn export(
        &mut self,
        library: bool,
        below: &Below,
        rules: &[&Rule],
        modules: &[String],
        more: &[PathBuf],
    ) -> Result<(Text, Vec<String>)> {
        let mut args: Vec<OsString> = vec![];
        for rule in rules {
            args.extend(["--for".into(), self.file("rule.expr", rule)?.into()]);
        }
        let out = self.place()?.join("definitions.ndjson");
        args.extend([if library { "library" } else { "model" }.into(), out.clone().into()]);
        args.extend(modules.iter().map(OsString::from));
        let answer: Value = json::parse(self.run(below, more, args)?.trim().as_bytes())?;
        let text = read(&out, limits::TEXT, "The text of these definitions")?;
        let left = answer["left"].as_array().into_iter().flatten().filter_map(Value::as_str).map(String::from);
        Ok((Text::cut(&text)?, left.collect()))
    }

    /// Write the module `name` with everything that these texts declare, so that a file can import it. `below` is
    /// such a module that these texts rest on, in one of the folders `more`, with the layers that it was written
    /// from. Lean reads the texts on those, as a check does.
    pub fn module(
        &mut self,
        name: &str,
        library: bool,
        below: Option<(&str, &Below)>,
        texts: &[&Text],
        out: &Path,
        more: &[PathBuf],
    ) -> Result {
        let kind = if library { "library" } else { "model" };
        let nothing = Below::default();
        let (below, rests) = below.unwrap_or(("-", &nothing));
        let mut args: Vec<OsString> = ["text", below, name, kind].map(Into::into).to_vec();
        args.push(out.into());
        for text in texts {
            args.push(self.file("text.ndjson", &text.unpack()?)?.into());
        }
        self.run(rests, more, args).map(drop)
    }

    /// The table of the rule `name` in this compiled module.
    pub fn rule(
        &mut self,
        model: &Arc<Text>,
        module: &str,
        name: &str,
        inputs: &[String],
        more: &[PathBuf],
    ) -> Result<(Rule, Option<Vec<u8>>)> {
        let header = String::from_utf8_lossy(&inputs::header(inputs)?).into_owned();
        let place = self.place()?;
        let (out, names) = (place.join("rule.expr"), place.join("rule.names"));
        let mut args: Vec<OsString> = [module, name, &header].map(Into::into).to_vec();
        args.insert(0, "rule".into());
        args.extend([out.clone().into(), names.clone().into()]);
        let below = Below { model: model.clone(), libraries: vec![] };
        let used = self.run(&below, more, args)? == "MODEL\n";
        let table = read(&out, limits::RULE, "The table of this rule")?;
        let names = if names.is_file() { Some(read(&names, limits::TEXT, "The names in this rule")?) } else { None };
        Ok((if used { Rule::new(table, model.clone()) } else { Rule::plain(table) }, names))
    }

    /// An error if the project reads the rule in another way than its table.
    pub fn agrees(&mut self, model: &Arc<Text>, module: &str, name: &str, rule: &Rule, more: &[PathBuf]) -> Result {
        let table = self.file("rule.expr", rule)?;
        let below = Below { model: model.clone(), libraries: vec![] };
        self.run(&below, more, vec!["agrees".into(), module.into(), name.into(), table.into()]).map(drop)
    }

    /// Why a rule that Lean accepts in its project has no table on this model.
    pub fn missing(&mut self, model: &Arc<Text>, module: &str, name: &str, more: &[PathBuf]) -> Result<String> {
        let below = Below { model: model.clone(), libraries: vec![] };
        self.run(&below, more, vec!["missing".into(), module.into(), name.into()])
    }

    /// Read what these modules prove about a contract. With `library`, one more library gets what the proofs need.
    pub fn proofs(
        &mut self,
        below: &Below,
        rules: &[Named],
        code: &[u8],
        wanted: &[Wanted],
        library: bool,
        more: &[PathBuf],
    ) -> Result<Read> {
        let mut tables = vec![];
        for Named { name, rule } in rules {
            let plain = rule.model().parts().is_empty();
            tables.push(json!({"name": name, "table": self.file("rule.expr", rule)?, "plain": plain}));
        }
        let wanted: Vec<_> =
            wanted.iter().map(|Wanted { module, theorem }| json!({"module": module, "theorem": theorem})).collect();
        let place = self.place()?;
        let (text, out) = (place.join("library.ndjson"), place.join("answer.json"));
        let code = self.file("contract.hex", hex(code).as_bytes())?;
        let library = library.then_some(&text);
        let spec = json!({"code": code, "rules": tables, "wanted": wanted, "library": library});
        let spec = self.file("spec.json", spec.to_string().as_bytes())?;
        self.run(below, more, vec!["proofs".into(), spec.into(), out.clone().into()])?;
        // Each of them can have as many rows as the checker reads.
        let raw = read(&out, limits::TEXT, "What these proofs say")?;
        let answer = json::parse(&raw)?;
        let has = answer["library"].as_bool() == Some(true);
        let most = if below.libraries.is_empty() { limits::TEXT } else { limits::UPPER_TEXT };
        let library = has.then(|| read(&text, most, "The text of its library")).transpose()?;
        let items = |name: &str| answer[name].as_array().into_iter().flatten();
        let proofs = items("proofs").map(|item| stated(item).ok_or_else(|| invalid!("Lean gave an unexpected answer")));
        let problems = items("problems").filter_map(Value::as_str).map(String::from).collect();
        Ok(Read { library, proofs: proofs.collect::<Result<_>>()?, problems })
    }

    /// The steps of the uppermost layer, also if they are more than a check has. None if they are far more.
    pub fn cost(&mut self, below: &Below) -> Option<u64> {
        let answer = self.run(below, &[], vec!["cost".into()]).ok()?;
        answer.trim().strip_prefix("LAYERS ")?.split(' ').next_back()?.parse().ok()
    }

    /// Count the steps of a proof that a check has accepted, with its premises, and for these values.
    pub fn count(
        &mut self,
        below: &Below,
        rule: &Rule,
        code: &[u8],
        proof: &[u8],
        premises: &[Rule],
        values: &[String],
    ) -> Result<Steps> {
        let mut args: Vec<OsString> = vec!["count".into(), self.file("rule.expr", rule)?.into()];
        args.push(self.file("contract.hex", hex(code).as_bytes())?.into());
        args.push(hex(&sha256(code)).into());
        args.push(self.file("proof.proof", proof)?.into());
        for premise in premises {
            args.push(self.file("premise.expr", premise)?.into());
        }
        args.push("/".into());
        args.extend(values.iter().map(OsString::from));
        let answer = self.run(below, &[], args)?;
        let steps = || -> Option<Steps> {
            let found: Vec<_> = answer.trim().strip_prefix("STEPS ")?.split(' ').collect();
            let [rule, statement, proof, row] = found[..] else { return None };
            let row = if row == "-" { None } else { Some(row.parse().ok()?) };
            Some(Steps {
                rule: rule.parse().ok()?,
                statement: statement.parse().ok()?,
                proof: proof.parse().ok()?,
                row,
            })
        };
        steps().ok_or_else(|| invalid!("Lean gave an unexpected answer"))
    }
}

/// One of the proofs in the answer of the tools.
fn stated(value: &Value) -> Option<Stated> {
    let number = |value: &Value| value.as_u64().and_then(|number| usize::try_from(number).ok());
    let name = value["claim"].as_str()?;
    let premise = |item: &Value| {
        let places = item[1].as_array()?.iter().map(number).collect::<Option<_>>()?;
        Some((number(&item[0])?, places))
    };
    Some(Stated {
        rule: number(&value["rule"])?,
        module: value["module"].as_str()?.into(),
        theorem: value["theorem"].as_str()?.into(),
        claim: Claim::ALL.into_iter().find(|known| known.name() == name)?,
        level: number(&value["level"])?,
        evaluator: if value["evaluator"].is_null() { None } else { Some(number(&value["evaluator"])?) },
        premises: value["premises"].as_array()?.iter().map(premise).collect::<Option<_>>()?,
        rows: value["rows"].as_str()?.into(),
    })
}

fn read(path: &Path, limit: usize, what: &str) -> Result<Vec<u8>> {
    sys::read_limited(path, limit)?.ok_or_else(|| {
        let size = std::fs::metadata(path).map_or(0, |file| file.len());
        invalid!("{what} is too long. {}", display::above(size, limit as u64, "bytes"))
    })
}
