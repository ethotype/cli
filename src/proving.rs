//! Compile trusted developer sources into the same checked proof blocks used on IPFS.
use crate::{
    composition::{self, Header},
    content::{self, Codec, cid, hex, sha256},
    display,
    error::{Error, Kind, Result},
    identity, inputs, invalid, ipfs,
    lean::{self, runtime::read_runtime},
    limits,
    models::{self, Rule},
    need, property_dag, say,
    sys::{self, TempDir, progress},
};
use std::{
    ffi::OsStr,
    fs,
    os::unix::fs::PermissionsExt,
    path::{Path, PathBuf},
};

/// lean::prove. Tests use another one.
type Prover<'a> = &'a mut dyn FnMut(&Rule, &[u8], &Path, &[(usize, Rule)]) -> Result<Vec<u8>>;

/// The exact runtime bytes and one compressed, checked proof. using lists the number of a contract and a property
/// CID for each premise.
pub fn compile_proof(
    rule: &Rule,
    runtime: &Path,
    source: &Path,
    using: &[(usize, String)],
) -> Result<(Vec<u8>, Vec<u8>)> {
    compile(rule, runtime, source, using, &fetch, &mut lean::prove)
}

fn fetch(key: &str) -> Result<Rule> {
    property_dag::read(&ipfs::get, key)
}

fn compile(
    rule: &Rule,
    runtime: &Path,
    source: &Path,
    using: &[(usize, String)],
    fetch: &dyn Fn(&str) -> Result<Rule>,
    prover: Prover,
) -> Result<(Vec<u8>, Vec<u8>)> {
    need!(
        source.extension() == Some(OsStr::new("lean")) && source.is_file(),
        "--lean requires a trusted local Lean source file"
    );
    let source = source.canonicalize().map_err(|err| Error::file(source, err))?;
    let code = read_runtime(runtime)?;
    let (paths, _) = inputs::split(&inputs::names(rule)?);
    need!(using.len() <= limits::PREMISES, "Use --using INDEX:PROPERTY for at most {} premises", limits::PREMISES);
    let (mut components, mut expected) = (vec![], vec![]);
    for (index, key) in using {
        let term = fetch(key)?;
        expected.push((composition::bind(&paths, *index, &term)?, key.clone()));
        components.push((*index, term));
    }
    // The checker has accepted this proof in a process of its own, for all values of the rule.
    let raw = prover(rule, &code, &source, &components)?;
    need!(raw.len() <= limits::PROOF, "The proof exceeds 1 MiB");
    let header = Header::read(&raw, &code)?;
    need!(header.premises == expected, "Composition differs from the requested properties");
    if let Some(text) = answers(header.claim.name()) {
        progress(text);
    }
    Ok((code, models::deflate(&raw, 6)))
}

/// What wallets get from a proof with this claim, for a rule with values. Nothing about any other proof.
pub fn answers(claim: &str) -> Option<&'static str> {
    match claim {
        "IF" => Some(
            "This is a one-way proof. Wallets get PASS from it for the inputs that evaluate accepts, UNKNOWN for all \
             others, and never FAIL.",
        ),
        "IFF" => Some("This proof decides the rule for all inputs. Wallets get PASS or FAIL from it."),
        _ => None,
    }
}

/// A first proof that lets Lean compute the answer. The contract is a list with a term for each byte, which the proof
/// leaves folded, so that only the kernel walks through it.
fn starter(scalars: &[String], holds: bool) -> String {
    if scalars.is_empty() {
        return format!(
            "import Target

-- Lean computes the answer. Replace the last line if a rule needs more than that.
-- To prove that the rule does not hold, put ¬ before Target.property.
-- As long as you leave this file as it is, ethotype prove tries both.
theorem certificate : {}Target.property Target.runtime := by
  unfold Target.property
  decide +kernel
",
            if holds { "" } else { "¬ " },
        );
    }
    let args = (0..scalars.len()).map(|i| format!("x{i}")).collect::<Vec<_>>().join(" ");
    format!(
        "import Target

-- Inputs in order: {}
-- Replace this evaluator and its proof if the rule needs more than computation.
-- A proof of only evaluate {args} = true → Target.property Target.runtime {args} is accepted too.
-- From that one-way proof wallets get PASS or UNKNOWN, and never FAIL.
noncomputable def evaluate ({args} : Nat) : Bool :=
  @decide (Target.property Target.runtime {args}) (by unfold Target.property; infer_instance)

theorem certificate ({args} : Nat) :
    Target.property Target.runtime {args} ↔ evaluate {args} = true := by
  simp [evaluate]
",
        scalars.join(", "),
    )
}

/// A short name for files that belong to this rule.
fn label(reference: &str) -> &str {
    let name = reference.rsplit('/').next().unwrap_or(reference);
    if content::slug(name) && !content::valid(name, Codec::Dag) {
        return name;
    }
    let start = name.char_indices().rev().nth(7).map_or(0, |(start, _)| start);
    &name[start..]
}

/// The name of the first proof file. size-limit becomes SizeLimit.proof.lean.
fn starter_name(label: &str) -> String {
    let words = label.split('-').map(|word| {
        let mut chars = word.chars();
        chars
            .next()
            .map_or(String::new(), |first| first.to_uppercase().chain(chars.flat_map(char::to_lowercase)).collect())
    });
    words.collect::<String>() + ".proof.lean"
}

/// Whether this file is a proof from an earlier run, which a new one may replace.
fn ours(path: &Path) -> Result<bool> {
    if !sys::regular(path) {
        return Ok(false);
    }
    let block = fs::read(path).map_err(|err| Error::file(path, err))?;
    Ok(composition::unpack(&block).is_ok_and(|raw| raw.starts_with(b"pcc-proof-v1 ")))
}

/// Proofs in this directory for exactly this runtime. The checker decides whether they are valid.
pub fn saved(reference: &str, code: &[u8]) -> Vec<(PathBuf, Vec<u8>)> {
    search(Path::new("."), reference, code)
}

fn search(folder: &Path, reference: &str, code: &[u8]) -> Vec<(PathBuf, Vec<u8>)> {
    let label = label(reference);
    let mut found = vec![];
    for name in
        fs::read_dir(folder).into_iter().flatten().flatten().filter_map(|item| item.file_name().into_string().ok())
    {
        let parts: Vec<&str> = name.split('.').collect();
        // Any file without a rule in its name is a candidate too, after the others.
        let general = parts.len() < 3;
        if parts.len() < 2 || parts.last() != Some(&"pcc") || !general && parts[parts.len() - 2] != label {
            continue;
        }
        let path = folder.join(&name);
        if !sys::regular(&path) {
            continue;
        }
        let Ok(Some(block)) = sys::read_limited(&path, limits::BLOCK) else { continue };
        if composition::unpack(&block).and_then(|raw| Header::read(&raw, code)).is_ok() {
            found.push((general, PathBuf::from(name), block));
        }
    }
    found.sort();
    found.into_iter().take(4).map(|(_, path, block)| (path, block)).collect()
}

/// ethotype prove. Without a source, start with one that lets Lean compute the answer.
pub fn prove(
    prop: &str,
    rule: &Rule,
    runtime: &Path,
    source: Option<&Path>,
    out: Option<&Path>,
    reference: &str,
) -> Result {
    let request = Request { here: Path::new(""), prop, rule, runtime, source, out, reference };
    say!("{}", display::harmless(&request.answer(&mut lean::prove)?));
    Ok(())
}

struct Request<'a> {
    /// New files without a path belong here.
    here: &'a Path,
    prop: &'a str,
    rule: &'a Rule,
    runtime: &'a Path,
    source: Option<&'a Path>,
    out: Option<&'a Path>,
    reference: &'a str,
}

impl Request<'_> {
    /// Write the proof. Returns the text for the user.
    fn answer(&self, prover: Prover) -> Result<String> {
        let Self { here, prop, rule, runtime, out, reference, .. } = *self;
        let label = label(reference);
        let stem = runtime.file_stem().unwrap_or_default().to_string_lossy();
        let destination = out.map_or_else(|| here.join(format!("{stem}.{label}.pcc")), Path::to_path_buf);
        let shown = destination.display();
        let folder = parent(&destination);
        need!(folder.is_dir(), "Expected an existing output directory at {}", folder.display());
        need!(
            !sys::present(&destination) || out.is_none() && ours(&destination)?,
            "Refusing to overwrite {shown}. Choose another path with --out FILE"
        );
        need!(runtime.is_file(), "Expected runtime hex in a regular file at {}", runtime.display());
        need!(identity::property_id(rule)? == prop, "Property differs from the selected CID");
        let (paths, scalars) = inputs::split(&inputs::names(rule)?);
        lean::provable(rule)?;
        need!(paths.is_empty(), "Code inputs require ethotype publish proof with --using INDEX:PROPERTY ...");
        read_runtime(runtime)?;
        let (code, block) = self.compile(label, &scalars, prover)?;
        let work = TempDir::within(folder, "tmp")?;
        let staged = work.path().join("proof");
        sys::create_new(&staged, &block)?;
        fs::set_permissions(&staged, fs::Permissions::from_mode(0o644))?;
        fs::rename(&staged, &destination).map_err(|err| Error::file(&destination, err))?;
        let wallet: Vec<&str> = scalars.iter().filter_map(|name| name.strip_prefix("wallet:")).collect();
        let runtime = runtime.to_string_lossy();
        let target = if wallet.len() == scalars.len() { &runtime } else { "ADDRESS" };
        let mut hint = ["ethotype", "check", reference, target].map(String::from).to_vec();
        hint.extend(wallet.iter().flat_map(|name| ["--input".into(), format!("{name}=VALUE")]));
        // A check finds this proof by itself in the current directory.
        if folder.canonicalize()? != folder_or_dot(here).canonicalize()? {
            hint.extend(["--proof".into(), destination.to_string_lossy().into_owned()]);
        }
        Ok(format!(
            "CHECKED {shown} proof={} property={prop} runtime_sha256={}\nGet the verdict with\n{}",
            cid(&block, Codec::Raw),
            hex(&sha256(&code)),
            hint.iter().map(|word| quote(word)).collect::<Vec<_>>().join(" ")
        ))
    }

    fn compile(&self, label: &str, scalars: &[String], prover: Prover) -> Result<(Vec<u8>, Vec<u8>)> {
        let first = starter(scalars, true);
        let (source, untouched) = match self.source {
            Some(source) => (source.to_path_buf(), false),
            None => {
                let source = self.here.join(starter_name(label));
                if !source.exists() {
                    sys::create_new(&source, first.as_bytes())?;
                    progress(&format!(
                        "Created {}, a first proof that lets Lean compute the answer.",
                        source.display()
                    ));
                }
                need!(source.is_file(), "Expected a Lean proof in a regular file at {}", source.display());
                let same = fs::read(&source).map_err(|err| Error::file(&source, err))? == first.as_bytes();
                (source, scalars.is_empty() && same)
            }
        };
        let shown = source.display();
        need!(source.is_file(), "Expected a Lean proof in a regular file at {shown}");
        progress(&format!("Compiling and checking {shown}…"));
        let mut run = |source: &Path| compile(self.rule, self.runtime, source, &[], &fetch, prover);
        run(&source).or_else(|err| {
            if err.kind != Kind::Invalid {
                return Err(err);
            }
            let failed = invalid!("{err}\n\nThis proof is not enough. Edit {shown} and run the same command again.");
            if !untouched {
                return Err(failed);
            }
            // As long as nobody has changed the first proof, try the opposite claim too.
            let work = TempDir::new()?;
            let opposite = work.path().join(source.file_name().unwrap_or_default());
            sys::create_new(&opposite, starter(scalars, false).as_bytes())?;
            run(&opposite).map_err(|other| if other.kind == Kind::Invalid { failed } else { other })
        })
    }
}

fn folder_or_dot(path: &Path) -> &Path {
    if path.as_os_str().is_empty() { Path::new(".") } else { path }
}

fn parent(path: &Path) -> &Path {
    path.parent().map_or(path, folder_or_dot)
}

/// Quote one word for a shell, like shlex.quote() in Python.
pub fn quote(word: &str) -> String {
    let safe = |c: char| c.is_ascii_alphanumeric() || "_@%+=:,./-".contains(c);
    if !word.is_empty() && word.chars().all(safe) {
        word.into()
    } else {
        format!("'{}'", word.replace('\'', "'\"'\"'"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::composition::Claim;
    use std::cell::RefCell;

    const RULE: &str = "pcc-rule-v1\nc ByteArray\nc True\nl 0 1\n";

    /// A proof about the contract on the desk, with this in its rows.
    fn with(claim: Claim, note: &str) -> Vec<u8> {
        format!("{}\n{note}", Header::new(claim).line(&[0, 1])).into_bytes()
    }

    fn pass() -> Vec<u8> {
        with(Claim::Pass, "checked")
    }

    struct Desk {
        folder: TempDir,
        runtime: PathBuf,
    }

    impl Desk {
        fn new() -> Self {
            let folder = TempDir::new().unwrap();
            let runtime = folder.path().join("example runtime.hex");
            fs::write(&runtime, "0x0001\n").unwrap();
            Self { folder, runtime }
        }

        fn path(&self, name: &str) -> PathBuf {
            self.folder.path().join(name)
        }

        fn out(&self) -> PathBuf {
            self.path("example runtime.size-limit.pcc")
        }

        fn names(&self) -> Vec<String> {
            let mut names: Vec<_> = fs::read_dir(self.folder.path())
                .unwrap()
                .map(|item| item.unwrap().file_name().into_string().unwrap())
                .collect();
            names.sort();
            names
        }

        fn prove(&self, rule: &str, source: Option<&Path>, out: Option<&Path>, prover: Prover) -> Result<String> {
            let rule = Rule::plain(rule);
            let prop = identity::property_id(&rule)?;
            let request = Request {
                here: self.folder.path(),
                prop: &prop,
                rule: &rule,
                runtime: &self.runtime,
                source,
                out,
                reference: "size-limit",
            };
            request.answer(prover)
        }
    }

    fn table(path: &Path) -> Vec<u8> {
        composition::unpack(&fs::read(path).unwrap()).unwrap()
    }

    fn never(_: &Rule, _: &[u8], source: &Path, _: &[(usize, Rule)]) -> Result<Vec<u8>> {
        panic!("compiled {}", source.display())
    }

    #[test]
    fn first_proof_then_verdict_in_one_command() {
        let desk = Desk::new();
        let mut calls = 0;
        let mut prover = |rule: &Rule, code: &[u8], source: &Path, components: &[(usize, Rule)]| {
            calls += 1;
            assert_eq!((&rule[..], code, components.len()), (RULE.as_bytes(), &[0, 1][..], 0));
            assert_eq!(source, desk.path("SizeLimit.proof.lean").canonicalize().unwrap());
            Ok(pass())
        };
        let text = desk.prove(RULE, None, None, &mut prover).unwrap();
        assert_eq!(calls, 1);
        let starter = desk.path("SizeLimit.proof.lean");
        assert!(fs::read_to_string(&starter).unwrap().contains("theorem certificate : Target.property Target.runtime"));
        assert_eq!(table(&desk.out()), pass());
        assert_eq!(fs::metadata(desk.out()).unwrap().permissions().mode() & 0o777, 0o644);
        let block = fs::read(desk.out()).unwrap();
        let prop = identity::property_id(&Rule::plain(RULE)).unwrap();
        assert_eq!(
            text,
            format!(
                "CHECKED {} proof={} property={prop} runtime_sha256={}\nGet the verdict with\n\
                 ethotype check size-limit '{}'",
                desk.out().display(),
                cid(&block, Codec::Raw),
                hex(&sha256(&[0, 1])),
                desk.runtime.display()
            )
        );
        // Again, with a better proof. The author's file stays, and the result replaces the old one.
        fs::write(&starter, "better").unwrap();
        desk.prove(RULE, None, None, &mut |_, _, _, _| Ok(with(Claim::Pass, "better"))).unwrap();
        assert_eq!(fs::read(&starter).unwrap(), b"better");
        assert_eq!(table(&desk.out()), with(Claim::Pass, "better"));
        assert_eq!(desk.names().len(), 3);
    }

    #[test]
    fn an_untouched_starter_also_tries_the_opposite() {
        let desk = Desk::new();
        let tried = RefCell::new(vec![]);
        let mut prover = |_: &Rule, _: &[u8], source: &Path, _: &[(usize, Rule)]| {
            let text = fs::read_to_string(source).unwrap();
            tried.borrow_mut().push(text.clone());
            let opposite = text.split_once("theorem").unwrap().1.contains("¬ Target");
            if opposite { Ok(with(Claim::Fail, "")) } else { Err(invalid!("is false")) }
        };
        for _ in 0..2 {
            // The file stays as it was, so the next contract starts from there.
            desk.prove(RULE, None, None, &mut prover).unwrap();
            assert_eq!(table(&desk.out()), with(Claim::Fail, ""));
            assert_eq!(fs::read_to_string(desk.path("SizeLimit.proof.lean")).unwrap(), tried.borrow()[0]);
        }
        assert_eq!(tried.borrow().len(), 4);
        let err = desk.prove(RULE, None, None, &mut |_, _, _, _| Err(invalid!("stuck"))).unwrap_err();
        assert!(err.text.starts_with("stuck\n\nThis proof is not enough. Edit "), "{err}");
        assert!(err.text.ends_with("SizeLimit.proof.lean and run the same command again."), "{err}");
        // Never replace what the author wrote by a guess.
        fs::write(desk.path("SizeLimit.proof.lean"), "mine").unwrap();
        let mut calls = 0;
        let mut stuck = |_: &Rule, _: &[u8], _: &Path, _: &[(usize, Rule)]| {
            calls += 1;
            Err(invalid!("stuck"))
        };
        assert!(desk.prove(RULE, None, None, &mut stuck).is_err());
        assert_eq!(calls, 1);
        // A timeout says nothing about the claim.
        fs::remove_file(desk.path("SizeLimit.proof.lean")).unwrap();
        let mut calls = 0;
        let mut slow = |_: &Rule, _: &[u8], _: &Path, _: &[(usize, Rule)]| {
            calls += 1;
            Err(Error::new(Kind::Timeout, "slow"))
        };
        assert_eq!(desk.prove(RULE, None, None, &mut slow).unwrap_err().text, "slow");
        assert_eq!(calls, 1);
    }

    #[test]
    fn the_first_proof_leaves_the_contract_folded() {
        for (holds, not) in [(true, ""), (false, "¬ ")] {
            let text = starter(&[], holds);
            let end = "Target.property Target.runtime := by\n  unfold Target.property\n  decide +kernel\n";
            assert!(text.ends_with(&format!(": {not}{end}")), "{text}");
        }
        // With inputs, the proof brings an evaluator. Lean compiles none, because it could read the contract.
        let text = starter(&["wallet:owner".to_string()], true);
        assert!(text.contains("\nnoncomputable def evaluate (x0 : Nat) : Bool :=\n"), "{text}");
    }

    #[test]
    fn scalar_starter_and_chain_hint() {
        let desk = Desk::new();
        let rule = RULE.replace("rule-v1", "rule-v1 storage:0 wallet:owner");
        let (elsewhere, custom) = (TempDir::new().unwrap(), desk.path("custom.proof"));
        let text = desk.prove(&rule, None, Some(&custom), &mut |_, _, _, _| Ok(pass())).unwrap();
        let starter = fs::read_to_string(desk.path("SizeLimit.proof.lean")).unwrap();
        assert!(starter.contains("-- Inputs in order: storage:0, wallet:owner\n"));
        assert!(starter.contains("def evaluate (x0 x1 : Nat)"));
        assert!(starter.contains("evaluate x0 x1 = true → Target.property Target.runtime x0 x1 is accepted too.\n"));
        assert!(custom.is_file() && !desk.out().exists());
        assert!(text.ends_with("\nethotype check size-limit ADDRESS --input owner=VALUE"), "{text}");
        let custom = elsewhere.path().join("p.pcc");
        let text = desk.prove(&rule, None, Some(&custom), &mut |_, _, _, _| Ok(pass())).unwrap();
        assert!(text.ends_with(&format!(" --proof {}", custom.display())), "{text}");
    }

    #[test]
    fn what_wallets_get_from_a_proof_with_inputs() {
        let one_way = answers("IF").unwrap();
        assert!(one_way.starts_with("This is a one-way proof.") && one_way.ends_with("and never FAIL."), "{one_way}");
        assert!(answers("IFF").unwrap().ends_with("Wallets get PASS or FAIL from it."));
        assert_eq!(["PASS", "FAIL", ""].map(answers), [None; 3]);
    }

    #[test]
    fn no_overwrites_or_partial_results() {
        let desk = Desk::new();
        let source = desk.path("Proof.lean");
        fs::write(&source, "existing").unwrap();
        let absent = desk.path("absent");
        std::os::unix::fs::symlink(&absent, desk.out()).unwrap();
        let refused = |out: Option<&Path>| {
            let err = desk.prove(RULE, Some(&source), out, &mut never).unwrap_err();
            assert!(err.text.starts_with("Refusing to overwrite"), "{err}");
        };
        refused(None);
        assert!(!absent.exists());
        fs::remove_file(desk.out()).unwrap();
        fs::write(desk.out(), "something else").unwrap();
        refused(None);
        assert_eq!(fs::read(desk.out()).unwrap(), b"something else");
        fs::remove_file(desk.out()).unwrap();
        for bad in [Err(invalid!("rejected")), Ok(vec![]), Ok(b"garbage\n".to_vec()), Ok(vec![b'x'; limits::PROOF + 1])]
        {
            assert!(desk.prove(RULE, Some(&source), None, &mut |_, _, _, _| bad.clone()).is_err());
            assert!(!desk.out().exists());
        }
        let named = desk.path("named.pcc");
        desk.prove(RULE, Some(&source), Some(&named), &mut |_, _, _, _| Ok(pass())).unwrap();
        refused(Some(&named));
        assert_eq!(fs::read(&source).unwrap(), b"existing");
        assert_eq!(desk.names(), ["Proof.lean", "example runtime.hex", "named.pcc"]);
    }

    #[test]
    fn reject_invalid_requests_before_compiling() {
        let desk = Desk::new();
        let (absent, folder) = (desk.path("Absent.lean"), desk.path("missing/proof.pcc"));
        let refused = |rule: &str, source, out, text: &str| {
            let err = desk.prove(rule, source, out, &mut never).unwrap_err();
            assert!(err.text.contains(text), "{err}");
        };
        refused(RULE, Some(&absent), None, "Expected a Lean proof in a regular file");
        refused(RULE, None, Some(&folder), "Expected an existing output directory at ");
        refused(&RULE.replace("rule-v1", "rule-v1 code:0"), None, None, "--using INDEX:PROPERTY");
        let rule = Rule::plain(RULE);
        let other = Request {
            here: desk.folder.path(),
            prop: &identity::property_id(&Rule::plain(RULE.replace("True", "False"))).unwrap(),
            rule: &rule,
            runtime: &desk.runtime,
            source: None,
            out: None,
            reference: "size-limit",
        };
        assert_eq!(other.answer(&mut never).unwrap_err().text, "Property differs from the selected CID");
        fs::write(&desk.runtime, "0xxyz").unwrap();
        refused(RULE, None, None, "runtime hex");
        assert_eq!(desk.names(), ["example runtime.hex"]);
    }

    #[test]
    fn publication_binds_requested_premises() {
        let desk = Desk::new();
        let source = desk.path("Proof.lean");
        fs::write(&source, "").unwrap();
        let rule = Rule::plain(RULE);
        let key = identity::property_id(&rule).unwrap();
        let fetch = |wanted: &str| {
            assert_eq!(wanted, key);
            Ok(rule.clone())
        };
        let linked = |index: usize| {
            let header = Header { premises: vec![(vec![index], key.clone())], ..Header::new(Claim::Pass) };
            (header.line(&[0, 1]) + "\n").into_bytes()
        };
        let using = [(0, key.clone())];
        let run = |raw: Vec<u8>| {
            compile(&rule, &desk.runtime, &source, &using, &fetch, &mut |_, _, _, components| {
                assert_eq!(components, [(0, rule.clone())]);
                Ok(raw.clone())
            })
        };
        let (code, block) = run(linked(0)).unwrap();
        assert_eq!((code, composition::unpack(&block).unwrap()), (vec![0, 1], linked(0)));
        assert_eq!(run(linked(1)).unwrap_err().text, "Composition differs from the requested properties");
        let nine = vec![(0, key.clone()); 9];
        assert!(compile(&rule, &desk.runtime, &source, &nine, &fetch, &mut never).is_err());
        let text = desk.path("Proof.txt");
        fs::write(&text, "").unwrap();
        assert!(compile(&rule, &desk.runtime, &text, &[], &fetch, &mut never).unwrap_err().text.starts_with("--lean"));
    }

    #[test]
    fn saved_proofs_are_found_by_their_runtime() {
        let folder = TempDir::new().unwrap();
        let code = [0, 1];
        let write =
            |name: &str, raw: String| fs::write(folder.path().join(name), models::deflate(raw.as_bytes(), 6)).unwrap();
        let line = |code: &[u8]| Header::new(Claim::Pass).line(code);
        let good = |note: &str| format!("{}\nc {note}\n", line(&code));
        for name in
            ["b.size-limit.pcc", "a.pcc", "a.size-limit.pcc", "a.other.pcc", "a.size-limit.txt", "x.y.size-limit.pcc"]
        {
            write(name, good(name));
        }
        write("0.size-limit.pcc", line(&[0, 2]) + "\n");
        write("1.size-limit.pcc", "pcc-proof-v1 PASS".into());
        fs::write(folder.path().join("2.size-limit.pcc"), "garbage").unwrap();
        std::os::unix::fs::symlink("a.pcc", folder.path().join("3.size-limit.pcc")).unwrap();
        fs::create_dir(folder.path().join("4.size-limit.pcc")).unwrap();
        let names = |reference: &str| -> Vec<String> {
            search(folder.path(), reference, &code).into_iter().map(|(path, _)| path.display().to_string()).collect()
        };
        let all = ["a.size-limit.pcc", "b.size-limit.pcc", "x.y.size-limit.pcc", "a.pcc"];
        assert_eq!(names("size-limit"), all);
        assert_eq!(names("winterlock.app/size-limit"), all);
        assert_eq!(names("third"), ["a.pcc"]);
        write("c.size-limit.pcc", good("c"));
        assert_eq!(names("size-limit").len(), 4);
    }

    #[test]
    fn names_of_files() {
        let key = identity::property_id(&Rule::plain(RULE)).unwrap();
        for (reference, want) in [("a.b/size-limit", "size-limit"), ("x", "x"), (&key, &key[51..]), ("a/B_1", "B_1")] {
            assert_eq!(label(reference), want);
        }
        assert_eq!(starter_name("size-limit2-a"), "SizeLimit2A.proof.lean");
        assert_eq!(starter_name("6q4wfv6a"), "6q4wfv6a.proof.lean");
        for (word, want) in
            [("a/b-c_1.hex", "a/b-c_1.hex"), ("", "''"), ("a b", "'a b'"), ("é", "'é'"), ("it's", "'it'\"'\"'s'")]
        {
            assert_eq!(quote(word), want);
        }
    }
}
