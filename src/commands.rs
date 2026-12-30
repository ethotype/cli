//! One set of command descriptions, examples and options for Ethotype and ethotype(1).
use crate::{
    content::suggestion,
    display,
    error::{Error, Kind, Result},
    say,
};
use std::iter;

pub const USAGE_ERROR: i32 = 64;
pub const PURPOSE: &str = "Publish security properties and check smart contract bytecode with Lean.";
/// The help uses 70 columns, and at most 23 of them for names.
const WIDTH: usize = 70;
const COLUMN: usize = 23;

macro_rules! property {
    () => {
        "DOMAIN/NAME, CID/NAME, a property CID or a local name"
    };
}
macro_rules! exits {
    () => {
        "PASS 0 means proved. FAIL 1 means refuted. UNKNOWN 2 means no verdict. Usage errors exit 64."
    };
}
macro_rules! domain {
    () => {
        "With --domain, read what the domain publishes first, keep what this command says nothing about, and print the \
         one record that names the new document. You set the record yourself. "
    };
}
macro_rules! publisher {
    () => {
        "Publishing uses your own IPFS node. Start it and set IPFS_PATH to its repository."
    };
}

pub const TUTORIAL: &str = "Write a rule and prove it

This works offline once Lean is installed. Nothing is published.
The starter rule asks whether a contract is shorter than 512 bytes.
Here the whole contract is one STOP instruction.

  mkdir first-proof
  cd first-proof
  ethotype init
  echo 0x00 > stop.hex
  ethotype prove size-limit stop.hex
  ethotype check size-limit stop.hex

Expect CHECKED for the proof and PASS for the contract.

prove adds the contract to ethotype.toml and creates StopSizeLimit.lean,
a theorem that says SizeLimit Stop.code. It lets Lean compute the answer.
Rules that need more get a better proof from you. Edit the file and run
prove again, or ethotype build for all rules and proofs of the project.

Lean can run code while it compiles. Use only files that you trust.

To share the rule and evidence on IPFS, see ethotype help publish.";

#[derive(Clone, Copy, PartialEq)]
enum Takes {
    Nothing,
    One,
    /// One value each time. All of them count.
    Each,
    /// All values up to the next option.
    Several,
}

/// An option like --out or a positional argument like PROPERTY.
#[derive(Clone, Copy)]
struct Arg {
    name: &'static str,
    /// What the help shows for the value.
    value: &'static str,
    help: &'static str,
    takes: Takes,
    required: bool,
    /// Only one of these can be used at a time.
    exclusive: bool,
    hidden: bool,
}

const fn option(name: &'static str, value: &'static str, help: &'static str) -> Arg {
    Arg { name, value, help, takes: Takes::One, required: false, exclusive: false, hidden: false }
}

const fn flag(name: &'static str, help: &'static str) -> Arg {
    Arg { takes: Takes::Nothing, ..option(name, "", help) }
}

const fn place(name: &'static str, help: &'static str) -> Arg {
    option(name, name, help).required()
}

impl Arg {
    const fn required(self) -> Self {
        Self { required: true, ..self }
    }

    const fn exclusive(self) -> Self {
        Self { exclusive: true, ..self }
    }

    const fn optional(self) -> Self {
        Self { required: false, ..self }
    }

    const fn hidden(self) -> Self {
        Self { hidden: true, ..self }
    }

    const fn takes(self, takes: Takes) -> Self {
        Self { takes, ..self }
    }

    fn positional(&self) -> bool {
        !self.name.starts_with('-')
    }

    /// How the list of options shows it.
    fn header(&self) -> String {
        match (self.positional(), self.takes) {
            (true, _) => self.value.into(),
            (_, Takes::Nothing) => self.name.into(),
            (_, Takes::Several) => format!("{0} {1} [{1} ...]", self.name, self.value),
            _ => format!("{} {}", self.name, self.value),
        }
    }
}

pub struct Command {
    /// Without ethotype, for example publish catalog.
    pub name: &'static str,
    pub summary: &'static str,
    /// Everything after ethotype and the name, one entry per form.
    usage: &'static [&'static str],
    about: &'static str,
    /// A second paragraph with its own line breaks.
    more: &'static str,
    args: &'static [Arg],
    examples: &'static str,
    /// What a usage error calls the name of a nested command, if there are any.
    nested: &'static str,
}

/// ethotype itself. The introduction replaces its help page in almost all cases.
static ROOT: Command = Command {
    name: "",
    summary: "",
    usage: &["COMMAND [OPTIONS]"],
    about: "",
    more: "",
    args: &[],
    examples: "",
    nested: "cmd",
};

const PROPERTY: Arg = place("PROPERTY", property!());
const TRACKED: Arg = place("DOMAIN/NAME", "Published property name");
const DOMAIN: Arg = option("--domain", "DOMAIN", "Keep what else the domain publishes, and print its new record");
const FIRST: Arg = flag("--first", "Begin anew: the domain has no record, or one that names no document");
const ON: Arg = option("--on", "CID", "Start from this document and not from what the domain names, or from none");
const REVIEWED: Arg = option("--expect", "CID", "Require the reviewed property CID");

pub static COMMANDS: [Command; 15] = [
    Command {
        name: "setup",
        summary: "Install Lean now instead of at the first check",
        usage: &["[-h]"],
        about: "The first command that needs Lean does this by itself. Download the pinned Lean toolchain (about \
                700 MB), compile the Lean files of the checker and add the manual page. Safe to run again.",
        examples: "ethotype setup",
        ..EMPTY
    },
    Command {
        name: "list",
        summary: "Find published rules, fetched copies and local names",
        usage: &["[SOURCE | --all] [--json]"],
        about: "Outside a project, browse the rules that you have read about and your fetched copies offline. \
                Inside a project or fetched directory, list local names. \
                Supply a domain or the CID of a document to read its rules via HTTPS, or through your own IPFS node if \
                IPFS_PATH is set. A listing alone does not download the rules.",
        args: &[
            place("SOURCE", "DOMAIN or the CID of a document, to read its rules online").optional().exclusive(),
            flag("--all", "Show the offline overview anywhere").exclusive(),
            flag("--json", "Print the selected view as JSON"),
        ],
        examples: "ethotype list\nethotype list --all --json\nethotype list wallet.winterlock.app",
        ..EMPTY
    },
    Command {
        name: "show",
        summary: "Read a rule and its Lean definition",
        usage: &["[-h] [--print NAME] PROPERTY"],
        about: "Check and print the Lean expression, public inputs and property CID. \
                Domain names use the network. A built or fetched short name works offline. \
                A domain or the CID of a document alone lists its rules. Definitions is the CID of the \
                model of the rule. Model is what the publisher of the rule calls that model and says about it. \
                Every reader calls a model without definitions code-alone. A line that starts with Notice is \
                what a publisher says about this rule or its model. See ethotype help check.",
        args: &[
            PROPERTY,
            option("--print", "NAME", "Show this definition or type too, of the model or of Init and Std"),
        ],
        examples: "rule=wallet.winterlock.app/sole-exit-permission-48h\nethotype show \"$rule\"\n\
                   ethotype show \"$rule\" --print Exit.ExitWithin",
        ..EMPTY
    },
    Command {
        name: "id",
        summary: "Print a property content identifier (CID)",
        usage: &["[-h] PROPERTY"],
        about: "Print the property CID on stdout. A domain lookup reads the current rules. \
                Inside a project, use a short name to identify the local version.",
        args: &[PROPERTY],
        examples: "ethotype id wallet.winterlock.app/sole-exit-permission-48h\nethotype id sole-exit-permission-48h",
        ..EMPTY
    },
    Command {
        name: "fetch",
        summary: "Save a rule for offline use",
        usage: &["[-h]
                      [--out DIR | --raw | --definitions | --predicate]
                      PROPERTY"],
        about: "Create a new directory with statement.txt, ethotype.toml and checked rule data. \
                Contracts and proofs are separate. A raw block CID or an export flag selects \
                one block instead. Redirect stdout to save its bytes.",
        args: &[
            place("PROPERTY", concat!(property!(), ", or a raw block CID")),
            option("--out", "DIR", "Destination directory (default is the name or CID)").exclusive(),
            flag("--raw", "Exact block bytes").exclusive(),
            flag("--definitions", "Model definitions as NDJSON").exclusive(),
            flag("--predicate", "Portable expression table").exclusive(),
        ],
        examples: "ethotype fetch wallet.winterlock.app/sole-exit-permission-48h\ncd sole-exit-permission-48h\n\
                   ethotype show sole-exit-permission-48h\nethotype fetch --raw sole-exit-permission-48h > rule.cbor",
        ..EMPTY
    },
    Command {
        name: "check",
        summary: "Verify a property against contract bytecode",
        usage: &[
            "PROPERTY TARGET [OPTIONS] [--json]",
            "PROPERTY ADDRESS --also ADDRESS [OPTIONS]",
            "RULES TARGET [--input NAME=VALUE]...
                      [--accept-model CID]...",
        ],
        about: concat!(
            "Check a contract on Ethereum mainnet or a file with its runtime bytecode. Proofs in this directory \
             are tried first, then those that the publisher of the rule lists, then those of the other publishers \
             that you have read, and in the end the indexers that ethotype.eth names. Set ETHOTYPE_INDEXES to look \
             at domains, documents and indexers of your choice. Set \
             ETH_RPC_URL to read contracts from your own RPC endpoint or another chain, and ENS_RPC_URL to look up \
             names at your own. Rules that read storage need an address. \
             A proof holds in the model of its rule. The publisher of the rule and ethotype.eth can say that the rule, \
             its model or this program is wrong, and one of them has to say that the model describes the chain of an \
             address now. If not, PASS and FAIL become UNKNOWN with the reason. --accept-model lets the verdict stand \
             if that is about the model. Set ETHOTYPE_NOTICES to domains or CIDs of documents to ask them and no \
             others, or to none. ",
            exits!()
        ),
        more: "PROPERTY is DOMAIN/NAME, CID/NAME, a CID or a local name.\n\
               TARGET is an address or a runtime file. OPTIONS are --input, --proof\n\
               and --accept-model. RULES is DOMAIN, CID or --local.",
        args: &[
            place("inputs", "").optional().takes(Takes::Several).hidden(),
            flag("--local", "Check all rules in ethotype.toml").exclusive(),
            option("--proof", "CID_OR_FILE", "Use only this proof, for one property. A file has the proof block"),
            flag("--json", "Write one JSON verdict to stdout for one property and one target"),
            option("--input", "NAME=VALUE", "Public input in decimal or 0x hex. Repeat for distinct names")
                .takes(Takes::Each),
            option("--also", "ADDRESS", "Repeat for matching deployments, up to 100 addresses in total")
                .takes(Takes::Each),
            option("--accept-model", "CID", "Let verdicts on this model stand, whatever is said against it")
                .takes(Takes::Each),
        ],
        examples: "ethotype check size-limit runtime.hex\n\
                   exit_rule=wallet.winterlock.app/sole-exit-permission-48h\nethotype check \"$exit_rule\" wallet.hex --json\n\
                   rule=wallet.winterlock.app/expected-safe-implementation\n\
                   ethotype check \"$rule\" \"$address\" --input implementation=\"$expected\"",
        ..EMPTY
    },
    Command {
        name: "init",
        summary: "Create a project, for a rule of your own or a published one",
        usage: &["[-h] [RULE]"],
        about: "In a new directory, create ethotype.toml and SizeLimit.lean. Edit the rule, then run ethotype prove. \
                With RULE, create a project for proofs about a published rule. It gets the rule, the model that \
                the rule is about, and the library that other proofs of the rule share if its \
                publisher lists one. Theorems can import the library, and proofs that name it stay small.",
        args: &[place("RULE", "Published rule as DOMAIN/NAME, CID/NAME or property CID").optional()],
        examples: "ethotype init\nethotype init wallet.winterlock.app/sole-exit-permission-48h",
        ..EMPTY
    },
    Command {
        name: "build",
        summary: "Compile local rules and proofs, and check them",
        usage: &["[-h]"],
        about: "Read ethotype.toml and compile its trusted Lean sources offline: the rules in [properties], and the \
                theorems about each contract in [contracts.NAME]. Print every rule as its CID has it, and check \
                every proof as a wallet does, from the blocks that would be published. They go to .ethotype, where \
                ethotype check finds them. Show how much of each limit is used, and print the CID of the document that says all of this. A project \
                with a lakefile is built by Lake. Nothing is published. Only compile code you trust.",
        more: "model lists the Lean modules with the definitions that rules can name, library\n\
               those with lemmas for all contracts. Either can be a published CID instead.\n\n  \
               model = [\"Opcodes\"]\n\n  \
               [properties]\n  size-limit = \"SizeLimit.lean\"\n  \
               quiet-transfer = { cid = \"bafy...\", source = \"example.org\" }\n\n  \
               [contracts.token]\n  code = \"token.hex\"\n  proofs = [\"Token.lean\"]\n\n\
               Token.lean can import Ethotype.Token, which has Token.code, and\n\
               Ethotype.QuietTransfer, which has the published rule.",
        examples: "ethotype init\nethotype build\nethotype list\nethotype id size-limit",
        ..EMPTY
    },
    Command {
        name: "prove",
        summary: "Prove or refute a rule for your contract",
        usage: &["[-h] PROPERTY RUNTIME"],
        about: "Prove a rule for a contract with a theorem in this project, and check the proof as a wallet does. The \
                rule is one of ethotype.toml or a published one, which is added to it, and so is the contract. If no \
                file has a theorem about the two, create one that lets Lean compute the answer. For size-limit and \
                runtime.hex that is RuntimeSizeLimit.lean. Edit it if a rule needs more. CHECKED means the proof is \
                valid, also if it refutes the rule. Nothing is published. Lean can run code. Use only files that you \
                trust.",
        args: &[PROPERTY, place("RUNTIME", "File with deployed runtime hex, or a contract of ethotype.toml")],
        examples: "ethotype prove size-limit runtime.hex\n\
                   ethotype check size-limit runtime.hex\n\
                   ethotype prove lending.winterlock.app/quiet-transfer token.hex",
        ..EMPTY
    },
    Command {
        name: "env",
        summary: "Run Lean with the modules of this project",
        usage: &["[-h] {lean} FILE.lean"],
        about: "Run one trusted local Lean file offline with the pinned toolchain. It can import the files of this \
                project, its model and its contracts, once you have built the project. Lean code can have side \
                effects.",
        args: &[Arg { value: "{lean}", ..place("tool", "") }, place("FILE.lean", "Trusted local source")],
        examples: "ethotype env lean SizeLimit.lean",
        ..EMPTY
    },
    Command {
        name: "add",
        summary: "Pin a published rule in ethotype.toml",
        usage: &["[-h] [--expect CID] DOMAIN/NAME"],
        about: "Resolve DOMAIN/NAME online, check the rule and save its CID and update source. \
                Only the reference is saved. Use ethotype fetch for an offline copy. CID/NAME works too, but \
                then neither updates nor later notices of the publisher reach you.",
        args: &[TRACKED, REVIEWED],
        examples: "ethotype add wallet.winterlock.app/sole-exit-permission-48h\nethotype show sole-exit-permission-48h",
        ..EMPTY
    },
    Command {
        name: "outdated",
        summary: "Compare saved choices with what is published now",
        usage: &["[-h]"],
        about: "Read tracked domains online and print changes or removals. An empty result means \
                no tracked choice changed. Leaves ethotype.toml unchanged.",
        examples: "ethotype list\nethotype outdated",
        ..EMPTY
    },
    Command {
        name: "update",
        summary: "Adopt a reviewed property CID",
        usage: &["[-h] --expect CID DOMAIN/NAME"],
        about: "Review the new rule and its CID first. Replace a tracked choice in ethotype.toml \
                only if the domain still publishes that CID. Removed rules stay pinned.",
        args: &[TRACKED, REVIEWED.required()],
        examples: "ethotype outdated\nrule=wallet.winterlock.app/sole-exit-permission-48h\nethotype show \"$rule\"\n\
                   # Set reviewed_cid to the property CID you just reviewed.\n\
                   ethotype update \"$rule\" --expect \"$reviewed_cid\"",
        ..EMPTY
    },
    Command {
        name: "publish",
        summary: "Publish a project or a list of published rules to IPFS",
        usage: &[
            "[--expect CID] [--without-code]
                         [--domain DOMAIN [--first]] [--on CID]",
            "--to ADDRESS [--without-code]",
            "catalog [FILE] [--domain DOMAIN [--first]] [--on CID]",
        ],
        about: concat!(
            "With no subcommand, pin all that the last ethotype build has checked: the rules, the model, the \
             libraries, the proofs, and one document that lists them. The runtime code of each contract with a proof \
             goes along, so that a reader can check the proof without an address. --without-code leaves it out for \
             contracts that are not released yet, but the libraries and proofs can contain it all the same. \
             The CID of the document goes to stdout, and whoever has it finds the rules and the proofs. Nothing is \
             compiled. If something has changed since the build or has not passed, nothing is sent. Published data \
             may be publicly retrievable, and nobody can take it back. ",
            domain!(),
            "The rules of the project stand beside those of your other projects. A rule that takes the place of an \
             earlier one under the same name leaves a note that leads from the old one to the new one. ",
            publisher!(),
            " Without a domain and a node, --to hands the proofs to an indexer. It lists proofs of rules that others \
             have published, so that a check finds them. It also learns which domains the rules were saved from."
        ),
        more: concat!(
            "In ethotype.toml, a project can say more for its document:\n",
            "\n",
            "  proofs = [\"bafk...\"]        # what others have proved\n",
            "\n",
            "  [[replaced]]\n",
            "  old = \"bafy...\"             # a rule or a model\n",
            "  by = \"bafy...\"              # a newer one, optional if it is wrong\n",
            "  kind = \"wrong\"              # or outdated, or withdrawn to take it back\n",
            "  reason = \"It ignores fees.\"\n",
            "\n",
            "  [[places]]                  # which model describes a chain\n",
            "  chain = \"eip155:1\"\n",
            "  from = 1767747671           # Unix time\n",
            "  fork = \"0x07c9462e\"         # its ID from eth_config, optional\n",
            "  model = \"bafy...\"           # leave it out if nobody has described the fork\n",
            "\n",
            "  [[models]]                  # what a model is called\n",
            "  name = \"evm-osaka\"\n",
            "  summary = \"Osaka's EVM.\"    # what it describes, optional\n",
            "  gaps = \"No precompiles.\"    # what it leaves out, optional\n",
            "  details = \"More of it.\"     # optional\n",
            "  model = \"bafy...\"           # leave it out for the model of this project\n",
            "\n",
            "With such a document, a check answers UNKNOWN for a wrong rule, for a wrong\n",
            "model, and on a chain that no list says the model describes. What a model is\n",
            "called changes no verdict. ethotype show prints it with each rule of yours.",
        ),
        args: &[
            DOMAIN,
            FIRST,
            ON,
            option("--expect", "CID", "Require the reviewed document that ethotype build has printed"),
            option("--to", "ADDRESS", "Send the proofs to this indexer, like https://index.example.org"),
            flag("--without-code", "Leave out the runtime code. Libraries and proofs can contain it all the same"),
        ],
        examples: "ethotype build\nethotype publish --domain example.org\nethotype help publish catalog",
        nested: "kind",
    },
    Command {
        name: "publish catalog",
        summary: "Publish a list of rules, proofs or notices",
        usage: &["[-h] [--domain DOMAIN [--first]] [--on CID]
                                 [FILE]"],
        about: concat!(
            "For a collection of what others have published, or for notices alone. Read a TOML file with rules, \
             fetch and check them, pin them with one document on IPFS and print its CID. It needs no project and no \
             build. The file can also have proofs, [[replaced]], [[places]], [[models]] and indexers, see ethotype \
             help publish. Its rules, its places and its models are the whole list, so what is no longer in the \
             file is gone. A table of [[models]] here names its model by CID. A row of \
             [[replaced]] stays until you write it with the kind withdrawn. ",
            domain!(),
            publisher!()
        ),
        args: &[place("FILE", "TOML file (default ethotype.toml)").optional(), DOMAIN, FIRST, ON],
        examples: "ethotype publish catalog choices.toml --domain example.org",
        ..EMPTY
    },
];

/// The empty fields of most commands.
const EMPTY: Command =
    Command { name: "", summary: "", usage: &[], about: "", more: "", args: &[], examples: "", nested: "" };

/// Checked arguments. Options keep their dashes in the names.
pub struct Args {
    pub command: &'static Command,
    values: Vec<(&'static str, String)>,
    /// Options in front of a nested command.
    pub outer: Vec<(&'static str, String)>,
}

impl Args {
    pub fn all(&self, name: &str) -> Vec<String> {
        self.values.iter().filter(|(known, _)| *known == name).map(|(_, value)| value.clone()).collect()
    }

    pub fn get(&self, name: &str) -> Option<&str> {
        self.values.iter().find(|(known, _)| *known == name).map(|(_, value)| value.as_str())
    }

    pub fn has(&self, name: &str) -> bool {
        self.get(name).is_some()
    }

    /// The command line as a shell reads it, the options last.
    pub fn line(&self) -> String {
        let mut line = self.command.program();
        for positional in [true, false] {
            for (name, value) in self.values.iter().filter(|(name, _)| name.starts_with('-') != positional) {
                let flag = self.command.args.iter().any(|arg| arg.name == *name && arg.takes == Takes::Nothing);
                line += &if positional { String::new() } else { format!(" {name}") };
                line += &if flag { String::new() } else { format!(" {}", display::shell(value)) };
            }
        }
        line
    }

    /// The value of an argument that the parser requires.
    pub fn need(&self, name: &str) -> Result<&str> {
        self.get(name).ok_or_else(|| self.command.error(&format!("the following arguments are required: {name}")))
    }
}

impl Command {
    /// ethotype and the name.
    fn program(&self) -> String {
        format!("ethotype {}", self.name).trim_end().into()
    }

    fn usage(&self) -> String {
        let forms: Vec<_> = self.usage.iter().map(|form| format!("{} {form}", self.program())).collect();
        format!("usage: {}", forms.join("\n       "))
    }

    /// Wrong usage of this command. Nothing was checked, so this is no verdict.
    pub fn error(&self, text: &str) -> Error {
        let program = self.program();
        Error::new(Kind::Usage, format!("{}\n{program}: {text}\nTry {program} --help", self.usage()))
    }

    /// The nested commands with their short names.
    fn children(&'static self) -> impl Iterator<Item = (&'static str, &'static Command)> {
        COMMANDS.iter().filter_map(|command| match command.name.split_once(' ') {
            Some((parent, name)) => (parent == self.name).then_some((name, command)),
            None => self.name.is_empty().then_some((command.name, command)),
        })
    }

    /// ethotype help COMMAND
    pub fn page(&'static self) -> String {
        let shown = |positional| self.args.iter().filter(move |arg| !arg.hidden && arg.positional() == positional);
        let names: Vec<_> = self.children().map(|(name, _)| name).collect();
        let choices = if names.is_empty() { String::new() } else { format!("{{{}}}", names.join(",")) };
        let headers = shown(true).chain(shown(false)).map(Arg::header);
        let longest = headers.chain(["-h, --help".into(), choices.clone()]).map(|header| header.len()).max();
        let column = COLUMN.min(longest.unwrap_or(0) + 4);
        let list = |args: &mut dyn Iterator<Item = &Arg>| -> String {
            args.map(|arg| item(2, &arg.header(), arg.help, column)).collect()
        };
        let nested = iter::once(item(2, &choices, "", column))
            .chain(self.children().map(|(name, command)| item(4, name, command.summary, column)))
            .collect::<String>();
        let help = item(2, "-h, --help", "show this help message and exit", column);
        let mut sections = vec![self.usage(), wrap(self.about, WIDTH - 1).join("\n"), self.more.into()];
        let mut section = |title: &str, body: String| {
            if !body.is_empty() {
                sections.push(format!("{title}\n{}", body.trim_end()));
            }
        };
        section("positional arguments:", if self.name.is_empty() { nested.clone() } else { list(&mut shown(true)) });
        section("options:", help + &list(&mut shown(false)));
        if !self.name.is_empty() && !names.is_empty() {
            section("Without a project:", nested);
        }
        section("Examples", self.examples.lines().map(|line| format!("  {line}\n")).collect());
        sections.retain(|section| !section.is_empty());
        sections.join("\n\n") + "\n"
    }

    fn option(&self, text: &str) -> Option<(&Arg, Option<String>)> {
        let (name, given) = match text.split_once('=') {
            Some((name, value)) => (name, Some(value.into())),
            None => (text, None),
        };
        self.args.iter().find(|arg| !arg.positional() && arg.name == name).map(|arg| (arg, given))
    }

    /// Whether this cannot be a value.
    fn dashed(&self, text: &str) -> bool {
        text == "--" || text.starts_with("-h") || self.option(text).is_some() || unknown_option(text)
    }

    /// Read what follows the name of this command. None if the user asked for help. extra receives what nobody expects.
    fn read(&'static self, argv: &[String], extra: &mut Vec<String>) -> Result<Option<Args>> {
        let mut found = Args { command: self, values: vec![], outer: vec![] };
        let mut places = self.args.iter().filter(|arg| arg.positional()).peekable();
        let mut rest = argv;
        let mut options = true; // Until a -- ends them.
        while let [text, tail @ ..] = rest {
            rest = tail;
            if options && text == "--" {
                // In front of a nested command it is no separator. Never publish because of a stray one.
                match (self.nested, rest) {
                    ("", _) => options = false,
                    (_, []) => extra.push(text.clone()),
                    _ => return Err(self.unexpected(self.nested, text, self.children().map(|(name, _)| name))),
                }
            } else if options && (text.starts_with("-h") || text.split('=').next() == Some("--help")) {
                if let Some((_, given)) = text.split_once('=').filter(|(name, _)| ["-h", "--help"].contains(name)) {
                    return Err(self.error(&format!("argument -h/--help: ignored explicit argument '{given}'")));
                }
                crate::sys::out(&self.page())?;
                return Ok(None);
            } else if let Some((arg, given)) = self.option(text).filter(|_| options) {
                let following = rest.iter().take_while(|text| !self.dashed(text)).count();
                let count = match (arg.takes, &given) {
                    (Takes::Nothing, Some(given)) => {
                        return Err(self.error(&format!("argument {}: ignored explicit argument '{given}'", arg.name)));
                    }
                    (Takes::Nothing, None) | (_, Some(_)) => 0,
                    (Takes::Several, None) => following,
                    (_, None) => following.min(1),
                };
                if arg.takes != Takes::Nothing && given.is_none() && count == 0 {
                    let count = if arg.takes == Takes::Several { "at least one argument" } else { "one argument" };
                    return Err(self.error(&format!("argument {}: expected {count}", arg.name)));
                }
                let (taken, tail) = rest.split_at(count);
                rest = tail;
                let values = match given {
                    Some(given) => vec![given],
                    None if count == 0 => vec![String::new()],
                    None => taken.to_vec(),
                };
                if arg.takes != Takes::Each {
                    found.values.retain(|(name, _)| *name != arg.name); // The last one counts.
                }
                self.add(&mut found, arg, values)?;
            } else if options && unknown_option(text) {
                extra.push(text.clone());
            } else if !self.nested.is_empty() {
                let Some((_, command)) = self.children().find(|(name, _)| name == text) else {
                    return Err(self.unexpected(self.nested, text, self.children().map(|(name, _)| name)));
                };
                let inner = command.read(rest, extra)?;
                return Ok(inner.map(|mut args| {
                    args.outer.append(&mut found.values);
                    args
                }));
            } else if let Some(arg) = places.next_if(|arg| arg.takes != Takes::Several).or(places.peek().copied()) {
                let choice = arg.value.trim_matches(['{', '}']);
                if arg.value != choice && text != choice {
                    return Err(self.unexpected(arg.name, text, [choice].into_iter()));
                }
                self.add(&mut found, arg, vec![text.clone()])?;
            } else {
                extra.push(text.clone());
            }
        }
        let missing = self.args.iter().filter(|arg| arg.required && !found.has(arg.name)).map(|arg| arg.name);
        let missing: Vec<_> = missing.chain((self.name.is_empty()).then_some(self.nested)).collect();
        if !missing.is_empty() {
            return Err(self.error(&format!("the following arguments are required: {}", missing.join(", "))));
        }
        Ok(Some(found))
    }

    fn unexpected(&self, name: &str, text: &str, known: impl Iterator<Item = &'static str>) -> Error {
        let known: Vec<_> = known.map(|name| format!("'{name}'")).collect();
        self.error(&format!("argument {name}: invalid choice: '{text}' (choose from {})", known.join(", ")))
    }

    fn add(&self, found: &mut Args, arg: &Arg, values: Vec<String>) -> Result {
        let other = self.args.iter().find(|other| other.exclusive && other.name != arg.name && found.has(other.name));
        if let Some(other) = other.filter(|_| arg.exclusive) {
            return Err(self.error(&format!("argument {}: not allowed with argument {}", arg.name, other.name)));
        }
        found.values.extend(values.into_iter().map(|value| (arg.name, value)));
        Ok(())
    }
}

/// Negative numbers and texts with a space are values, everything else with a dash looks like an option.
fn unknown_option(text: &str) -> bool {
    let digits = |part: &str| part.bytes().all(|c| c.is_ascii_digit());
    let number = |rest: &str| match rest.split_once('.') {
        Some((whole, part)) => digits(whole) && !part.is_empty() && digits(part),
        None => digits(rest),
    };
    text.strip_prefix('-').is_some_and(|rest| !rest.is_empty() && !rest.contains(' ') && !number(rest))
}

/// Break lines like Python's textwrap, also after a hyphen between two letters on each side.
fn wrap(text: &str, width: usize) -> Vec<String> {
    let mut lines: Vec<String> = vec![];
    for word in text.split_whitespace() {
        let letters = |part: &[u8]| part.len() == 2 && part.iter().all(u8::is_ascii_alphabetic);
        let bytes = word.as_bytes();
        let breaks = (2..bytes.len().saturating_sub(2))
            .filter(|&i| bytes[i] == b'-' && letters(&bytes[i - 2..i]) && letters(&bytes[i + 1..i + 3]))
            .map(|i| i + 1);
        let mut start = 0;
        for end in breaks.chain([word.len()]) {
            let space = if start == 0 { " " } else { "" };
            match lines.last_mut() {
                Some(line) if line.len() + space.len() + end - start <= width => {
                    line.push_str(space);
                    line.push_str(&word[start..end]);
                }
                _ => lines.push(word[start..end].into()),
            }
            start = end;
        }
    }
    lines
}

/// One entry in a list of arguments. A long name gets its own line.
fn item(indent: usize, header: &str, help: &str, column: usize) -> String {
    let head = format!("{:indent$}{header}", "");
    let gap = format!("\n{:column$}", "");
    let lines = wrap(help, WIDTH - column).join(&gap);
    match head.len() + 2 {
        _ if help.is_empty() => format!("{head}\n"),
        width if width <= column => format!("{head:column$}{lines}\n"),
        _ => format!("{head}{gap}{lines}\n"),
    }
}

/// The command with this full name. Only for names in the table.
pub fn find(name: &str) -> &'static Command {
    COMMANDS.iter().find(|command| command.name == name).unwrap_or(&ROOT)
}

pub fn introduction() -> String {
    let commands: String =
        ROOT.children().map(|(name, command)| format!("  {name:<10} {}\n", command.summary)).collect();
    format!(
        "Ethotype  ·  Proof-carrying contracts\n{PURPOSE}\n\nUsage  ethotype COMMAND [OPTIONS]\n\
         New here? Try ethotype list wallet.winterlock.app or ethotype help tutorial.\n\n{commands}\n\
         Try ethotype help COMMAND for examples or man ethotype for details."
    )
}

/// The arguments of a command to run. None if this already answered, for example with help.
pub fn parse(argv: &[String]) -> Result<Option<Args>> {
    let words: Vec<&str> = argv.iter().map(String::as_str).collect();
    match words[..] {
        ["--version"] => say!("{}", display::version()),
        [] | ["-h" | "--help" | "help"] | ["help", "-h" | "--help"] => say!("{}", introduction()),
        ["help", "tutorial"] => say!("{TUTORIAL}"),
        ["help", ref topic @ ..] => {
            let name = topic.join(" ");
            let Some(command) = COMMANDS.iter().find(|command| command.name == name) else {
                let topics = iter::once("tutorial").chain(COMMANDS.iter().map(|command| command.name));
                let hint = suggestion(&name, topics);
                return Err(
                    ROOT.error(&format!("Unknown help topic {name}.{hint} Run ethotype help to list commands."))
                );
            };
            crate::sys::out(&command.page())?;
        }
        [name, ..] if !name.starts_with('-') && !ROOT.children().any(|(known, _)| known == name) => {
            let hint = suggestion(name, ROOT.children().map(|(known, _)| known));
            return Err(ROOT.error(&format!("Unknown command {name}.{hint}")));
        }
        _ => {
            let mut extra = vec![];
            let args = ROOT.read(argv, &mut extra)?;
            if args.is_some() && !extra.is_empty() {
                return Err(ROOT.error(&format!("unrecognized arguments: {}", extra.join(" "))));
            }
            return Ok(args);
        }
    }
    Ok(None)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn read(args: &[&str]) -> Result<Option<Args>> {
        parse(&args.iter().map(|arg| arg.to_string()).collect::<Vec<_>>())
    }

    /// The words of an example, without a redirection.
    fn words(line: &str) -> Vec<String> {
        let (mut words, mut quote, mut open) = (Vec::<String>::new(), None, false);
        for c in line.chars() {
            if c == ' ' && quote.is_none() {
                open = false;
                continue;
            }
            if !open {
                words.push(String::new());
                open = true;
            }
            match quote {
                Some(end) if end == c => quote = None,
                None if c == '"' || c == '\'' => quote = Some(c),
                _ => words.last_mut().unwrap().push(c),
            }
        }
        words.into_iter().take_while(|word| word != ">").collect()
    }

    #[test]
    fn help_is_consistent() {
        let (page, intro) = (crate::manual::render(), introduction());
        assert!(intro.lines().count() <= 24 && intro.contains("ethotype help tutorial"));
        for command in &COMMANDS {
            let help = command.page();
            assert!(page.contains(&format!(".SS \"ethotype {}\"", command.name)));
            let parent = if command.name.contains(' ') { find("publish").page() } else { intro.clone() };
            assert!(parent.contains(command.summary), "{}", command.name);
            assert!(help.lines().all(|line| line.chars().count() <= 80), "{help}");
            assert!(!command.about.is_empty() && help.contains("\nExamples\n"), "{help}");
        }
        assert!(TUTORIAL.lines().all(|line| line.chars().count() <= 80));
    }

    #[test]
    fn examples_can_be_run() {
        let mut count = 0;
        for command in &COMMANDS {
            let help = command.page();
            let (_, examples) = help.split_once("\nExamples\n").unwrap();
            for line in examples.lines().filter_map(|line| line.trim().strip_prefix("ethotype ")) {
                let words = words(line);
                if words[0] == "help" {
                    let topic = words[1..].join(" ");
                    assert!(COMMANDS.iter().any(|known| known.name == topic), "{line}");
                } else {
                    let args = parse(&words).unwrap_or_else(|err| panic!("{line}\n{err}"));
                    assert!(args.is_some(), "{line}");
                }
                count += 1;
            }
        }
        assert!(count > 30, "{count}");
    }

    #[test]
    fn options_have_no_fixed_place() {
        for args in [
            &["check", "rule", "x.hex", "--proof=p", "--json"][..],
            &["check", "--json", "--proof", "p", "rule", "x.hex"],
            &["check", "rule", "--proof", "p", "x.hex", "--json"],
            &["check", "--json", "--proof=p", "--", "rule", "x.hex"],
        ] {
            let args = read(args).unwrap().unwrap();
            assert_eq!((args.command.name, args.all("inputs")), ("check", vec!["rule".into(), "x.hex".into()]));
            assert_eq!((args.get("--proof"), args.has("--json"), args.has("--local")), (Some("p"), true, false));
        }
        let args = read(&["check", "a", "b", "--proof=c=d", "--input", "x=1", "--input=y=2"]).unwrap().unwrap();
        assert_eq!((args.get("--proof"), args.all("--input")), (Some("c=d"), vec!["x=1".into(), "y=2".into()]));
        let args = read(&["publish", "--domain", "a.b", "catalog", "x"]).unwrap().unwrap();
        assert_eq!((args.command.name, args.outer.len(), args.get("--domain")), ("publish catalog", 1, None));
        assert_eq!(read(&["id", "--", "--json"]).unwrap().unwrap().get("PROPERTY"), Some("--json"));
    }

    #[test]
    fn wrong_usage() {
        for (args, text) in [
            (&["chek", "x", "y"][..], "Unknown command chek. Did you mean check?\n"),
            (&["frobnicate"], "Unknown command frobnicate.\n"),
            (&["help", "init", "--local"], "Unknown help topic init --local."),
            (&["check", "--js"], "unrecognized arguments: --js\n"),
            (&["list", "x", "y"], "unrecognized arguments: y\n"),
            (&["list", "x", "--all"], "not allowed with"),
            (&["init", "--index"], "unrecognized arguments: --index\n"),
            (&["publish", "notices"], "invalid choice: 'notices'"),
            (&["show"], "the following arguments are required: PROPERTY\n"),
            (&["check", "a", "b", "--proof"], "argument --proof: expected one argument\n"),
            (&["check", "a", "b", "--json=1"], "argument --json: ignored explicit argument '1'\n"),
            (&["--unknown"], "the following arguments are required: cmd\n"),
            (&[""], "Unknown command ."),
            (&["publish", "--"], "unrecognized arguments: --\n"),
            (&["publish", "--domain", "a.b", "--", "catalog"], "invalid choice: '--'"),
            (&["publish", "proof"], "invalid choice: 'proof'"),
        ] {
            let err = read(args).err().unwrap_or_else(|| panic!("{args:?}"));
            assert_eq!(err.kind, Kind::Usage);
            assert!(err.text.starts_with("usage: ethotype") && err.text.contains(text), "{args:?}\n{err}");
            assert!(err.text.ends_with(" --help"), "{err}");
        }
    }
}
