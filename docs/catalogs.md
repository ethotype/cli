# Publish rules, proofs and notices under a domain

A publisher has one **document**. It gives each rule a short name, lists proofs, and says what is replaced and which model describes a chain. A domain has one record, and it names the document. Two organizations can use the same rule and share the same proofs.

```mermaid
flowchart LR
    A["example.org"] -->|DNSLink| C["Document"]
    B["wallet.eth"] -->|ENS text record| D["Document of the wallet"]
    C -->|exit-48h| E["48-hour exit rule"]
    D -->|account-exit| E
    C --> P["Proofs"]
    D --> P
```

Rules and proofs never change, and each has a CID of its own. Only the document changes. So the record changes when the publisher says something new, and at no other time.

## Read what a domain publishes

Run `ethotype list wallet.winterlock.app` to see the rules of this project. [Their source](../catalogs/wallet.winterlock.app.toml) is in this repository. The CID of a document always stands for the same content. So use it in place of the domain if nothing may change.

```sh
ethotype list "$document"
```

`list` and `check` take DOMAIN or the CID of a document for all rules. `show`, `check`, `init`, `add`, `id` and `fetch` take DOMAIN/NAME or CID/NAME for one.

The remaining examples use placeholder domains. Try the [private integration test](#run-it-locally) without owning a domain.

## Publish from a shared node

To define a rule from a local Lean file, start with [Authoring](authoring.md). [`ethotype publish`](authoring.md#publish-the-build) sends a project with a document of its rules and proofs. The example below puts a rule that is published already into a list under another name.

Use an existing Kubo daemon or run `ipfs init` once and start `ipfs daemon`. Set `IPFS_PATH` to its repository, for example `export IPFS_PATH="$HOME/.ipfs"`. Without it, Ethotype does not use the node.

```sh
(cd examples/wallet-rules && ethotype build)
(cd examples/wallet-rules && ethotype publish)
exit48=$(cd examples/wallet-rules && ethotype id right-to-exit)
printf '[properties]\naccount-exit = "%s"\n' "$exit48" > wallet.toml
document=$(ethotype publish catalog wallet.toml)
ethotype list "$document"
```

The command pins the rules, their definitions and the document, and prints the CID of the document on stdout. Keep a node serving the blocks.

## Name the document in your domain

With `--domain`, each publish command also prints the one record to set. It changes no domain. Only the owner can do that.

```sh
ethotype publish --domain example.org                          # in a project, its rules and proofs
ethotype publish catalog wallet.toml --domain example.org      # a list of rules, proofs or notices
```

| Domain | Record to set |
|---|---|
| DNS, `--domain example.org` | A [DNSLink TXT](https://docs.ipfs.tech/concepts/dnslink/) record at `_dnslink.etho.example.org.` with the value `dnslink=/ipfs/<document>`. The zone must be signed with DNSSEC. |
| ENS, `--domain wallet.eth` | The [text record](https://docs.ens.domains/ensip/5) `eth.ethotype` of `wallet.eth` itself with the value `ipfs://<document>` and nothing else. No subname is needed. The ENS app can set it. |

### What a command changes and what it keeps

First each command reads the document that the domain names now. Then it changes what it is about, and keeps the rest.

| | `publish`, in a project | `publish catalog FILE` |
|---|---|---|
| Rules | Stand beside those of your other projects. One with the same name takes the place of the earlier one. | Are the whole list. What is no longer in the file is gone. A file without `[properties]` says nothing about rules. |
| Proofs | Are added | Are added |
| `[[replaced]]` | Is added. A row goes only if you write it with the kind `withdrawn`. | The same |
| `[[places]]` | Take the place of the rows about the same model | Are the whole list, if the file has any |
| `[[models]]` | Take the place of the words about the same model | Are the whole list, if the file has any |
| `indexers` | Is the whole list, if the file has one | The same |

What a later version has added stays as it is. The message names each change:

```
Compared with bafyrei…:
  rule account-exit: bafyrei… -> bafyrei…
  kept: small-code
  2 new proofs
```

If a name leads to another rule than before, the document gets a row that leads from the old rule to the new one. So whoever has saved the old one hears that there is a newer one. Their check of the old rule keeps its verdict.

**Two publications in a row need one record.** DNS servers can repeat an old answer for the time that the record says (its TTL). Ethotype remembers what you have published for a domain from this computer. As long as the domain does not name that yet, the next publication starts from it and says so. If the domain names something else by now, somebody has changed it from another computer. Then the new document starts from what the domain names, with a warning. This holds for up to eight publications in a row, whichever of them the domain shows in the meantime. `--on CID` starts from the document that you choose, and `--on none` from nothing.

**A document without the notices that a domain had would turn UNKNOWN into PASS for its readers.** So nothing is published if the present one cannot be read, whatever the reason. Only a domain that provably has no record starts with a new document. A signed DNS answer proves that, and for ENS an empty text record on the chain.

Many machines cannot get such a proof from DNS: it needs [`delv`](install.md) and a signed zone. The command then stops and names the option for this case. Use it only if the settings of your domain show no record `_dnslink.etho.example.org`.

```sh
ethotype publish --domain example.org --first
```

Until your resolver shows the record, each publication needs `--first`. It still starts from your last one.

`--first` has a second use. If the record names a block that is no document, there is nothing to start from, and the command stops. With `--first` the new document has only what the command publishes. It is an error if the domain names a document already, and it does not help if the lookup fails. `ethotype check` reads only signed records, so nobody can check with your domain before its zone has DNSSEC. If an ENS name has no resolver yet, the lookup fails, so choose one in the ENS app first.

If the lookup fails with "No validated DNS response", your resolver probably drops the signatures, as many routers do. Publishing reads through your own node, so Ethotype asks no public resolver by itself. Name one that passes signatures on, for example:

```sh
ETHOTYPE_DNS_SERVER=1.1.1.1 ethotype publish --domain example.org
```

That resolver sees the name of your domain. The signatures are still checked on your machine.

Without `--domain`, a document has only what the command publishes.

## Describe the rules and list the proofs

A document can say in plain words what each rule asks. It lists the proofs too, so a reader finds them without any setting. A project does that by itself. A list of what others have published names them by CID.

```toml
proofs = ["<PROOF_CID>"]

[properties.right-to-exit]
cid = "<PROPERTY_CID>"
summary = "Can the owner leave within 48 hours without the vendor?"
fail = "The owner may depend on the vendor, or the rule doesn't know this bytecode."
details = "What the rule covers, what it assumes and what it leaves out."
```

In an author project, write `file = "RightToExit.lean"` instead of `cid`. `ethotype build` prints the CID of each proof, and `ethotype publish` puts the proofs of others under `proofs` beside those of the project.

Phrase the summary as a question that PASS answers with yes. A FAIL prints the text in `fail`. It must be true for every contract that breaks the rule, including bytecode that your definitions don't cover. `ethotype list` and `ethotype show` print these texts with the name of the domain they came from. They are the publisher's words. Nobody proves that they match the rule, so read the Lean definition before you rely on it. [johba37.eth.toml](../catalogs/johba37.eth.toml) is a complete example.

`ethotype show` can also print a rule with the names that its author gave to definitions, types and variables. An author project does that by itself. In a list of published rules, add `names = "<NAMES_CID>"` to the entry. `ethotype publish catalog` refuses names that do not give exactly the rule.

A document has room for 8,192 rules. If its proofs need more room, they move into up to 16 pages of their own, and readers follow by themselves.

## Say what is replaced

A rule keeps its CID for good, and somebody can have saved it. If you find a mistake, say so in the document of the domain that the rule was taken from.

```toml
[[replaced]]
old = "<PROPERTY_CID>"
by = "<PROPERTY_CID of the new rule>"     # optional
kind = "wrong"
reason = "It ignores the fee of the token."
```

| `kind` | What a check of the old one says |
|---|---|
| `outdated` | Its verdict, with a line that names the new one |
| `wrong` | UNKNOWN, with the reason |
| `withdrawn` | Takes the row back. It has only `old` and `kind`. |

`old` can also be the CID of a model. That speaks about every rule on it. [Notices](notices.md#whose-word-counts) says whose word counts for what.

## Say which model describes a chain

A rule on a model of the EVM says something about a contract on a chain only while the model describes this chain. So a check of a deployed contract needs a row that says so, from your domain or from `ethotype.eth`.

```toml
[[places]]
chain = "eip155:1"
from = 1767747671             # Unix time
fork = "0x07c9462e"           # as eth_config of a node reports it
model = "<MODEL_CID>"

[[places]]                    # a fork that nobody has described yet
chain = "eip155:1"
from = 1800974423
fork = "0xb58019c7"
reason = "Amsterdam changes the EVM."
```

A row is a statement about one fork, and it stays true for good. The next fork has a row of its own, which takes its place for blocks from that time on. So write a fork down as soon as its date is known, also without a model. Checks of later blocks then answer UNKNOWN until a model describes that fork. `publish` names each model that a later row leaves out, and warns if the ID of a fork does not follow from the one before it.

A rule that uses nothing but the bytes needs no place, and neither does a check of a file.

## Say what a model is called

A model has no name of its own, only its CID. A document can say what its publisher calls it, what it describes and what it leaves out.

```toml
[[models]]
model = "<MODEL_CID>"         # a project can leave it out for its own model
name = "evm-osaka"
summary = "The EVM as Osaka runs it."
gaps = "It leaves out the precompiles."
details = "More about it, in up to 1,200 characters."
```

Only `name` is needed, and it is formed like the name of a rule. `summary` and `gaps` are one line of up to 160 characters each.

**Each publisher speaks for itself.** Anybody can describe any model, also one that somebody else has made, and two publishers can call the same model differently. So `ethotype show` prints the words of the document that the rule came from, and says whose they are:

```
Definitions  bafyrei…
Model        evm-osaka, in the words of example.org
             The EVM as Osaka runs it.
             Gaps: It leaves out the precompiles.
```

Nobody verifies these words, and they change no verdict. For a verdict it counts [which chain the model describes](#say-which-model-describes-a-chain) and whether somebody [calls it wrong](#say-what-is-replaced).

A model without definitions describes no machine, so a rule on it reads the code alone. Every reader calls that one `code-alone`, whatever a document says about it. No document uses that name for a model, so nobody can give it to a model with a machine: a document that does is no document, and `publish` refuses the name in a file.

## Use a short name

Use the full name printed by `ethotype list wallet.winterlock.app` from any directory. To [save the property](saving.md) for offline inspection, run `ethotype fetch wallet.winterlock.app/sole-exit-permission-48h`. This creates a new directory. Inside it, use `ethotype show sole-exit-permission-48h`.

To use a short name, save the property CID in the current directory’s `ethotype.toml`. This keeps the same rule even if the publisher gives the name to another one. A check that finds no proof in the lists that it knows reads the document of the domain once more, only to look for proofs. This works in a project of your own too: `add`, `update` and `outdated` treat every entry with a `cid` as a saved choice and leave your own rules alone.

```sh
ethotype add wallet.winterlock.app/sole-exit-permission-48h
ethotype show sole-exit-permission-48h
ethotype fetch sole-exit-permission-48h --out saved-exit
```

## Inspect and adopt

Use a domain that has set its record. Ethotype reads the document over HTTPS by default.

```sh
ethotype list example.org
ethotype show example.org/account-exit
ethotype fetch --definitions example.org/account-exit > exit.ndjson
```

Review the time limit, property CID and [definitions](ipfs.md#retrieve-the-mathematical-definitions). Save the reviewed CID in `ethotype.toml` in your current directory. The optional `--expect` check stops the edit if the publisher has switched the rule since you inspected it.

```sh
ethotype add example.org/account-exit --expect "$exit48"
ethotype list
ethotype show account-exit
ethotype outdated
```

`outdated` prints each rule that has a new version under its name. It also says if the publisher calls a saved rule wrong, whether there is a new one or not. `list`, `add`, `init`, `fetch` and `update` say the same about the rule that they read. Updates require the new property CID you reviewed. Run `ethotype update example.org/account-exit --expect "$reviewed_cid"`. If the entry has [names](https://github.com/ethotype/protocol/blob/main/Ethotype/Labels.lean) for `ethotype show`, those of the new rule take their place. A removed listing leaves the saved choice intact. Commit the file with the wallet. Saving a CID fixes the choice of rule. Availability still depends on IPFS. The file does not say where the proofs are. Ethotype remembers the document that it has read, on the machine that read it. On another machine, a check that finds no proof asks the domain or the document that the entry names as its `source`, also when `ETHOTYPE_INDEXES` is set. For an entry that is only a CID, run `ethotype list example.org` once or set `ETHOTYPE_INDEXES`.

## Use the same proof for several domains

A proof belongs to no domain. Every document can list it, and whoever reads one of them finds it.

```sh
ethotype check account-exit "$address"              # one saved property
ethotype check --local "$address"                   # all saved properties
ethotype check "$document" "$address"               # all rules of one fixed document
ethotype check example.org/account-exit "$address"  # current property at the domain
ethotype check example.org "$address"               # all current entries
```

A check looks for a proof in the document that the rule comes from. If it finds none there, it asks [the other places that it knows](ipfs.md#where-a-check-looks-for-proofs).

A check of all rules reads deployed code once and uses the same block hash for every storage read. Supply the [wallet inputs](authoring.md#add-deployment-or-wallet-inputs) needed by any rule using repeated `--input NAME=VALUE` flags. It treats all entries as required and checks repeated CIDs once. Exit status is 1 if any property is refuted, 2 if any result remains unknown and none is refuted, or 0 if all pass. If a document offers alternative rules, select the one you want. `<document>/account-exit` selects from a fixed version.

## Format and trust

- A document is a DAG-CBOR block of at most 1 MiB, and [the format](https://github.com/ethotype/protocol/blob/main/Ethotype/Document.lean) defines it. A name of a rule starts with a lowercase ASCII letter, uses lowercase letters, digits and single internal hyphens, and has at most 63 characters. The texts are optional, on one line and without control characters: up to 160 characters of `summary`, 160 of `fail` and 1,200 of `details`. Use `ethotype list example.org --json` for scripting.
- The local file for saved choices is [TOML](https://toml.io/) and allows 256 KiB including comments and tracking metadata. A project has its own rules and contracts in the same file. Each value in `[properties]` is a CID string or a tracked entry like `account-exit = { cid = "<CID>", source = "example.org" }`. The source stays local. Names, CIDs and descriptions are published.
- DNS uses BIND [delv](https://bind9.readthedocs.io/en/latest/manpages.html#delv-dns-lookup-and-validation-utility), or [a built-in validator](../src/dnssec.rs) where delv is missing or gives no verified answer, as on macOS, with one direct TXT DNSLink. The built-in validator follows signatures from the root keys. It supports RSA with SHA-256 or SHA-512 and ECDSA with P-256 or P-384, and refuses wildcards and everything else. It cannot prove that a domain is unsigned, so browsing unsigned records needs delv. Unsigned records are available for `list`, `show` and `fetch` with a warning. Checking, saving a choice, notices and `publish --domain` require DNSSEC. If the system resolver gives no verifiable answer, Ethotype asks 1.1.1.1 once and validates that answer locally too. Set `ETHOTYPE_DNS_SERVER` to use only a resolver of your choice. If nothing validates, resolution stops.
- ENS uses the text record `eth.ethotype` of the name, read with the [Universal Resolver](https://docs.ens.domains/resolvers/universal/) on Ethereum mainnet, through `ENS_RPC_URL`. That service is trusted for the answer, and nobody else is asked if it fails. Without it, two [public services](install.md#online-checks) have to give the same answer, also that there is no record. `ETH_RPC_URL` is never asked about a name. This client handles onchain responses for lowercase ASCII names. It does not follow offchain gateway requests, so the record has to be on Ethereum mainnet itself. Only an empty text counts as no record. A name without a resolver, a text in another form and every other failure stop the lookup.
- What a domain says is [replaced](notices.md) takes verdicts away and never gives one. It counts for the rules that are read through this domain, and for the choices that were saved from it. A rule that is read or saved by the CID of a document has the notices of this document only, and never hears of a later one. So use the domain where there is one.
- A domain can change its rules. For wallet releases use reviewed local pins or the CID of a document that you know. A name alone gives no proof of compliance. The verifier still checks the exact property and runtime using Lean.

## Run it locally

Use the [IPFS demo prerequisites](ipfs.md#run-the-whole-exchange-locally). The private flow uses fixture DNS responses, three real isolated Kubo nodes, Anvil and Lean. The unit tests use controlled ENS responses and compare the hash function with Foundry.

```sh
cargo test catalog
tools/test flow/catalog
```
