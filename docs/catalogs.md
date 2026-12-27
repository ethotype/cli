# Publish rules, notices and proofs under a domain

A **catalog** gives each rule a short name. A **root** is one small block that says where a publisher has a catalog, [notices about models](notices.md) and [indexes of proofs](ipfs.md#proof-indexes). A domain has one record, and it names the root. Two organizations can use the same rule and share the same proofs.

```mermaid
flowchart LR
    A["example.org"] -->|DNSLink| C["Root"]
    B["wallet.eth"] -->|ENS text record| D["Root of the wallet"]
    C -->|rules| R["Catalog"]
    C -->|notices| N["List of notices"]
    C -->|proofs| P["Index of proofs"]
    D -->|rules| W["Catalog of the wallet"]
    R -->|exit-48h| E["48-hour exit rule"]
    W -->|account-exit| E
```

## Read what a domain publishes

Run `ethotype list wallet.winterlock.app` to see the rules of this project. [Their source](../catalogs/wallet.winterlock.app.toml) is in this repository. The CID of the root stands for the same at a fixed time, so use it in place of the domain to read what never changes.

```sh
ethotype list "$root"
```

The CID of the root is the one that people pass around. `list` and `check` take DOMAIN or ROOT_CID for all rules. `show`, `check`, `init`, `add`, `id` and `fetch` take DOMAIN/NAME or ROOT_CID/NAME for one. The CID of a catalog is not a reference, and the message says what to use.

The remaining examples use placeholder domains. Try the [private integration test](#run-it-locally) without owning a domain.

## Publish from a shared node

To define a rule from a local Lean file, start with [Authoring](authoring.md). [`ethotype publish`](authoring.md#publish-the-build) sends a project with a root of its rules and proofs. The example below puts a rule that is published already into a catalog under another name.

Use an existing Kubo daemon or run `ipfs init` once and start `ipfs daemon`. Set `IPFS_PATH` to its repository, for example `export IPFS_PATH="$HOME/.ipfs"`. Without it, Ethotype does not use the node. Publishing needs no IPNS key.

```sh
(cd examples/wallet-rules && ethotype build)
(cd examples/wallet-rules && ethotype publish)
exit48=$(cd examples/wallet-rules && ethotype id right-to-exit)
printf '[properties]\naccount-exit = "%s"\n' "$exit48" > wallet.toml
root=$(ethotype publish catalog wallet.toml)
ethotype list "$root"
```

The command pins the catalog, its rules, their definitions and the root. It prints the CID of the root on stdout. Keep a node serving the blocks.

## Name the root in your domain

With `--domain`, each publish command also prints the one record to set. It changes no domain. Only the owner can do that.

```sh
ethotype publish --domain example.org                          # in a project, its rules and proofs
ethotype publish catalog wallet.toml --domain example.org      # a list of rules
ethotype publish notices notices.toml --domain example.org     # notices about models
```

| Domain | Record to set |
|---|---|
| DNS, `--domain example.org` | A [DNSLink TXT](https://docs.ipfs.tech/concepts/dnslink/) record at `_dnslink.etho.example.org.` with the value `dnslink=/ipfs/<root>`. The zone must be signed with DNSSEC. |
| ENS, `--domain wallet.eth` | The [text record](https://docs.ens.domains/ensip/5) `eth.ethotype` of `wallet.eth` itself with the value `ipfs://<root>` and nothing else. No subname is needed. The ENS app can set it. |

### What a command replaces and what it keeps

A command replaces only what it publishes. First it reads the root that the domain names now, and it keeps the rest of that one, also types that a later version has added.

| Command | Replaces | Keeps |
|---|---|---|
| `publish` | Rules, and proofs if the project has any | Notices |
| `publish catalog FILE` | Rules, and proofs if the file has a line `indexes` | Notices |
| `publish notices FILE` | Notices | Rules and proofs |

The message names what becomes of each:

```
Compared with bafkrei…, the present root of example.org: rules replaced, notices kept, proofs kept.
```

So set the record before you publish something else for the domain. DNS servers can repeat an old answer for the time that the record says (its TTL), and the message names the root that the command has read.

If you publish twice in a row and the domain does not show the first root yet, the second root is made without it. Ethotype remembers the roots that you have published for a domain from this computer, and warns right above the record if one of them has something that the new root lacks. Then set the first record, wait until the domain names it, and publish again. Take the second record only if you have dropped the first root on purpose, or if somebody has changed the domain from another computer since. The warning never changes what is published.

**A root without the notices that a domain had would turn UNKNOWN into PASS for its readers.** So nothing is published if the present root cannot be read, whatever the reason. Only a domain that provably has no record starts with a new root. A signed DNS answer proves that, and for ENS an empty text record on the chain.

Many machines cannot get such a proof from DNS: it needs [`delv`](install.md) and a signed zone. The command then stops and names the option for this case. Use it only if the settings of your domain show no record `_dnslink.etho.example.org`.

```sh
ethotype publish --domain example.org --first
```

`--first` changes nothing else. It is an error if there is a record, and it does not help if the lookup fails. `ethotype check` reads only signed records, so nobody can check with your domain before its zone has DNSSEC. For ENS the option is never needed. If the name has no resolver yet, the lookup fails, so choose one in the ENS app first.

If the lookup fails with "No validated DNS response", your resolver probably drops the signatures, as many routers do. Publishing reads through your own node, so Ethotype asks no public resolver by itself. Name one that passes signatures on, for example:

```sh
ETHOTYPE_DNS_SERVER=1.1.1.1 ethotype publish --domain example.org
```

That resolver sees the name of your domain. The signatures are still checked on your machine.

Without `--domain`, a root has only what the command publishes.

## Describe the rules and point to the proofs

A catalog can say in plain words what each rule asks. The file for `publish catalog` can also name the [indexes](ipfs.md#proof-indexes) with the proofs, up to four. They go into the root, and readers then find the proofs without any setting.

```toml
indexes = ["<INDEX_CID or IPNS name>"]

[properties.right-to-exit]
cid = "<PROPERTY_CID>"
summary = "Can the owner leave within 48 hours without the vendor?"
fail = "The owner may depend on the vendor, or the rule doesn't know this bytecode."
details = "What the rule covers, what it assumes and what it leaves out."
```

A file without `indexes` keeps the indexes that the domain names now. `indexes = []` removes them.

In an author project, write `file = "RightToExit.lean"` instead of `cid`. Phrase the summary as a question that PASS answers with yes. A FAIL prints the text in `fail`. It must be true for every contract that breaks the rule, including bytecode that your definitions don't cover. `ethotype list` and `ethotype show` print these texts with the name of the domain they came from. They are the publisher's words. Nobody proves that they match the rule, so read the Lean definition before you rely on it. [johba37.eth.toml](../catalogs/johba37.eth.toml) is a complete example.

`ethotype show` can also print a rule with the names that its author gave to definitions, types and variables. An author project does that by itself. In a list of published rules, add `names = "<NAMES_CID>"` to the entry. The catalog of the author has this CID: `ethotype fetch --raw ROOT_CID` prints the root, and the same command with the CID after `rules` prints the catalog. `ethotype publish catalog` refuses names that do not give exactly the rule.

## Warn about a model

A rule keeps its model for good. If you find the model wrong, or the chain moves past the forks that it describes, publish a [list of notices](notices.md#publish-a-list). Every check of a rule from your domain then answers UNKNOWN where a notice speaks against the model.

```sh
ethotype publish notices notices.toml --domain example.org
```

The list goes into the root of the domain, beside the rules and proofs that are there.

## Use a short name

Use the full name printed by `ethotype list wallet.winterlock.app` from any directory. To [save the property](saving.md) for offline inspection, run `ethotype fetch wallet.winterlock.app/sole-exit-permission-48h`. This creates a new directory. Inside it, use `ethotype show sole-exit-permission-48h`.

To use a short name, save the property CID in the current directory’s `ethotype.toml`. This keeps the same rule even if the publisher changes the catalog. A check that finds no proof with the proof indexes it knows reads the root of the domain once more, only to learn where the proofs are. This works in a project of your own too: `add`, `update` and `outdated` treat every entry with a `cid` as a saved choice and leave your own rules alone.

```sh
ethotype add wallet.winterlock.app/sole-exit-permission-48h
ethotype show sole-exit-permission-48h
ethotype fetch sole-exit-permission-48h --out saved-exit
```

## Inspect and adopt

Use a domain that has set its record. Ethotype reads the root and the catalog over HTTPS by default.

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

Updates require the new property CID you reviewed. Run `ethotype update example.org/account-exit --expect "$reviewed_cid"`. If the entry has [names](format.md#names) for `ethotype show`, those of the new rule take their place. A removed listing leaves the saved choice intact. Commit the file with the wallet. Saving a CID fixes the choice of rule. Availability still depends on IPFS. The file does not say where the proofs are. Ethotype remembers that from the root, on the machine that read it. On another machine, a check that finds no proof asks the domain or the root that the entry names as its `source`, also when `ETHOTYPE_INDEXES` is set or another index cannot be read. For an entry that is only a CID, run `ethotype list example.org` once or set `ETHOTYPE_INDEXES`.

## Use the same proof for several domains

```sh
# Developer, create a proof index once and share its public name
index=$(ethotype init --index)
echo "$index"
export ETHOTYPE_PUBLISH_INDEX="$index"
ethotype publish      # in the project with the proof

# Wallet, if the root of the publisher does not name the index
export ETHOTYPE_INDEXES="$index"
ethotype check account-exit "$address"              # one saved property
ethotype check --local "$address"                   # all saved properties
ethotype check "$root" "$address"                   # all rules of one fixed root
ethotype check example.org/account-exit "$address"  # current property at the domain
ethotype check example.org "$address"               # all current entries
```

A check of all rules reads deployed code once and uses the same block hash for every storage read. Supply the [wallet inputs](authoring.md#add-deployment-or-wallet-inputs) needed by any rule using repeated `--input NAME=VALUE` flags. It treats all entries as required and checks repeated CIDs once. Exit status is 1 if any property is refuted, 2 if any result remains unknown and none is refuted, or 0 if all pass. If a catalog offers alternative rules, select the one you want. `<root>/account-exit` selects from a fixed version.

## Format and trust

- A root is a raw IPFS block of canonical JSON, up to 4 KiB. It has `rules`, `notices` and `proofs`, at least one of them, and [the format](format.md#roots) says what a later version can add.
- A catalog is another such block, up to 32 KiB, and [the format](format.md#catalogs) describes it byte for byte. It has at least one name, and for each name up to 160 characters of `summary`, 160 of `fail` and 1,200 of `details`. The texts are optional, on one line and without control characters. Names start with a lowercase ASCII letter, use lowercase letters, digits and single internal hyphens, and have at most 63 characters. Use `ethotype list example.org --json` for scripting.
- The local file for saved choices is [TOML](https://toml.io/) and allows 256 KiB including comments and tracking metadata. A project has its own rules and contracts in the same file. Each value in `[properties]` is a CID string or a tracked entry like `account-exit = { cid = "<CID>", source = "example.org" }`. The source stays local. Names, CIDs and descriptions are published.
- DNS uses BIND [delv](https://bind9.readthedocs.io/en/latest/manpages.html#delv-dns-lookup-and-validation-utility), or [a built-in validator](../src/dnssec.rs) where delv is missing or gives no verified answer, as on macOS, with one direct TXT DNSLink. The built-in validator follows signatures from the root keys. It supports RSA with SHA-256 or SHA-512 and ECDSA with P-256 or P-384, and refuses wildcards and everything else. It cannot prove that a domain is unsigned, so browsing unsigned records needs delv. Unsigned records are available for `list`, `show` and `fetch` with a warning. Checking, saving a choice, notices and `publish --domain` require DNSSEC. If the system resolver gives no verifiable answer, Ethotype asks 1.1.1.1 once and validates that answer locally too. Set `ETHOTYPE_DNS_SERVER` to use only a resolver of your choice. If nothing validates, resolution stops.
- ENS uses the text record `eth.ethotype` of the name, read with the [Universal Resolver](https://docs.ens.domains/resolvers/universal/) on Ethereum mainnet, through `ENS_RPC_URL`. That service is trusted for the answer, and nobody else is asked if it fails. Without it, two [public services](install.md#online-checks) have to give the same answer, also that there is no record. `ETH_RPC_URL` is never asked about a name. This client handles onchain responses for lowercase ASCII names. It does not follow offchain gateway requests, so the record has to be on Ethereum mainnet itself. Only an empty text counts as no record. A name without a resolver, a text in another form and every other failure stop the lookup.
- The [list of notices](notices.md) of a domain takes verdicts away and never gives one. It counts for the rules that are read through this domain, and for the choices that were saved from it. A rule that is read or saved by the CID of a root has the notices of this root only, and never hears of a later one. So use the domain where there is one.
- A domain can change its rules. For wallet releases use reviewed local pins or the CID of a root that you know. A name alone gives no proof of compliance. The verifier still checks the exact property and runtime using Lean.

## Run it locally

Use the [IPFS demo prerequisites](ipfs.md#run-the-whole-exchange-locally). The private flow uses fixture DNS responses, three real isolated Kubo nodes, Anvil and Lean. The unit tests use controlled ENS responses and compare the hash function with Foundry.

```sh
cargo test catalog
tools/test flow/catalog
```
