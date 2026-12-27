# Check a deployed contract from a property CID and an address

[More examples](examples.md) · [Author a property](authoring.md) · [Publish under a domain](catalogs.md) · [The formats, byte for byte](format.md) · [The exit rule](https://github.com/johba37/proof-carrying-contracts/blob/35af92bce5e5a226d4bce829ecc0ef620926923a/docs/exit.md)

**Can I switch implementations within 48 hours if the vendor disappears?**

The wallet chooses the rule, reads the deployed runtime from its Ethereum node and checks a proof it discovers over IPFS. It finds the proof index of a publisher in the [root](catalogs.md) that their domain names. A property CID alone leads to no publisher, and none comes with Ethotype. So read the rules of the publisher once with `ethotype list`, or name the index in [`ETHOTYPE_INDEXES`](#proof-indexes).

```sh
ethotype list wallet.winterlock.app    # once, to learn where its proofs are
property=bafyreibkuglsh7cppx6v572zmgxnqj4xus3ngdt3zrbgflnrdny4p5l4xe
ethotype check "$property" "$address"
```

This assumes an address with published evidence and trusts the [Ethereum service](install.md#online-checks) that supplies its code. An own endpoint in `ETH_RPC_URL` must support canonical block-hash reads. It serves contracts only, so set `ENS_RPC_URL` too if you look up names in ENS with your own node. To try it from scratch, run the private test below.

```mermaid
flowchart LR
    C["Community"] -->|Rule and model| I["IPFS"]
    D["Developer"] -->|Proof and index| I
    I -->|Candidate evidence| W["Wallet checks with Lean"]
    E["Ethereum RPC"] -->|Deployed bytes| W
```

## Reading through HTTPS

Ethotype requests [raw IPFS blocks](https://docs.ipfs.tech/reference/http/gateway/) from `https://ipfs.winterlock.app`, which holds the Winterlock rules and proofs. The public gateways `https://ipfs.filebase.io`, `https://gateway.pinata.cloud` and `https://trustless-gateway.link` follow in that order. Every block must match its CID and size limit. Ethotype asks the next gateway after a redirect, HTTP error, oversized response or CID mismatch, or if there is no answer within a second. The first verified answer wins. Lean checks the certificate locally. If Ethotype cannot establish a verdict, `check` returns UNKNOWN.

Gateway operators can see your IP address and requested identifiers. Configure up to four comma-separated HTTPS origins with `ETHOTYPE_GATEWAYS` to replace the defaults, or `none` to [ask no gateway](#blocks-from-a-folder). Each origin must serve `/ipfs/<cid>?format=raw` directly. Ethotype keeps up to 64 MiB of downloaded blocks in `$XDG_CACHE_HOME/ethotype/blocks`, normally `~/.cache/ethotype/blocks`, and checks each one against its CID again before use. IPNS lookups are never stored. The folder shows which rules and proofs you looked at. You can delete it at any time, or set `ETHOTYPE_NO_CACHE=1` to disable reuse.

For local or private data, set `IPFS_PATH` to the Kubo repository before running Ethotype. This setting and `LIBP2P_FORCE_PNET=1` disable all gateway requests, including fallback on a miss, and leave the block folder unused. Publishing always uses the node you configure this way. Both settings are about IPFS alone. A check still asks [Ethereum services](install.md#online-checks) for the notices of `ethotype.eth`, unless you set `ETHOTYPE_NOTICES`. They are public ones unless `ENS_RPC_URL` names yours, also if `ETH_RPC_URL` does.

## Blocks from a folder

A service that checks proofs on a machine without a network can hand Ethotype the blocks in a folder. Set `ETHOTYPE_BLOCKS` to a folder in which each block is a file named by its CID. The files in `~/.cache/ethotype/blocks` have this form, and `ipfs block get "$cid" > "$cid"` writes one.

```sh
export ETHOTYPE_BLOCKS=/srv/blocks ETHOTYPE_GATEWAYS=none
ethotype check "$property" runtime.hex --proof "$proof_cid"
```

Ethotype looks in this folder first for every block that it reads by a CID: a property, its rule and model, a library, a proof and the fixed snapshot of a proof index. It compares the bytes with the CID and with the size limit of the block, exactly as it does with the answer of a gateway. So the folder needs no trust, and a file in it may be a link. Nothing from it is copied into the folder of downloaded blocks.

If the folder lacks a block, or the file under that name holds other bytes, Ethotype goes on as it does without the setting: to its downloaded blocks and then to the gateways, or to Kubo if `IPFS_PATH` is set. Kubo still looks up the IPNS name of a proof index. A setting that names no folder is an error, and never a reason to ask a gateway.

A check also reads [notices about the model](notices.md) of its rule. By default one list comes from `ethotype.eth`, whose record is on Ethereum. A service without a network names a [root](format.md#roots) by its CID, puts this block and the list of notices that it names into the same folder, and gets new ones when the publisher changes them. `ETHOTYPE_NOTICES=none` reads no list.

```sh
export ETHOTYPE_BLOCKS=/srv/blocks ETHOTYPE_GATEWAYS=none ETHOTYPE_NOTICES="$root"
```

`ETHOTYPE_GATEWAYS=none` lets Ethotype ask no gateway at all. A block that is neither in the folder nor among the downloaded blocks then ends the check at once with UNKNOWN, and the message names the block. A proof index under an IPNS name cannot be read without a gateway, so give such a service the CID of a snapshot in `ETHOTYPE_INDEXES`, or the proof itself.

## Check values that can change

A property can name storage slots, the deployed address, the chain ID and values supplied by the wallet. These sources belong to the property CID. Their current values stay out of IPFS. One developer proof can therefore cover different owners of the same runtime. Try the [live input demo](../examples/owner-check/).

```sh
./tools/examples inputs
```

The wallet asks its trusted RPC for the latest block hash and uses that hash with `requireCanonical` when reading code and storage. An unsupported RPC or missing input yields UNKNOWN. Each verified address result includes the block number and hash. The rules of one check share that block and reuse repeated reads of the same slot. A new check starts with a fresh snapshot. The same proof can give a different verdict at a later block.

A public service has many machines. One of them names the latest block, and the next one may not have it yet. It then answers `hash is not currently canonical` or that the block is not found. Ethotype asks the same read again, up to three times with a quarter of a second between them. If the block stays unknown, a check of one rule or of one batch reads everything again at the block that is latest then, and does that once. So an answer never has values of two blocks, and the result names the block that it is about. A check of all rules of a domain stays at its block. All these waits end three seconds after the first such answer. Then the answer is UNKNOWN, as it is for every other error of the RPC.

### Two kinds of proof for a rule with inputs

Such a proof brings a test of the inputs and proves a statement about all inputs. The checker writes the statement itself. The proof only [says which one it is](format.md#statements).

| Claim | Statement for all inputs | The test is true | The test is false |
| --- | --- | --- | --- |
| `IFF` | The rule holds exactly if the test is true. | PASS | FAIL |
| `IF` | The rule holds if the test is true. | PASS | UNKNOWN |

`IF` is a [one-way proof](authoring.md#prove-a-rule-for-some-inputs-only). Where its test is false it proves nothing, so the answer is UNKNOWN, and the message says that the proof covers only some inputs, and not these. A check then goes on to the next proof, if there is one. If the kernel cannot reduce the test to true or false, the answer is UNKNOWN for both kinds.

A one-way proof can have [premises](#discover-a-proof-graph) and [libraries](#libraries-of-theorems), like every other proof. It cannot be a premise itself.

## Discover a proof graph

Run [the proxy example](../examples/composition/) with `./tools/examples composition` or [the shared proof example](../examples/graph/) with `./tools/examples graph`. The wallet starts with the property CID, target address and any named inputs. It reads all code paths declared by that property at one block hash.

A proof can use other rules as premises. It names the property of each one and the contracts that it is about. Position 0 is the target of that proof. Further positions follow its declared code inputs. The wallet looks for a proof of each premise by the property CID and the digest of the code that it has read, and goes on until no premise is left. It checks each distinct claim once per graph, even when two branches need it. Supplying `--proof` chooses the final proof only.

Each compressed proof is an independent raw IPFS block. Its first line names premises as text and not as links, so pin the properties and their evidence separately. A developer can publish a replacement implementation proof without republishing the composition theorem. [Compose proofs](authoring.md#compose-proofs) says how to write one, and [the format](format.md#premises) what a wallet compares.

## Verify offline

```mermaid
flowchart LR
    W["Wallet chooses property CID"] --> R["Resolver"]
    W --> V["Offline verifier"]
    E["Ethereum RPC + wallet values"] --> R
    I["IPFS properties + proofs"] --> R
    R -->|Code bytes, values, claims| V
    V --> D["PASS / FAIL / UNKNOWN"]
```

The program keeps the two halves apart. The [resolver](../src/resolver.rs) reads the code and the declared values at one block and collects claims from the network. The [verifier](../src/verifier.rs) works offline. It gets only the property CID that the wallet chose, the code, the values and the claims.

The code starts with the target runtime, followed by the declared code inputs. Each row of values holds one account's scalar observations. Each claim contains code positions, a predicate table and its compressed proof. The verifier recomputes the property CIDs, reconstructs the graph and runs Lean. If a check gives UNKNOWN, `ethotype check` tries further candidates.

A replay answers the question for the supplied bytes and values. The wallet remains responsible for authenticating them and deciding whether its snapshot is fresh enough. Keep the block hash and addresses with the wallet's record of the check. A new block may change the result.

Run `./tools/examples graph` to see the same six claims checked again without IPFS or Ethereum. The [test](../tests/integration/offline.py) uses a private network namespace when available on Linux.

## Check bytes from another source

A companion app can obtain the runtime independently and supply a hex file, optionally prefixed with `0x`. The portable verifier accepts 1–24,576 bytes and preserves leading zeroes.

```sh
ethotype check "$property" runtime.hex
ethotype check "$property" runtime.hex --proof "$proof_cid"
```

With a property CID these checks need only IPFS, the installed verifier and, without `--proof`, a [proof index](#proof-indexes) that Ethotype knows. A result marked `source=runtime` applies to the supplied bytes. The caller must establish which contract or deployment those bytes belong to. A rule still assumes that [its model](format.md#models) describes the EVM correctly.

## Proof indexes

A catalog tells you which question to ask. A proof index tells you where to look for an answer. One index can cover many properties and contracts. Anyone can run one. The verifier checks each answer against the selected property and actual bytes.

```mermaid
flowchart LR
    N["Optional IPNS name of the publisher"] --> I["Snapshot of the index"]
    A["Property CID"] --> I
    R["SHA-256 of the runtime"] --> I
    I --> P["Proof CID"]
    P --> V["Local Lean verifier"]
```

**Publish a project.** Run `ethotype build` and `ethotype publish` in [your project](authoring.md#publish-the-build), with `IPFS_PATH` set to any running Kubo node. Ethotype pins the proofs, the code of their contracts, an index of the proofs, the catalog and a root that names both. Whoever has the CID of the root finds the rules and the proofs. To name a proof directly, pass its CID, which `build` prints, to `ethotype check` with `--proof CID`. No signing key is needed.

**Collect proofs under one name.** The index of a project is a fixed snapshot, so the root has a new CID with each new proof. The catalog keeps its CID. For an index that keeps its name, create a secondary [IPNS name](https://docs.ipfs.tech/concepts/ipns/) once. Keep the printed name for future updates and share it with readers. The Kubo node holds the signing key. Keep that key on a node you control if you need exclusive control of updates.

```sh
# Publisher, once
index=$(ethotype init --index)
echo "$index"

# Publisher, for each release
export ETHOTYPE_PUBLISH_INDEX="$index"
ethotype publish

# Reader, using the public name or a fixed snapshot CID
export ETHOTYPE_INDEXES="$index"
ethotype check "$property" runtime.hex
```

Better, let the root of your domain name the index: write it as `indexes` into `ethotype.toml` or into [your list of rules](catalogs.md#describe-the-rules-and-point-to-the-proofs). Whoever checks a rule of your domain then needs no setting. Ethotype searches the indexes in `ETHOTYPE_INDEXES` first, up to 32 sources separated by commas, then those of the root in use. Without the setting it also searches the indexes of every root it has read. This includes the indexes for any premises of a proof. No index comes with Ethotype. A check that knows none answers UNKNOWN and says so. Pinning a proof alone does not advertise it to all readers. A check with no verified answer returns UNKNOWN.

HTTPS readers resolve links locally in verified snapshots. For an IPNS name, the gateway must return the raw index at `/ipns/<name>?format=raw` with its CID in `X-Ipfs-Roots`. Ethotype checks the block against that CID and treats the name resolution as an untrusted hint. Use a fixed snapshot for a specific release or Kubo for signed IPNS resolution.

Each update pins a new snapshot, replacing the mapping for that claim while preserving other entries. Prior snapshots remain pinned. Use one writer per name. Concurrent CLI processes sharing the same user state directory serialize updates. Ethotype only updates secondary keys it created, leaving the node's default IPNS name and mutable filesystem alone. Multiple publishers can share one Kubo daemon. Access to the daemon is privileged.

The [format of an index](format.md#proof-indexes) is a map from the CID of a rule to the SHA-256 of each contract to a proof. Every tool that reads DAG-CBOR shows it, for example `ipfs dag get "$index"`. One index has up to 8,192 proofs. Each proof names its rule and its contract too, so anybody can make an index from proofs alone.

### Mirror a release

Pin the snapshot of the index on any node. This retains the proofs through IPLD links. Pin the root of the publisher, everything that it names and each property too. A property retains its rule and its model. Libraries are named by proofs in text, so pin each one that a proof names. A fixed snapshot survives a publisher going offline as long as a mirror serves it. Following future updates requires the publisher to maintain the IPNS record.

```sh
ipfs pin add "$root" $(ethotype fetch --raw "$root" | grep -o 'baf[a-z2-7]\{56\}')
ethotype list "$root" | while read -r label property; do
    ipfs pin add "$property"
done
```

An index links its proofs but not the contracts, which it names by their hash alone. So pin the code of each contract on its own. Nobody has to share that, so a pin of code that no node has ends after a minute here.

```sh
ipfs dag get "$index" | grep -o '"[0-9a-f]\{64\}"' | tr -d '"' | sort -u | while read -r sha256; do
    ipfs pin add --timeout=1m "$(ipfs cid base32 "f01551220$sha256")" || echo "No code for $sha256"
done
```

### Get a contract by its hash

An index and a proof name a contract by the SHA-256 of its runtime code. [`ethotype publish`](authoring.md#publish-the-build) also sends these bytes, unless the publisher leaves them out, and their CID has the same hash. So whoever finds a proof can check it without an address and without a chain. `ethotype fetch --raw "$root"` names the indexes of a publisher, and `ipfs dag get "$index"` shows the rules in one, each with the hashes of its contracts. Take a rule and a hash from there.

```sh
code=$(ipfs cid base32 "f01551220$sha256")
ethotype fetch --raw "$code" | od -An -v -tx1 | tr -d ' \n' > contract.hex
ETHOTYPE_INDEXES="$index" ethotype check "$property" contract.hex
```

`f01551220` and the hash are the CID in base16. The block has the bytes themselves and `check` reads hex, so `od` writes them out. If nobody shares the code, `fetch` fails. The index and the proof are still valid, and whoever has the bytes from a chain can check them.

## Retrieve the mathematical definitions

Reproduce the example CID offline from the [wallet rules](../examples/wallet-rules/). Then retrieve the published blocks to inspect what that CID commits to.

```sh
(cd examples/wallet-rules && ethotype build)
property=$(cd examples/wallet-rules && ethotype id right-to-exit)
ethotype show "$property"
ethotype fetch --predicate "$property" > rule.expr
ethotype fetch --definitions "$property" > model.ndjson
ethotype fetch --raw "$property" > property.cbor
```

Each property links a Lean expression and one [model](format.md#models), the definitions that the expression uses. A wallet downloads a model that it doesn't have. No model comes with the program. For the exit example the model is [Exit.lean](../examples/wallet-rules/Exit.lean). The 48-hour deadline lives in [the expression](../examples/wallet-rules/RightToExit.lean). `show` renders it in Lean. `fetch --definitions` checks all blocks and emits the exported text of the 71 declarations (206,033 bytes).

```mermaid
flowchart TD
    A["Right to exit · 99 B"] --> P["Predicate · 193 B"]
    B["No outsider writes · 99 B"] --> Q["Predicate · 299 B"]
    A --> C["Model · 89 B"]
    B --> C
    C --> D["Its one part · 33,500 B"]
```

The root and the index of the model use DAG-CBOR. Each predicate is a raw expression table. The part is a zlib stream. The entire right-to-exit graph occupies 33,881 bytes. Adding the second property costs 398 bytes. Pin each root recursively to retain all its dependencies.

A rule like `code.size < 512` needs no definitions of its own. Its model has no parts and is what the modules `Init` and `Std` of Lean declare. Its graph consists of a 99-byte root, a 179-byte predicate and the 48-byte index of the model that all such rules share.

A model of the whole EVM is large. It is one text in up to sixteen parts, cut [in one way only](format.md#the-parts). A model can use what `Init` and `Std` declare and repeats nothing of it. Its index names the version of Lean that it means. A wallet with another Lean answers UNKNOWN and says which one the model needs. [This version of Ethotype has Lean 4.37.1](assumptions.md#versions-of-lean).

### Libraries of theorems

A proof about a real contract in a model of the whole EVM needs many theorems that no rule mentions. A proof table is too small for them, and the model is not their place: the model says what a rule means, so every line of it wants a reader. A [library](format.md#libraries) holds them. It is more text of the same kind, with theorems and the definitions that only proofs use, and a proof names it by its CID. It rests on the model or on another library. A proof can need up to four libraries, one on the other.

The wallet fetches the libraries like the blocks of a model, from [a folder that it is given](#blocks-from-a-folder), the gateways, its block folder or Kubo. A [saved copy](saving.md) of a rule does not hold them.

A library cannot change a question. The checker fixes the rule and the statement about the contract on the model alone, before it reads any library. A library declares only names that are new. The kernel checks each of its declarations, and the checker reads everything that a proof uses, down to the axioms. [The format](format.md#how-a-check-works) has the whole order of work.

The proofs of one graph can name different libraries, as long as all of them rest on each other in one chain. If two of them stand side by side, the answer is UNKNOWN and says so. Put what both proofs need into one library then. The limits of a check with libraries are [higher](format.md#limits), whatever their number.

### Rules that bring types

A table writes out every definition that a rule uses and its model lacks. A structure or an inductive type has no body that could be written out. So a rule that uses such a type of its own [brings it](format.md#types-that-a-rule-brings): a row of its table declares the type. The type is named by the SHA-256 of its shape, which covers what the type means and no name that its author chose. The CID of the rule is the same whatever the author called the type, its constructors and its fields.

What the author called them is not in the rule. A catalog can lead to [a block of names](format.md#names) beside it, and `ethotype build` writes one. With it, `ethotype show` prints the definitions, types and variables under the names of the author. Without it, the types have short names, like `T1`, and `show` says which shape each one stands for.

A library can declare the same types, so that its theorems can speak about them, see [authoring](authoring.md#rules-with-types-of-their-own).

### Checked once, then kept

The kernel checks every declaration of a model and of a library, and for a proof about a real contract that takes most of a minute. So Ethotype keeps what the kernel has accepted. A check that ends with an answer writes each model and each library that the kernel went through as a compiled Lean module into `~/.cache/ethotype-lean`, under the CID of its index. The module of a model holds what the model adds to `Init` and `Std`. The module of a library holds what the library adds, and it imports the module of what the library rests on. The next check that needs them imports the modules and reads no text.

| A proof about WETH9 on a model of the whole EVM | Processor time | Memory |
| --- | ---: | ---: |
| First check, or every check without the cache | 48 s | 1.4 GB |
| Later checks | 2 s | 0.9 GB |

The modules take 6 MB for the model, 37 MB for a library that all proofs on it share, and 2 MB for the two libraries of this contract.

Everything else happens on every check and in the same order. The wallet fetches the blocks and compares them with their CIDs. Those CIDs say which modules belong to them: the CID of a library covers its parts and what it rests on, down to the model and its Lean. Lean reads the rule on the model alone and then brings in the libraries. The kernel checks the statement and the proof, and the checker reads everything that the proof uses, down to the axioms. The limits of a check stay the same too. A proof has as much processor time when Lean imports its model and libraries as when the kernel goes through their texts. So a proof that has its answer on the first check has it on every later one. The modules that a check imports add their size to its memory limit.

Lean trusts a module that it imports. The kernel does not see its declarations again. So Ethotype is careful about which modules it uses:

- It uses the folder only if it and the folders above it are yours and nobody else can write to them. Otherwise it keeps nothing, and the kernel checks every text in every check.
- Beside each module it stores the CID of the model or library and the SHA-256 of the file. It compares both before every use. A file that is damaged, cut short or stored under another CID is not used. Neither is the module of a library if a module below it is missing or damaged. The kernel then checks the texts as before, and the modules are written again.
- A check that fails, runs out of its limits or is interrupted keeps nothing.
- Modules are kept apart for each version of the checker's Lean files, of Lean and of the kernel's budgets. A new checker lets the kernel check everything once more.

Two checks can need the same model or library at the same time before it is kept. Then one of them lets the kernel go through the text, and the other one waits for the module. It waits for a third of the time that it has left at most, which is 80 of the 240 seconds of a check. After that it lets the kernel go through the text as well and keeps nothing. A check that waited that long still has 160 seconds, which is more than the processor time that it may use.

The modules do not stay for ever. Each one has the time of the last check that used it. A check that ends with an answer removes the modules that no check has used for 30 days, of every version of the checker. If all modules together take more than 4 GB, it then removes those that were used longest ago until they fit. A library goes before the model or library that it rests on, because it is of no use without it.

- Ethotype looks only at the folders `~/.cache/ethotype-lean/<checker>/layers/<CID>` that are yours alone, and at what an interrupted check left beside them. It removes the module and the file with its CID and SHA-256, and then the folder if it is empty. It follows no link and removes nothing else, whatever the folder holds.
- It skips a model or library that a check is writing at that moment, and one that a check has used since it looked.
- A check that has its modules keeps them: it has its own names of the files, which stay when the kept ones go.
- Nothing here ends a check or changes its answer. What cannot be removed stays. A module that is gone is like one that was never kept: the kernel goes through the text again, and the module is written again.

The SHA-256 finds damage. It cannot find a module that somebody wrote on purpose and stored with its SHA-256. So the folder is [something that you trust](assumptions.md#what-runs-on-your-machine), like the program itself. With `ETHOTYPE_NO_CACHE=1` Ethotype reads and writes nothing there. The modules [take disk space](install.md#checked-models-and-libraries) until you delete them.

## Run the whole exchange locally

Use a reviewed checkout on Linux with [the program built](../CONTRIBUTING.md), Python 3.11+, Kubo (`ipfs`) and Foundry (`forge` and `anvil`). Run `(cd tests/contracts && forge build)` once to cache Solidity 0.8.33 for offline compilation. Tested with Kubo 0.43.1 and Foundry 1.9.0.

The test starts a fresh Anvil chain and three temporary Kubo nodes with separate identities, homes and blockstores. They connect only over loopback with a fresh private swarm key. No public bootstrap peers or existing IPFS repositories are used.

```sh
./tools/examples ipfs
./tools/examples ipfs --hours 0
```

| Deployed contract | 48 hours | 0 hours | 48-hour proof bytes, raw → compressed |
| --- | --- | --- | ---: |
| ImmediateExit | PASS | PASS | 43,202 → 15,703 |
| DelayedExit | PASS | FAIL | 95,920 → 34,002 |
| VendorVeto | FAIL | FAIL | 35,584 → 13,192 |
| Simple, an unrelated contract | UNKNOWN | UNKNOWN | — |

These measurements exclude discovery and network overhead. In the 48-hour run the developer fetched 33,881 bytes for the property and its model. The fresh wallet received 97,528 bytes over Bitswap for all four checks, the model once.

The test also checks that ImmediateExit returns UNKNOWN before publication. It prints addresses, runtime hashes and Bitswap payload sizes, then removes the temporary chain and nodes.

The wallet runs its own copy of the program, in a folder with nothing else in it. The test fails if that copy changes. To check that a wallet with another version understands what this one publishes, name its program.

```sh
ETHOTYPE_WALLET=/path/to/another/ethotype ./tools/examples ipfs
```

## Add a new implementation

```sh
./tools/examples external
```

[StrictExit](../examples/strict-exit/) accepts only a packed 20-byte replacement address. The same wallet checks the deployed controller before and after the developer publishes a proof. Its result changes from `UNKNOWN` to `PASS` without installing any new code.

The [project of the developer](../examples/strict-exit/ethotype.toml) names the published rule by its CID and has a [theorem about it](../examples/strict-exit/Proof.lean). These commands send the proof with a running Kubo node.

```sh
ethotype build
ethotype publish
```

The developer compiles the Lean files locally. The wallet checks proof data against the model that the rule pins and never loads those files.

## What each participant does

The [private harness](../tests/integration/local.py) starts ordinary Kubo nodes. It shares the public index names before any proof exists. Each participant uses its own blockstore.

1. The community runs `ethotype build` and `ethotype publish --expect "$reviewed"` in its project. It shares the CID of the root.
2. The developer has a [project with the published rule](authoring.md#prove-somebody-elses-rule), and runs `ethotype build` and `ethotype publish` with `ETHOTYPE_PUBLISH_INDEX` set. The new snapshot of that index leads from the rule and the contract to the proof.
3. The wallet selects the property, reads the deployed runtime, searches its configured indexes and verifies the returned evidence locally.

## What the result means

**PASS (0)** proves the selected property in its model, for this contract and these inputs. **FAIL (1)** proves its negation. **UNKNOWN (2)** means the check could not establish either result. Missing, invalid or unavailable evidence must never count as approval. A [one-way proof](#two-kinds-of-proof-for-a-rule-with-inputs) can prove PASS and never FAIL. For inputs that it does not cover, the answer is UNKNOWN.

A proof says nothing about whether the model is right. The domain of the rule and `ethotype.eth` can publish a [notice](notices.md) that a model is wrong, or that it describes a chain only before some time. A check that reads such a notice answers UNKNOWN in place of PASS or FAIL, and names the notice. A notice never turns anything into PASS or FAIL.

The wallet trusts its installed [Lean toolchain](assumptions.md#versions-of-lean), [proof checker](../lean/Verify.lean), the rule with its model and the Ethereum RPC endpoint. The checker requires an exact match to the expected property encoding and checks the installed toolchain file against a recorded hash. The kernel checks the proof against the exact statement the wallet builds from the runtime and policy. No downloaded Lean source runs. Providers can withhold evidence or delay discovery. A block number alone does not establish finality or authenticate chain data.

The [right-to-exit example](https://github.com/johba37/proof-carrying-contracts/blob/35af92bce5e5a226d4bce829ecc0ef620926923a/docs/exit.md#what-counts-as-a-switch-in-this-demo) checks the ability to change a pointer, assumes the user can act as owner, and does not establish how a real wallet routes calls through that pointer.
