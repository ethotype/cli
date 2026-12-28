# Check a deployed contract from a property CID and an address

[More examples](examples.md) · [Author a property](authoring.md) · [Publish under a domain](catalogs.md) · [The formats](format.md) · [The exit rule](https://github.com/johba37/proof-carrying-contracts/blob/35af92bce5e5a226d4bce829ecc0ef620926923a/docs/exit.md)

**Can I switch implementations within 48 hours if the vendor disappears?**

The wallet chooses the rule, reads the deployed runtime from its Ethereum node and checks a proof it discovers over IPFS. It finds the proofs of a publisher in the [document](catalogs.md) that their domain names. A property CID alone leads to no publisher, and none comes with Ethotype. So read the rules of the publisher once with `ethotype list`, or name the publisher in [`ETHOTYPE_INDEXES`](#where-a-check-looks-for-proofs).

```sh
ethotype list wallet.winterlock.app    # once, to learn where its proofs are
property=bafyreiazgdm32wodvtsgfo3cdne3nzw766paeqzrgqxgvkajjdy2gbbemq
ethotype check "$property" "$address"
```

This assumes an address with published evidence and trusts the [Ethereum service](install.md#online-checks) that supplies its code. An own endpoint in `ETH_RPC_URL` must support canonical block-hash reads. It serves contracts only, so set `ENS_RPC_URL` too if you look up names in ENS with your own node. To try it from scratch, run the private test below.

```mermaid
flowchart LR
    C["Community"] -->|Rule and model| I["IPFS"]
    D["Developer"] -->|Proof| I
    I -->|Candidate evidence| W["Wallet checks with Lean"]
    E["Ethereum RPC"] -->|Deployed bytes| W
```

## Reading through HTTPS

Ethotype requests [raw IPFS blocks](https://docs.ipfs.tech/reference/http/gateway/) from `https://ipfs.winterlock.app`, which holds the Winterlock rules and proofs. The public gateways `https://ipfs.filebase.io`, `https://gateway.pinata.cloud` and `https://trustless-gateway.link` follow in that order. Every block must match its CID and size limit. Ethotype asks the next gateway after a redirect, HTTP error, oversized response or CID mismatch, or if there is no answer within a second. The first verified answer wins. Lean checks the certificate locally. If Ethotype cannot establish a verdict, `check` returns UNKNOWN.

Gateway operators can see your IP address and requested identifiers. Configure up to four comma-separated HTTPS origins with `ETHOTYPE_GATEWAYS` to replace the defaults, or `none` to [ask no gateway](#blocks-from-a-folder). Each origin must serve `/ipfs/<cid>?format=raw` directly. Ethotype keeps up to 64 MiB of downloaded blocks in `$XDG_CACHE_HOME/ethotype/blocks`, normally `~/.cache/ethotype/blocks`, and checks each one against its CID again before use. What a domain names is looked up each time. The folder shows which rules and proofs you looked at. You can delete it at any time, or set `ETHOTYPE_NO_CACHE=1` to disable reuse.

For local or private data, set `IPFS_PATH` to the Kubo repository before running Ethotype. This setting and `LIBP2P_FORCE_PNET=1` disable all gateway requests, including fallback on a miss, and those to the indexers of `ethotype.eth`. They leave the folder of downloaded blocks unused. Publishing always uses the node you configure this way. Both settings are about IPFS alone. A check still asks [Ethereum services](install.md#online-checks) for the notices of `ethotype.eth`, unless you set `ETHOTYPE_NOTICES`. They are public ones unless `ENS_RPC_URL` names yours, also if `ETH_RPC_URL` does.

## Blocks from a folder

A service that checks proofs on a machine without a network can hand Ethotype the blocks in a folder. Set `ETHOTYPE_BLOCKS` to a folder in which each block is a file named by its CID. The files in `~/.cache/ethotype/blocks` have this form, and `ipfs block get "$cid" > "$cid"` writes one.

```sh
export ETHOTYPE_BLOCKS=/srv/blocks ETHOTYPE_GATEWAYS=none
ethotype check "$property" runtime.hex --proof "$proof_cid"
```

Ethotype looks in this folder first for every block that it reads by a CID: a property, its rule and model, a library, a proof and the document of a publisher. It compares the bytes with the CID and with the size limit of the block, exactly as it does with the answer of a gateway. So the folder needs no trust, and a file in it may be a link. Nothing from it is copied into the folder of downloaded blocks.

If the folder lacks a block, or the file under that name holds other bytes, Ethotype goes on as it does without the setting: to its downloaded blocks and then to the gateways, or to Kubo if `IPFS_PATH` is set. A setting that names no folder is an error, and never a reason to ask a gateway.

A check also reads [notices about its rule and the model](notices.md). By default one document comes from `ethotype.eth`, whose record is on Ethereum. A service without a network names a document by its CID, puts this block into the same folder, and gets a new one when the publisher changes it. `ETHOTYPE_NOTICES=none` asks nobody.

```sh
export ETHOTYPE_BLOCKS=/srv/blocks ETHOTYPE_GATEWAYS=none ETHOTYPE_NOTICES="$document"
```

`ETHOTYPE_GATEWAYS=none` lets Ethotype ask no gateway at all. A block that is neither in the folder nor among the downloaded blocks then ends the check at once with UNKNOWN, and the message names the block. So give such a service the document of the publisher in the folder and its CID in `ETHOTYPE_INDEXES`, or the proof itself.

## Check values that can change

A property can name storage slots, the deployed address, the chain ID and values supplied by the wallet. These sources belong to the property CID. Their current values stay out of IPFS. One developer proof can therefore cover different owners of the same runtime. Try the [live input demo](../examples/owner-check/).

```sh
./tools/examples inputs
```

The wallet asks its trusted RPC for the latest block hash and uses that hash with `requireCanonical` when reading code and storage. An unsupported RPC or missing input yields UNKNOWN. Each verified address result includes the block number and hash. The rules of one check share that block and reuse repeated reads of the same slot. A new check starts with a fresh snapshot. The same proof can give a different verdict at a later block.

A public service has many machines. One of them names the latest block, and the next one may not have it yet. It then answers `hash is not currently canonical` or that the block is not found. Ethotype asks the same read again, up to three times with a quarter of a second between them. If the block stays unknown, a check of one rule or of one batch reads everything again at the block that is latest then, and does that once. So an answer never has values of two blocks, and the result names the block that it is about. A check of all rules of a domain stays at its block. All these waits end three seconds after the first such answer. Then the answer is UNKNOWN, as it is for every other error of the RPC.

### Two kinds of proof for a rule with inputs

Such a proof brings a test of the inputs and proves a statement about all inputs. The checker writes the statement itself. The proof only [says which one it is](https://github.com/ethotype/protocol/blob/main/Ethotype/Statement.lean).

| Claim | Statement for all inputs | The test is true | The test is false |
| --- | --- | --- | --- |
| `IFF` | The rule holds exactly if the test is true. | PASS | FAIL |
| `IF` | The rule holds if the test is true. | PASS | UNKNOWN |

`IF` is a [one-way proof](authoring.md#prove-a-rule-for-some-inputs-only). Where its test is false it proves nothing, so the answer is UNKNOWN, and the message says that the proof covers only some inputs, and not these. A check then goes on to the next proof, if there is one. If the kernel cannot reduce the test to true or false, the answer is UNKNOWN for both kinds.

A one-way proof can have [premises](#discover-a-proof-graph) and [libraries](#libraries-of-theorems), like every other proof. It cannot be a premise itself.

## Discover a proof graph

Run [the proxy example](../examples/composition/) with `./tools/examples composition` or [the shared proof example](../examples/graph/) with `./tools/examples graph`. The wallet starts with the property CID, target address and any named inputs. It reads all code paths declared by that property at one block hash.

A proof can use other rules as premises. It names the property of each one and the contracts that it is about. Position 0 is the target of that proof. Further positions follow its declared code inputs. The wallet looks for a proof of each premise by the property CID and the digest of the code that it has read, and goes on until no premise is left. It checks each distinct claim once per graph, even when two branches need it. Supplying `--proof` chooses the final proof only.

Each compressed proof is an independent raw IPFS block. Its first line names premises as text and not as links, so a pin of the proof does not keep them. A proof of a premise needs a row of its own in a document. `publish` says which premise has none. A developer can publish a replacement implementation proof without republishing the composition theorem. [Compose proofs](authoring.md#compose-proofs) says how to write one, and [the format](https://github.com/ethotype/protocol/blob/main/Ethotype/Check.lean) what a wallet compares.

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

With a property CID these checks need only IPFS, the installed verifier and, without `--proof`, a [list of proofs](#where-a-check-looks-for-proofs) that Ethotype knows. A result marked `source=runtime` applies to the supplied bytes. The caller must establish which contract or deployment those bytes belong to. A rule still assumes that [its model](https://github.com/ethotype/protocol/blob/main/Ethotype/Model.lean) describes the EVM correctly.

## Where a check looks for proofs

A rule tells you which question to ask. A [document of a publisher](catalogs.md) tells you where an answer is. It lists proofs, each with its rule and the SHA-256 of its contract. Anyone can publish one, and nobody has to trust it: Lean checks each proof against the selected rule and the actual bytes.

```mermaid
flowchart LR
    A["Property CID"] --> D["Document of a publisher"]
    R["SHA-256 of the runtime"] --> D
    D --> P["Proof CID"]
    P --> V["Local Lean verifier"]
```

A check looks in this order and stops at the first proof that Lean accepts:

1. in the project in this folder,
2. in the document that the rule comes from, and in the older pages that it names,
3. in the other documents that you have read on this machine,
4. at the indexers that `ethotype.eth` names, if it names any. An indexer is a service that collects the proofs of everybody.

A proof that Lean does not accept, or that says nothing about your values, does not end the search. A check takes up to 16 proofs of the same question from each document or indexer, the ones in the document before those on its pages. A proof that needs [others as premises](#discover-a-proof-graph) is tried with up to four sets of them, first with those of the same source. Each source has these numbers for itself, so nobody can use up the tries of somebody else with useless proofs. Version 0.4.0 still counts for all sources together, so there it can help to name the source that you want with `ETHOTYPE_INDEXES`. The [time of a check](format.md#limits) also counts for each proof, so useless ones can only make you wait.

If nothing is found, the answer is UNKNOWN and says why. If a list has a proof and one of its blocks is gone, the answer names that block. An indexer that lists the same proof can still deliver it. If an indexer of `ethotype.eth` is down, the answer names it and is otherwise the same as without it. The same goes for an older page of it that cannot be read. Pinning a proof alone does not advertise it to anybody.

Ethotype loads each list as a whole and searches it on your machine. So no publisher and no indexer learns from this which rule and contract you ask about. Whoever delivers a proof sees that you load it, unless it came with the document.

`ETHOTYPE_INDEXES` replaces the places 3 and 4, and is asked before place 2. It takes up to 32 domains, CIDs of documents and addresses of indexers, separated by commas. With `none` only the first two places count. The proofs of [premises](#discover-a-proof-graph) are found in the same way.

```sh
export ETHOTYPE_INDEXES="$document"
ethotype check "$property" runtime.hex
```

With `ETHOTYPE_GATEWAYS=none`, or with a node of your own in `IPFS_PATH`, no indexer is asked unless you name one in `ETHOTYPE_INDEXES`. No indexer is ever asked for anything but its list and the proofs on it, with their libraries.

### List your proofs

**Under your domain.** Run `ethotype build` and `ethotype publish --domain DOMAIN` in [your project](authoring.md#publish-the-build), with `IPFS_PATH` set to any running Kubo node. Ethotype pins the proofs, the code of their contracts and a document that lists them. The proofs of your earlier publications stay in it. No signing key is needed.

**Without a domain and without a node.** Send the proofs to an indexer. It lists proofs of rules that somebody has published under a name.

```sh
ethotype publish --to https://index.example.org
```

The answer says which proofs are listed now. They come without your name. The indexer gets the names of the domains that you took the rules from, as `ethotype.toml` has them. If it does not know a rule yet, it can look there. If you want the credit, publish them under a domain too.

**For one reader.** Pass the CID of a proof, which `build` prints, to `ethotype check` with `--proof CID`.

One document has room for the proofs of most publishers. When it gets larger than 256 KiB, Ethotype moves the proofs into a page of its own, which never changes again. There can be 16 of them, for about 85,000 proofs in all. For one rule and contract, a document lists at most four proofs. Every tool that reads DAG-CBOR shows a document, for example `ipfs dag get "$document"`, and [the format](https://github.com/ethotype/protocol/blob/main/Ethotype/Document.lean) describes it.

### Mirror a release

Pin the document on any node. That one pin keeps the rules with their models, the proofs with their libraries, and the code of the contracts that the publisher shares. For a proof of somebody else, the document links the code if the node of the publisher has it.

```sh
ipfs pin add "$document"
```

If somebody has linked a block that no node has any more, the pin waits for it. Then add `--timeout=1m` and pin the rules and proofs that you need by themselves. A fixed document survives a publisher going offline as long as a mirror serves it. Whoever wants to follow a publisher reads the record of the domain again and pins the new document.

### Get a contract by its hash

A document and a proof name a contract by the SHA-256 of its runtime code. [`ethotype publish`](authoring.md#publish-the-build) also sends these bytes, unless the publisher leaves them out, and their CID has the same hash. So whoever finds a proof can check it without an address and without a chain. `ipfs dag get "$document"` shows the proofs of a publisher, each with its rule and its `code`. Take the two CIDs from there.

```sh
ethotype fetch --raw "$code" | od -An -v -tx1 | tr -d ' \n' > contract.hex
ETHOTYPE_INDEXES="$document" ethotype check "$property" contract.hex
```

The block has the bytes themselves and `check` reads hex, so `od` writes them out. A proof without `code` is still valid, and whoever has the bytes from a chain can check it.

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

Each property links a Lean expression and one [model](https://github.com/ethotype/protocol/blob/main/Ethotype/Model.lean), the definitions that the expression uses. A wallet downloads a model that it doesn't have. No model comes with the program. For the exit example the model is [Exit.lean](../examples/wallet-rules/Exit.lean). The 48-hour deadline lives in [the expression](../examples/wallet-rules/RightToExit.lean). `show` renders it in Lean. `fetch --definitions` checks all blocks and emits the exported text of the definitions (158,588 bytes).

```mermaid
flowchart TD
    A["Right to exit · 99 B"] --> P["Predicate · 193 B"]
    B["No outsider writes · 99 B"] --> Q["Predicate · 299 B"]
    A --> C["Model · 94 B"]
    B --> C
    C --> D["Its one part · 25,539 B"]
```

The root and the index of the model use DAG-CBOR. Each predicate is a raw expression table. The part is a zlib stream. The entire right-to-exit graph occupies 25,925 bytes. Adding the second property costs 398 bytes. Pin each root recursively to retain all its dependencies.

A rule like `code.size < 512` needs no definitions of its own. Its model has no parts and is what the modules `Init` and `Std` of Lean declare. Its graph consists of a 99-byte root, a 179-byte predicate and the 53-byte index of the model that all such rules share.

A model of the whole EVM is large. It is one text in up to sixteen parts, cut [in one way only](https://github.com/ethotype/protocol/blob/main/Ethotype/Model.lean). A model can use what `Init` and `Std` declare and repeats nothing of it. Its index names the version of Lean that it means. A wallet with another Lean answers UNKNOWN and says which one the model needs. [This version of Ethotype has Lean 4.37.1](assumptions.md#versions-of-lean).

### Libraries of theorems

A proof about a real contract in a model of the whole EVM needs many theorems that no rule mentions. A proof table is too small for them, and the model is not their place: the model says what a rule means, so every line of it wants a reader. A [library](https://github.com/ethotype/protocol/blob/main/Ethotype/Model.lean) holds them. It is more text of the same kind, with theorems and the definitions that only proofs use, and a proof names it by its CID. It rests on the model or on another library. A proof can need up to four libraries, one on the other.

The wallet fetches the libraries like the blocks of a model, from [a folder that it is given](#blocks-from-a-folder), its folder of downloaded blocks, the gateways or Kubo. A [saved copy](saving.md) of a rule does not hold them.

A library cannot change a question. The checker fixes the rule and the statement about the contract on the model alone, before it reads any library. A library declares only names that are new. The kernel checks each of its declarations, and the checker reads everything that a proof uses, down to the axioms. [The format](format.md#how-a-check-works) has the whole order of work.

The proofs of one graph can name different libraries, as long as all of them rest on each other in one chain. If two of them stand side by side, the answer is UNKNOWN and says so. Put what both proofs need into one library then. The limits of a check with libraries are [higher](format.md#limits), whatever their number.

### Rules that bring types

A table writes out every definition that a rule uses and its model lacks. A structure or an inductive type has no body that could be written out. So a rule that uses such a type of its own [brings it](https://github.com/ethotype/protocol/blob/main/Ethotype/Table.lean): a row of its table declares the type. The type is named by the SHA-256 of its shape, which covers what the type means and no name that its author chose. The CID of the rule is the same whatever the author called the type, its constructors and its fields.

What the author called them is not in the rule. A document can lead to [a block of names](https://github.com/ethotype/protocol/blob/main/Ethotype/Labels.lean) beside it, and `ethotype build` writes one. With it, `ethotype show` prints the definitions, types and variables under the names of the author. Without it, the types have short names, like `T1`, and `show` says which shape each one stands for.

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
| ImmediateExit | PASS | PASS | 25,011 → 9,356 |
| DelayedExit | PASS | FAIL | 84,806 → 30,380 |
| VendorVeto | FAIL | FAIL | 31,030 → 11,674 |
| Simple, an unrelated contract | UNKNOWN | UNKNOWN | — |

These measurements exclude discovery and network overhead. In the 48-hour run the developer fetched 26,084 bytes for the property, its model and the document. The fresh wallet received 79,387 bytes over Bitswap for all four checks, the model once.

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

The [private harness](../tests/integration/local.py) starts ordinary Kubo nodes. Each participant uses its own blockstore.

1. The community runs `ethotype build` and `ethotype publish --expect "$reviewed"` in its project. It shares the CID of the document.
2. The developer has a [project with the published rule](authoring.md#prove-somebody-elses-rule), and runs `ethotype build` and `ethotype publish`. Their document leads from the rule and the contract to the proof.
3. The wallet selects the property, reads the deployed runtime, searches the documents that it knows and verifies the returned evidence locally.

## What the result means

**PASS (0)** proves the selected property in its model, for this contract and these inputs. **FAIL (1)** proves its negation. **UNKNOWN (2)** means the check could not establish either result. Missing, invalid or unavailable evidence must never count as approval. A [one-way proof](#two-kinds-of-proof-for-a-rule-with-inputs) can prove PASS and never FAIL. For inputs that it does not cover, the answer is UNKNOWN.

A proof says nothing about whether the model is right. The domain of the rule and `ethotype.eth` can publish a [notice](notices.md) that a rule or a model is wrong, and which model describes a chain from when on. A check that such a notice speaks against answers UNKNOWN in place of PASS or FAIL, and names the notice. A notice never turns anything into PASS or FAIL.

The wallet trusts its installed [Lean toolchain](assumptions.md#versions-of-lean), [proof checker](../lean/Verify.lean), the rule with its model and the Ethereum RPC endpoint. The checker requires an exact match to the expected property encoding and checks the installed toolchain file against a recorded hash. The kernel checks the proof against the exact statement the wallet builds from the runtime and policy. No downloaded Lean source runs. Providers can withhold evidence or delay discovery. A block number alone does not establish finality or authenticate chain data.

The [right-to-exit example](https://github.com/johba37/proof-carrying-contracts/blob/35af92bce5e5a226d4bce829ecc0ef620926923a/docs/exit.md#what-counts-as-a-switch-in-this-demo) checks the ability to change a pointer, assumes the user can act as owner, and does not establish how a real wallet routes calls through that pointer.
