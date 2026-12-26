# Check a deployed contract from a property CID and an address

[More examples](examples.md) · [Author a property](authoring.md) · [DNS and ENS catalogs](catalogs.md) · [The exit rule](https://github.com/johba37/proof-carrying-contracts/blob/35af92bce5e5a226d4bce829ecc0ef620926923a/docs/exit.md)

**Can I switch implementations within 48 hours if the vendor disappears?**

The wallet chooses the rule, reads the deployed runtime from its Ethereum node and checks a proof it discovers over IPFS. It finds the proof index of a publisher in their [catalog](catalogs.md#describe-the-rules-and-point-to-the-proofs). A property CID alone names no catalog, and none comes with Ethotype. So read the publisher's catalog once, or name the index in [`ETHOTYPE_INDEXES`](#proof-indexes).

```sh
ethotype list winterlock.app    # once, to learn where its proofs are
property=bafyreihn6pygvmsokc3ichamy6bw4lxsj5ze6oe7o5v4k6pucovinhfw6q
ethotype check "$property" "$address"
```

This assumes an address with published evidence and trusts the [Ethereum service](install.md#online-checks) that supplies its code. An own endpoint in `ETH_RPC_URL` must support canonical block-hash reads. To try it from scratch, run the private test below.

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

For local or private data, set `IPFS_PATH` to the Kubo repository before running Ethotype. This setting and `LIBP2P_FORCE_PNET=1` disable all gateway requests, including fallback on a miss, and leave the block folder unused. Publishing always uses the node you configure this way.

## Blocks from a folder

A service that checks proofs on a machine without a network can hand Ethotype the blocks in a folder. Set `ETHOTYPE_BLOCKS` to a folder in which each block is a file named by its CID. The files in `~/.cache/ethotype/blocks` have this form, and `ipfs block get "$cid" > "$cid"` writes one.

```sh
export ETHOTYPE_BLOCKS=/srv/blocks ETHOTYPE_GATEWAYS=none
ethotype check "$property" runtime.hex --proof "$proof_cid"
```

Ethotype looks in this folder first for every block that it reads by a CID: a property, its rule and model, a library, a proof and the fixed snapshot of a proof index. It compares the bytes with the CID and with the size limit of the block, exactly as it does with the answer of a gateway. So the folder needs no trust, and a file in it may be a link. Nothing from it is copied into the folder of downloaded blocks.

If the folder lacks a block, or the file under that name holds other bytes, Ethotype goes on as it does without the setting: to its downloaded blocks and then to the gateways, or to Kubo if `IPFS_PATH` is set. Kubo still resolves a proof index itself. A setting that names no folder is an error, and never a reason to ask a gateway.

A check also reads [notices about the model](notices.md) of its rule, by default from DNS. A service without a network names the list by its CID, puts the block into the same folder and gets a new one when the publisher changes it. `ETHOTYPE_NOTICES=none` reads no list.

```sh
export ETHOTYPE_BLOCKS=/srv/blocks ETHOTYPE_GATEWAYS=none ETHOTYPE_NOTICES="$list_cid"
```

`ETHOTYPE_GATEWAYS=none` lets Ethotype ask no gateway at all. A block that is neither in the folder nor among the downloaded blocks then ends the check at once with UNKNOWN, and the message names the block. A proof index under an IPNS name cannot be read without a gateway, so give such a service the CID of a snapshot in `ETHOTYPE_INDEXES`, or the proof itself.

## Check values that can change

A property can name storage slots, the deployed address, the chain ID and values supplied by the wallet. These sources belong to the property CID. Their current values stay out of IPFS. One developer proof can therefore cover different owners of the same runtime. Try the [live input demo](../examples/owner-check/).

```sh
./tools/examples inputs
```

The wallet asks its trusted RPC for the latest block hash and uses that hash with `requireCanonical` when reading code and storage. An unsupported RPC or missing input yields UNKNOWN. Each verified address result includes the block number and hash. Rules in one catalog check share that block and reuse repeated reads of the same slot. A new check starts with a fresh snapshot. The same proof can give a different verdict at a later block.

A public service has many machines. One of them names the latest block, and the next one may not have it yet. It then answers `hash is not currently canonical` or that the block is not found. Ethotype asks the same read again, up to three times with a quarter of a second between them. If the block stays unknown, a check of one rule or of one batch reads everything again at the block that is latest then, and does that once. So an answer never has values of two blocks, and the result names the block that it is about. The rules of a catalog check stay at their block. All these waits end three seconds after the first such answer. Then the answer is UNKNOWN, as it is for every other error of the RPC.

### Two kinds of proof for a rule with inputs

Such a proof brings a test of the inputs, `evaluate`, and proves a statement about all inputs. The checker writes the statement itself. The sign in the first line of the proof says which one it is, and the last number there is the row of `evaluate`.

```
proof-v2 EVAL 117 21f1…c9bc 7
proof-v2 IF 117 21f1…c9bc 7
```

| Sign | Statement for all inputs | `evaluate` is true | `evaluate` is false |
| --- | --- | --- | --- |
| `EVAL` | `rule code x1 … xn ↔ evaluate x1 … xn = true` | PASS | FAIL |
| `IF` | `evaluate x1 … xn = true → rule code x1 … xn` | PASS | UNKNOWN |

`IF` is a [one-way proof](authoring.md#prove-a-rule-for-some-inputs-only). Where its test is false it proves nothing, so the answer is UNKNOWN, and the message says that the proof covers only some inputs, and not these. A check then goes on to the next proof, if there is one. If the kernel cannot reduce the test to true or false, the answer is UNKNOWN for both kinds.

A proof with the sign `IF` is refused for a rule without inputs, as a linked proof, as a premise and by `ethotype prepare`. Version 0.2.2 and older ones do not know the sign and answer UNKNOWN.

## Discover a proof graph

Run [the proxy example](../examples/composition/) with `./tools/examples composition` or [the shared proof example](../examples/graph/) with `./tools/examples graph`. The wallet starts with the property CID, target address and any named inputs. It reads all code paths declared by that property at one block hash.

A link proof names the property and code positions for each premise. Position 0 is the target of that proof. Further positions follow its declared code inputs. The wallet resolves each premise by property CID and observed runtime digest, repeating until it reaches ordinary positive proofs. It checks each distinct claim once per graph, even when two branches need it. Supplying `--proof` chooses the final proof only.

Each compressed proof is an independent raw IPFS block. Link headers contain text references. Pin the properties and their evidence separately. A developer can publish a replacement implementation proof without republishing the composition theorem. Link proofs from the earlier fixed-pair experiment need to be rebuilt with [indexed references](authoring.md#compose-proofs). Existing property CIDs and ordinary proofs are unchanged.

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

Run `./tools/examples graph` to see the same six claims checked again without IPFS or Ethereum. The [test](../tests/integration/offline.py) uses a private network namespace when available on Linux. The interface stays internal. There is no new file format or publication step.

## Check bytes from another source

A companion app can obtain the runtime independently and supply a hex file, optionally prefixed with `0x`. The portable verifier accepts 1–24,576 bytes and preserves leading zeroes.

```sh
ethotype check "$property" runtime.hex
ethotype check "$property" runtime.hex --proof "$proof_cid"
```

With a property CID these checks need only IPFS, the installed verifier and, without `--proof`, a [proof index](#proof-indexes) that Ethotype knows. A result marked `source=runtime` applies to the supplied bytes. The caller must establish which contract or deployment those bytes belong to. A rule using the exit interpreter still assumes its EVM semantics.

## Proof indexes

A catalog tells you which question to ask. A proof index tells you where to look for an answer. One index can cover many properties and contracts. Anyone can run one. The verifier checks each answer against the selected property and actual bytes.

```mermaid
flowchart LR
    A["Property CID + runtime digest"] --> K["Lookup key"]
    N["Optional publisher IPNS name"] --> I["Index snapshot CID"]
    K --> I
    I --> P["Proof CID"]
    P --> V["Local Lean verifier"]
```

**Share one proof.** Run `ethotype publish proof "$property" runtime.hex --lean Proof.lean` with `IPFS_PATH` set to any running Kubo node. The proof CID goes to stdout. Pass it to `ethotype check` with `--proof CID` to skip the top-level lookup. By default Ethotype also pins a one-entry index and prints its snapshot CID on stderr. No signing key is needed.

**Publish a collection.** Create a secondary [IPNS name](https://docs.ipfs.tech/concepts/ipns/) once. Keep the printed name for future updates and share it with readers. The Kubo node holds the signing key. Keep that key on a node you control if you need exclusive control of updates.

```sh
# Publisher, once
index=$(ethotype init --index)
echo "$index"

# Publisher, for each release
export ETHOTYPE_PUBLISH_INDEX="$index"
ethotype publish proof "$property" runtime.hex --lean Proof.lean

# Reader, using the public name or a fixed snapshot CID
export ETHOTYPE_INDEXES="$index"
ethotype check "$property" runtime.hex
```

Better, name the index in your [catalog](catalogs.md#describe-the-rules-and-point-to-the-proofs). Whoever checks a rule through the catalog then needs no setting. Ethotype searches the indexes in `ETHOTYPE_INDEXES` first, up to 32 sources separated by commas, then those of the catalog in use. Without the setting it also searches the indexes of every catalog it has read. This includes the indexes for any premises of a linked proof. No index comes with Ethotype. A check that knows none answers UNKNOWN and says that it needs a catalog or a proof file. Pinning a proof alone does not advertise it to all readers. A check with no verified answer returns UNKNOWN.

HTTPS readers resolve links locally in verified Ethotype snapshots and flat UnixFS proof directories. For an IPNS name, the gateway must return the raw index at `/ipns/<name>?format=raw` with its CID in `X-Ipfs-Roots`. Ethotype checks the block against that CID and treats the name resolution as an untrusted hint. Use a fixed snapshot for a specific release or Kubo for signed IPNS resolution and sharded directories.

**Mirror a release.** Run `ipfs pin add "$snapshot"` on any node with the index snapshot CID from stderr. This retains the proofs through IPLD links. Pin the property roots separately. A fixed snapshot survives a publisher going offline as long as a mirror serves it. Following future updates requires the publisher to maintain the IPNS record.

### Mirror the Winterlock examples

These are the existing public catalog, three property graphs and five-proof directory. The properties link models that Lean 4.36.0 exported. [This version of Ethotype has Lean 4.37.1](assumptions.md#versions-of-lean) and answers UNKNOWN for them. Run from the repository root with the intended mirror's Kubo configuration.

```sh
catalog=bafkreifpo3nhnatix5tr2fu377wr3qdxdg7hx7xvtjnevkisxb6vo5nodu
index=bafybeifo44wje3g36midckboudqoqcqr344pfo7xgxolvollwty7fwhukq
ipfs pin add "$catalog" "$index"
ethotype list "$catalog" | while read -r label property; do
    ipfs pin add "$property"
done

# Separate lifecycle property and evidence
ipfs pin add bafyreift4fcqmmqzqse44ajfz3c7tzvxnnysfure6c3bjbyzmhnpnigzpm
ipfs pin add bafkreidsex5kzvosulnyd37dhj7ecaz523dtc34sgr5tb6fx2h3hik55se
```

### Index format

The lookup key is the raw CIDv1 of `b"pcc\0"` followed by the ASCII property CID and the 32-byte SHA-256 digest of the runtime. An index is a DAG-CBOR map with `format` set to `pcc-index-v1` and up to 8,192 lookup keys pointing directly to raw proof CIDs. For a lookup the reader resolves `/ipfs/<snapshot>/<key>`. This path also works with a UnixFS directory like the Winterlock snapshot.

Each update pins a new snapshot, replacing the mapping for that claim while preserving other entries. Prior snapshots remain pinned. Use one writer per name. Concurrent CLI processes sharing the same user state directory serialize updates. Ethotype only updates secondary keys it created, leaving the node's default IPNS name and mutable filesystem alone. Multiple publishers can share one Kubo daemon. Access to the daemon is privileged.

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

Each property links a Lean expression and one [model](../src/models.rs), the definitions that the expression uses. A wallet downloads a model that it doesn't have. For the exit example the model is [ExitModel](../lean/ExitModel.lean). The 48-hour deadline lives in [the expression](../examples/wallet-rules/RightToExit.lean). `show` renders it in Lean. `fetch --definitions` checks all five blocks and emits the shared export of 705 declarations (1,314,456 bytes).

```mermaid
flowchart TD
    A["Right to exit · 99 B"] --> P["Predicate · 194 B"]
    B["No outsider writes · 99 B"] --> Q["Predicate · 300 B"]
    A --> C["Definitions · 122 B"]
    B --> C
    C --> D["Model · 190,817 B"]
    C --> E["Exit rules · 6,564 B"]
```

The root and definitions index use DAG-CBOR. Each predicate is a raw expression table. The two compressed definition blocks are zlib streams. The entire right-to-exit graph occupies 197,796 bytes. Adding the second property costs 399 bytes. Pin each root recursively to retain all its dependencies.

A rule like `code.size < 512` uses the smaller Bytecode model. Its graph consists of a 99-byte root, a 180-byte predicate, a 76-byte index and one 54,760-byte compressed block. That totals 55,115 bytes. Other bytecode rules reuse the index and model. The two environments have separate exports, so a catalog using both pins both sets of blocks.

### Models in several parts

The index above names its blocks `model` and `tail` and its encoding `pcc-ndjson-zlib-v0`. Such a model repeats everything that it uses, also from Lean's own library, and fits into two blocks. A larger model, for example of the whole EVM, uses the second encoding. Its index is a DAG-CBOR map with three keys in canonical order.

```
{"lean": "4.37.1", "parts": [link, link, …], "encoding": "pcc-ndjson-zlib-v1"}
```

In bytes that is `a3`, `64 "lean"`, `66 "4.37.1"`, `65 "parts"`, `81` to `90` for one to sixteen links of 41 bytes each, `68 "encoding"` and `72 "pcc-ndjson-zlib-v1"`: 48 bytes and 41 for each part. A wallet accepts no other spelling, so one list of parts has one index and one CID. The parts are a list. The same parts in another order are another model.

The parts are one export, cut at line ends and compressed with zlib level 9. A part takes whole lines of at most 1 MiB together. If that gives more than sixteen parts, it is 2 MiB, and so on up to 6 MiB. A longer line is a part of its own. So the text alone says where its parts end, and a wallet refuses parts that end elsewhere. Each part is one block of at most 1 MiB, and all parts unpack to at most 96 MiB.

Such a model leaves out what the modules `Init` and `Std` of the named Lean declare. The wallet loads it on exactly these two modules. If a part declares one of their names again, the declaration must be the same. The same holds for the names of Bytecode and of the rest of Lean, which the wallet knows but does not load. A rule on such a model can use what the model declares and what `Init` and `Std` declare. A wallet with another Lean answers UNKNOWN and names the Lean that the model needs. [This version of Ethotype has Lean 4.37.1](assumptions.md#versions-of-lean).

Loading a large model takes longer. A check of a rule on a model of this kind can use 120 seconds of processor time and 4096 MB, and the kernel has four times its usual budget for the model alone. The rule and the proof then have the usual budget. Ethotype [keeps a model that the kernel has checked](#checked-once-then-kept), so only the first check takes that long. `ethotype build` writes the first encoding only.

### Libraries of theorems

A proof about a real contract in a model of the whole EVM needs many theorems that no rule mentions. A proof table is too small for them, and the model is not their place: the model says what a rule means, so every line of it wants a reader. A library holds them. It is more text of the same kind, with theorems and the definitions that only proofs use, and a proof names it by its CID.

```
{"base": link, "parts": [link, link, …], "encoding": "pcc-ndjson-zlib-v1"}
```

In bytes that is `a3`, `64 "base"`, a link of 41 bytes, `65 "parts"`, `81` to `90` for one to sixteen links, `68 "encoding"` and `72 "pcc-ndjson-zlib-v1"`: 82 bytes and 41 for each part. Only this spelling is a library. `base` links what the library rests on, which is the index of a model in several parts or of another library. So a library belongs to one model. A proof can need up to four libraries, one on the other, and the lowest one rests on the model of the rule. The parts are cut, compressed and limited like those of such a model: sixteen blocks of at most 1 MiB, which unpack to at most 96 MiB.

A proof with a library begins with `proof-v3`. Its first line has the CID of the uppermost library after the size and the SHA-256 of the contract, and everything else is as in a `proof-v2`: `PASS` or `FAIL` for a claim without inputs, `EVAL` or `IF` and the row of the evaluator for [one with inputs](#two-kinds-of-proof-for-a-rule-with-inputs), and the same rows.

```
proof-v3 PASS 117 21f1…c9bc bafyrei…
proof-v3 EVAL 117 21f1…c9bc bafyrei… 7
```

The wallet fetches the libraries like the blocks of a model, from [a folder that it is given](#blocks-from-a-folder), the gateways, its block folder or Kubo. A [saved copy](saving.md) of a rule does not hold them. The wallet compares every block with its CID and every index with the one spelling, and it follows `base` down to the model. If that is not the model of the rule, the answer is UNKNOWN. Then Lean works in this order:

1. It loads the model, reads the rule and checks that the rule uses only what the model and `Init` and `Std` declare, and the [types that it brings](#rules-that-bring-types). The kernel checks the statement about this contract. Now the question is fixed, and nothing of a library has been read.
2. It loads each library from the lowest one upwards. The kernel checks every declaration. A library may use everything below it, and it declares only names that are new. So it cannot change a definition of the model, of Lean or of another library, and it cannot define a name of the rule. A type that the rule brings can be in a library too, under the same name and only as the same type. It cannot add an axiom, a constant without a visible definition or anything that Lean calls unsafe, and none of its names begins with `_pcc`.
3. The kernel checks the proof, which may name what the libraries declare. The checker then reads everything that the proof uses, down through the theorems of the libraries, and allows the same three axioms as always. Lean has the axiom `sorryAx` for unfinished proofs, and a library can name it. A proof that rests on such a theorem gets UNKNOWN. A library with such a theorem is still good for the proofs that do not use it.

A check with libraries can use 150 seconds of processor time and 8192 MB. Like every check, it ends after 240 seconds. The kernel has 120,000,000 steps for each library. The model, the rule and the proof have the budgets that they have without a library. These limits are about three times what the proof of a real wallet contract needed when they were chosen: one library of 92.8 MB in 15 parts, 38,621,304 steps of the kernel, 48 seconds and 2.7 GB.

A `proof-v2` names no library and is checked without one, as before. A rule on Bytecode, on ExitModel or on a model in one or two blocks has no proofs with libraries. A proof with a library answers a rule about one contract, with or without scalar inputs. It cannot be a [linked proof](#discover-a-proof-graph) or a premise of one yet. Versions of Ethotype before this format answer UNKNOWN for a `proof-v3`.

### Rules that bring types

A table writes out every definition that a rule uses and its model lacks. A structure or an inductive type has no body that could be written out. So a rule about [plain bytes](authoring.md#rules-about-plain-bytes) that uses such a type of its own brings it: its table begins with `predicate-v3` and declares the type in a row `t`. Everything else is a `predicate-v2` table, and the root of the rule still links one model and one table. The table of [this rule](authoring.md#rules-with-types-of-their-own) begins like this:

```
predicate-v3
c ByteArray
c Nat
s 0
p 1 2
p 0 3
c Model.Sized
…
c Rule.t6cdf5650d66d678aa58f854afe1c1822856724839eec11710367f53a6eb8d802
…
t 2 6cdf5650d66d678aa58f854afe1c1822856724839eec11710367f53a6eb8d802 4 31
…
```

A row `t PARAMS NAME TYPE CONSTRUCTOR…` declares one inductive type: the number of its parameters, the 64 hex digits of its name, the row of its type and the rows of the types of its constructors, in their order. Types that refer to each other are declared together, in one row, with ` / NAME TYPE CONSTRUCTOR…` for each further one. The type is named `Rule.t` and the digits, and its constructors `c0`, `c1`, … under that name. The kernel derives the recursor `rec` under it, as for every type. The rows of a type name the type itself with a row `c`, like any constant. A table has at most 64 rows `t`. They declare types and nothing else: no row declares a definition, a theorem or an axiom. Every type that a rule brings is read down to the axioms that it uses, like the term. A table without a row `t` is no `predicate-v3`, and a type that neither the term nor a later type uses is refused, so that nothing idle gives a rule another CID. A type with universe parameters cannot be brought yet, and neither can a type of a rule about `Demo.Code`.

**The name of a type is the SHA-256 of its shape.** The shape is this text:

```
type-v1 PARAMS TYPES
ROW
…
INDICES TYPE CONSTRUCTOR…
…
PLACE
```

`TYPES` is the number of types that are declared together, mostly 1. The rows are the terms of the types and of the types of their constructors, written anew as rows of a table: `a`, `l`, `p`, `d`, `b`, `n`, `s`, `j` and `c` as in every table. A row is written when its term is first reached, its parts before it and from left to right, and no row is written twice. The terms are taken type by type, and for each type first its own type and then its constructors. One row is new: `m 0`, `m 1`, … stands for a type of the group by its place, so the text does not have the names that it gives. After the rows comes one line for each type: the number of its indices, the row of its type and the rows of its constructors. The name of a type is the hash of all of that and a last line with the place of the type in the group.

So the name covers the number of parameters and indices, the type of the type and the types of the constructors in their order, down to every constant of the model that they name. A definition of the author is written out in these terms, as in the term of a rule, and another type that the rule brings is there under its own hash. The name covers no name that the author chose: not the name of the type, of a constructor or of a field, no name of a variable, and not whether an argument is written in braces. A tactic for a field (`:= by decide`) and a default value are hints for whoever writes a term, so the tool of an author leaves them out of the shape. The rule's CID is the same whatever its author called these. Another type of a field, another order of the fields or of the constructors, or one constructor more is another shape and another rule. The order of types that are declared together counts too.

The checker computes the hash itself, with SHA-256 written in [its own Lean](../lean/PccCodec.lean). It lets the kernel add the types of a row `t` to the model and then reads from the kernel what was added: the parameters, the indices, the types. A type whose name is not the hash of that is refused, with its rule. Names that begin with `Rule.t` and 64 hex digits are for these types alone:

- A model declares no such name.
- A rule names such a type, a constructor or a recursor only if one of its own rows `t` brings the type.
- A library can declare such a type, so that its theorems can speak about the types of a rule. The checker accepts the declaration only if the name is the hash of the shape, with the constructors named `c0`, `c1`, … It accepts nothing else under such a name: no definition, no theorem, and no constructor beyond those of the type.

With a library, Lean works in the order [above](#libraries-of-theorems), with two additions. In step 1 the kernel adds the types of the rule to the model, and the rule and the statement are checked on that. In step 2 the libraries are loaded on the model alone, without the types of the rule, so a kept library does not depend on the rule. Before step 3 the types of the rule meet the libraries. A type that no library declares is added by the kernel, from the rows of the rule. A type that a library declares must be the same type: the checker computes the hash again from what the kernel has there, and it compares everything that the kernel derived from the type on the model, the constructors and the recursors with their rules, with what is there.

So a library still cannot change what a rule means. The statement uses names of the model, of `Init` and `Std`, and of the types that the rule brings. A library declares no name of the first two kinds again. A name of the third kind says what its type is: the same name is the same text, the text has every term of the type, and the constants in those terms are of the model, which no library changes. Two rules that bring the same type bring it under the same name, and a library with theorems for both declares it once. Two types of one author with the same shape are one type too, and a rule that uses both brings it once.

What the author called a type, its constructors and its fields is in no block. `lean-export --author` writes it to a file beside the table, `TABLE.names`, for programs that show a rule to a reader. It is no part of the rule, and nobody has to believe it: `ethotype show` prints the types of a rule under the names of their shapes.

A [library](authoring.md#proofs-with-a-library) for the proofs of such a rule is written with `--for TABLE` before `--define-library`. The author's file declares the types under the author's names, and the library gets them under the names of their shapes, in every term. What Lean makes for a type, like `casesOn`, `noConfusion` and the function for a field of a structure, is an ordinary definition that uses the recursor. It stays under the author's name in the library, or is written out in a proof table, and none of it is in the block of the rule. Versions of Ethotype before this format refuse a `predicate-v3` table and answer UNKNOWN.

### Checked once, then kept

The kernel checks every declaration of a model in several parts and of a library, and for the wallet proof above that takes most of a minute. So Ethotype keeps what the kernel has accepted. A check that ends with an answer writes each model and each library that the kernel went through as a compiled Lean module into `~/.cache/ethotype-lean`, under the CID of its index. The module of a model holds what the model adds to `Init` and `Std`. The module of a library holds what the library adds, and it imports the module of what the library rests on. The next check that needs them imports the modules and reads no text.

| The wallet proof above | Processor time | Memory |
| --- | ---: | ---: |
| First check, or every check without the cache | 49 s | 2.7 GB |
| Later checks | 4 s | 1.7 GB |

The two modules take 5.2 MB for the model and 61.7 MB for the library.

Everything else happens on every check and in the same order. The wallet fetches the blocks and compares them with their CIDs. Those CIDs say which modules belong to them: the CID of a library covers its parts and what it rests on, down to the model and its Lean. Lean reads the rule on the model alone and then brings in the libraries. The kernel checks the statement and the proof, and the checker reads everything that the proof uses, down to the axioms. The limits of a check stay the same too. A proof has as much processor time when Lean imports its model and libraries as when the kernel goes through their texts. So a proof that has its answer on the first check has it on every later one. The modules that a check imports add their size to its memory limit.

Lean trusts a module that it imports. The kernel does not see its declarations again. So Ethotype is careful about which modules it uses:

- It uses the folder only if it and the folders above it are yours and nobody else can write to them. Otherwise it keeps nothing, and the kernel checks every text in every check.
- Beside each module it stores the CID of the model or library and the SHA-256 of the file. It compares both before every use. A file that is damaged, cut short or stored under another CID is not used. Neither is the module of a library if a module below it is missing or damaged. The kernel then checks the texts as before, and the modules are written again.
- A check that fails, runs out of its limits or is interrupted keeps nothing.
- A model is not kept if its text leaves out a name that the kernel adds itself, such as a recursor of a nested type. A rule may use only the names in the text, and a module does not say which those are. The texts that `lean-export` writes list every name.
- Modules are kept apart for each version of the checker's Lean files, of Lean and of the kernel's budgets. A new checker lets the kernel check everything once more.

Two checks can need the same model or library at the same time before it is kept. Then one of them lets the kernel go through the text, and the other one waits for the module. It waits for a third of the time that it has left at most, which is 80 of the 240 seconds of a check. After that it lets the kernel go through the text as well and keeps nothing. A check that waited that long still has 160 seconds, which is more than the processor time that it may use. After a check that had its answer and no module to keep, nobody waits for that model or library any more.

The modules do not stay for ever. Each one has the time of the last check that used it. A check that ends with an answer removes the modules that no check has used for 30 days, of every version of the checker. If all modules together take more than 4 GB, it then removes those that were used longest ago until they fit. A library goes before the model or library that it rests on, because it is of no use without it.

- Ethotype looks only at the folders `~/.cache/ethotype-lean/<checker>/layers-…/<CID>` that are yours alone, and at what an interrupted check left beside them. It removes the module and the file with its CID and SHA-256, and then the folder if it is empty. It follows no link and removes nothing else, whatever the folder holds.
- It skips a model or library that a check is writing at that moment, and one that a check has used since it looked.
- A check that has its modules keeps them: it has its own names of the files, which stay when the kept ones go.
- Nothing here ends a check or changes its answer. What cannot be removed stays. A module that is gone is like one that was never kept: the kernel goes through the text again, and the module is written again.

The SHA-256 finds damage. It cannot find a module that somebody wrote on purpose and stored with its SHA-256. So the folder is [something that you trust](assumptions.md#what-runs-on-your-machine), like the program itself. With `ETHOTYPE_NO_CACHE=1` Ethotype reads and writes nothing there. The modules [take disk space](install.md#checked-models-and-libraries) until you delete them.

[Rebuild and check the exported definitions](../tools/exit-model/README.md) with the pinned QED reader. QED checks the reconstructed declaration hashes and axiom sets at build time. The CID identifies an exact encoding, so changing serialization or compression can change it. Wallets compare the property to the reviewed model locally and can check a runtime without downloading the exported definitions, Rust or QED.

This version exports both models with [Lean 4.37.1](assumptions.md#versions-of-lean), so every rule that links one of them has a new CID. A standalone proof keeps its CID, because it names no rule. A linked proof names its premises by their property CIDs, so build it again. Proof indexes are looked up by property CID too. Publish the properties, their proofs and the affected catalogs again. Review the new CIDs before updating wallet pins.

## Run the whole exchange locally

Use a reviewed checkout on Linux with [the program built](../CONTRIBUTING.md), Python 3.11+, Kubo (`ipfs`) and Foundry (`forge` and `anvil`). Run `(cd tests/contracts && forge build)` once to cache Solidity 0.8.33 for offline compilation. Tested with Kubo 0.43.1 and Foundry 1.9.0.

The test starts a fresh Anvil chain and three temporary Kubo nodes with separate identities, homes and blockstores. They connect only over loopback with a fresh private swarm key. No public bootstrap peers or existing IPFS repositories are used.

```sh
./tools/examples ipfs
./tools/examples ipfs --hours 0
```

| Deployed contract | 48 hours | 0 hours | 48-hour proof bytes, raw → compressed |
| --- | --- | --- | ---: |
| ImmediateExit | PASS | PASS | 39,450 → 14,390 |
| DelayedExit | PASS | FAIL | 90,602 → 32,313 |
| VendorVeto | FAIL | FAIL | 30,986 → 11,712 |
| Simple, an unrelated contract | UNKNOWN | UNKNOWN | — |

These measurements exclude discovery and network overhead. In the 48-hour run the developer fetched 293 bytes for the property. The fresh wallet received 59,370 bytes over Bitswap for all four checks.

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

The developer uses the following command on a running Kubo node with the published property CID and compiled runtime. The [example proof](../examples/strict-exit/Proof.lean) imports the generated target and proves `Target.property Target.runtime`.

```sh
ethotype publish proof "$property" runtime.hex --lean Proof.lean
```

Pass only trusted local source to `--lean`. The developer compiles it locally. The wallet checks proof data against the model that the rule pins without loading the developer's source.

## What each participant does

The [private harness](../tests/integration/local.py) starts ordinary Kubo nodes. It shares the public index names before any proof exists. Each participant uses its own blockstore.

1. The community runs `ethotype build` and `ethotype publish --expect "$reviewed"` in its project. A catalog lists the property CIDs.
2. The developer runs `ethotype publish proof "$property" runtime.hex --lean Proof.lean` with `ETHOTYPE_PUBLISH_INDEX` set. The new snapshot links the lookup key to the proof CID.
3. The wallet selects the property, reads the deployed runtime, searches its configured indexes and verifies the returned evidence locally.

## What the result means

**PASS (0)** proves the selected property in its model, for this contract and these inputs. **FAIL (1)** proves its negation. **UNKNOWN (2)** means the check could not establish either result. Missing, invalid or unavailable evidence must never count as approval. A [one-way proof](#two-kinds-of-proof-for-a-rule-with-inputs) can prove PASS and never FAIL. For inputs that it does not cover, the answer is UNKNOWN.

A proof says nothing about whether the model is right. The domain of the catalog and `winterlock.app` can publish a [notice](notices.md) that a model is wrong, or that it describes a chain only before some time. A check that reads such a notice answers UNKNOWN in place of PASS or FAIL, and names the notice. A notice never turns anything into PASS or FAIL.

The wallet trusts its installed [Lean toolchain](assumptions.md#versions-of-lean), [proof checker](../lean/Verify.lean), the rule with its model and the Ethereum RPC endpoint. The checker requires an exact match to the expected property encoding and checks the installed toolchain file and model sources against recorded hashes. The kernel checks the proof against the exact statement the wallet builds from the runtime and policy. No downloaded Lean source runs. Providers can withhold evidence or delay discovery. A block number alone does not establish finality or authenticate chain data.

The [right-to-exit example](https://github.com/johba37/proof-carrying-contracts/blob/35af92bce5e5a226d4bce829ecc0ef620926923a/docs/exit.md#what-counts-as-a-switch-in-this-demo) checks the ability to change a pointer, assumes the user can act as owner, and does not establish how a real wallet routes calls through that pointer.
