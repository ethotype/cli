# What Ethotype fixes in code

The rule author chooses a predicate. The developer proves a fixed claim or proves a function that computes the answer for changing inputs. The wallet supplies the runtime bytes and any declared observations. [Right to exit](../examples/wallet-rules/RightToExit.lean) and [no outsider writes](../examples/wallet-rules/NoOutsiderWrites.lean) use the same commands and verifier.

## What the proof covers

| Fixed choice | Consequence |
| --- | --- |
| [Predicate arguments](../src/inputs.rs) | Each predicate takes the contract, up to eight further contracts and up to eight numbers. A contract is a `ByteArray` with its bytes and nothing else. The further ones come first in the table, each from a `code:SLOT` or nested `code:SLOT/SLOT` source. A number is a `Nat` below 2^256 from contract storage, the deployed address, the chain ID or a named local input. The property CID fixes the order and the sources. |
| [Runtime input](../src/ethereum.rs) accepts 1–24,576 bytes | A deployed check uses `eth_getBlockByNumber` to select the latest block hash. Both `eth_getCode` and `eth_getStorageAt` must accept that hash with `requireCanonical`. If the service does not have the block there yet, the wallet [asks again](ipfs.md#check-values-that-can-change) for three seconds at most. The wallet trusts the selected RPC, by default [a public service](install.md#online-checks). There is no independent state proof or finality check. File checks trust the caller to identify the bytes and allow only local wallet arguments. |
| [Models](../src/models.rs) are the Lean definitions that a rule uses | The CID of a rule covers its model, so nobody can change the meaning of a published rule. No model comes with the program. Each one is [loaded as data](../lean/PccModel.lean), and the kernel checks each of its declarations. It can't add axioms or change anything that the modules `Init` and `Std` of the installed Lean 4.37.1 already declare. |
| A [library](ipfs.md#libraries-of-theorems) belongs to a proof, never to a rule | A proof names up to four libraries of theorems, one on the other. The checker fixes the rule and the statement about the contract on the model alone and reads the libraries after that. For a graph of proofs it fixes the statements of all of them first. A library declares only names that are new and adds no axiom. Whoever writes a proof chooses its libraries, so nothing in them needs your trust: the kernel checks each declaration, and the checker reads what the proof uses down to the axioms. |
| A rule can [bring types](ipfs.md#rules-that-bring-types) of its own | The table of a rule can declare structures and inductive types before its term, and the CID of the rule covers them. Such a type is named by the SHA-256 of its shape, which the checker computes itself from what the kernel has: the parameters, the indices, the type and the types of the constructors. The names that the author chose are no part of it. A model declares no name of this kind. A library declares one only for exactly the type that the name is the hash of, so the libraries of a proof cannot give a type of the rule another meaning. This rests on SHA-256: two shapes with one hash would be one name for two types. |
| A model says what its author wants it to say | The kernel checks that definitions are well formed, never that they describe Ethereum correctly. Names are the author's choice too. Read the definitions with `show RULE --print NAME`. A rule can use only what its own model declares, so a later Lean cannot change its meaning. A model that turns out wrong, or that the chain moves past, stays what it is. Its publisher can only [say so in a notice](notices.md), and then a check answers UNKNOWN. |
| The verifier's own modules are loaded beside the model | It rejects any predicate, model, library or proof that refers to them. The only modules of Lean that a rule or a proof can use are `Init` and `Std`. |
| The [exit interpreter](../examples/wallet-rules/Exit.lean) of the examples models five storage slots, 23 opcodes and 64 execution steps per call | These assumptions apply to rules using `Exit.run`. Unsupported execution returns `none`. A predicate must say how to handle that result. |

The [Lean Account demo](../examples/lean-account/) checks the implementation address and signer configuration. The [composition demo](../examples/composition/) also reads the implementation's code. Both rely on the same RPC. The property author must specify the correct pointer slot, storage context and execution semantics. Ethotype does not simulate a factory.

[Composition](../src/composition.rs) works with every model, and all rules of one graph have the same one. Only the wallet's chosen property can authorize code reads. Each pointer must be a nonzero 20-byte address distinct from its immediate parent, without packed high bits. A batch supports at most 100 targets at one block with identical ordered runtimes.

The [offline verifier](../src/verifier.rs) checks an acyclic graph of up to 32 claims with up to eight premises each. Each premise is a positive claim with no scalar inputs. Only the final claim may use scalar observations. The [resolver](../src/resolver.rs) bounds each graph search to four offers per lookup, 256 candidate expansions and four complete kernel replays. If the wallet finds no valid proof within the budget, it returns UNKNOWN. A failed premise alone cannot refute the final rule.

## What the tools assume

| Area | Fixed choices |
| --- | --- |
| [Authoring](../src/project/mod.rs) | `ethotype.toml`, one local Lean file per rule, a definition matching its filename, helpers inlined. A proof comes from a [theorem](authoring.md#prove-a-rule-for-a-contract) about a contract of the project. It proves the property or its negation for fixed claims. For additional arguments it proves an [equivalence for all values](../examples/owner-check/Proof.lean), or [one direction of it](authoring.md#prove-a-rule-for-some-inputs-only), which gives PASS or UNKNOWN. |
| [Evidence](../lean/Predicate.lean) | One [format](format.md) for models, rules, libraries and proofs, with [one set of limits](format.md#limits) on their size and on the work of the kernel. The kernel checks terms with only `propext`, `Classical.choice` and `Quot.sound` allowed as axioms. Lean 4.37.1 has these three and `sorryAx` for theorems, and no axiom that lets the kernel trust compiled code. A check has 60 seconds of processor time and 4096 MB, or 150 seconds and 8192 MB for a proof with [libraries](ipfs.md#libraries-of-theorems). It has the same limits when it imports what is [kept](ipfs.md#checked-once-then-kept) of a model or library, and as much more memory as the kept files take. A proof that somebody else published can cost a wallet that much before the answer is UNKNOWN. |
| [IPFS](../src/ipfs.rs) | [HTTPS gateways](ipfs.md#reading-through-https), [a folder of blocks](ipfs.md#blocks-from-a-folder) or Kubo, CIDv1 with SHA-256, DAG-CBOR and raw blocks, zlib compression. Discovery uses the property CID and runtime SHA-256, and [proof indexes](ipfs.md#proof-indexes) selected by CID or secondary IPNS name (1–32, or those named by roots). A known proof CID skips the top-level lookup. A missed proof yields UNKNOWN. |
| [Catalogs](../src/catalog.rs) | At most 32 KiB of canonical JSON with nonempty labels up to 63 characters. Local TOML allows 256 KiB. A check of all rules requires every rule and runs once per distinct CID. |
| [Roots](../src/root.rs) | At most 4 KiB of canonical JSON that names a catalog, a list of notices and up to 4 proof indexes. A key of a later version is ignored, and [it may only add places to look](format.md#roots). |
| [Domains](../src/domains.rs) | Lowercase ASCII names with one record that names a root: a DNSLink at `_dnslink.etho.<domain>` with DNSSEC for adoption and checking, validated locally whichever resolver answers, or the onchain ENS text record `eth.ethotype` of `<name>.eth` through a fixed Ethereum mainnet Universal Resolver. Two public Ethereum services have to give the same answer there, or the one in `ENS_RPC_URL` gives it alone. `ETH_RPC_URL` is never asked about a name. |
| [Notices](../src/notices.rs) | At most 32 KiB of canonical JSON about up to 64 models, from the root of the rule's domain and from that of `ethotype.eth`. DNS needs DNSSEC here, also to say that there is no record. `ethotype.eth` always has a list, so an answer that it has none is a lookup that failed. A notice turns PASS and FAIL into UNKNOWN and does nothing else. A copy of a list serves for a day, so a new notice arrives up to a day late, and [whoever blocks the lookup can hide it](notices.md#how-old-a-list-can-be): without a sign for a week, and after that with one line in each result. Whoever can also repeat an old signed DNS answer hides it until that signature expires, and then for this week. [Two Ethereum services that lie in the same way](notices.md#how-old-a-list-can-be) can hide a notice in ENS or make one up, and whoever controls the name `ethotype.eth` can turn a PASS into UNKNOWN for everybody, but never the other way round. |

## What runs on your machine

| Part | What you trust it for |
| --- | --- |
| The [program](../src/) | It reads blocks, chain data and DNS answers, builds the exact statement for Lean and reports the answer. A mistake here can give a wrong verdict. |
| Its [crates](../Cargo.toml) | zlib, TLS, hashes and signatures, HTTP, JSON and TOML. [Cargo.lock](../Cargo.lock) fixes the version and checksum of each one. |
| The [Lean files](../lean/) in the program | They read the proof, check its axioms and hand it to the kernel. They are part of the program, so nobody can change them on disk. Lean compiles them on your machine, into a private cache. |
| The folder `~/.cache/ethotype-lean` | It holds those compiled files and each [model and library that the kernel has checked](ipfs.md#checked-once-then-kept). Lean trusts what it imports from there, so whoever can write into this folder can make a check say PASS. Ethotype uses the folder only if it and the folders above it are yours and nobody else can write to them. It compares each file with a SHA-256 that is stored beside it, which finds a damaged file and not one that somebody replaced together with its SHA-256. With `ETHOTYPE_NO_CACHE=1` nothing is read from the folder. |
| The folder `~/.cache/ethotype/notices` | It holds the last [list of notices](notices.md) that each domain published. A check uses a copy from there for a day without asking. Whoever can write into this folder can hide a notice and never make a verdict. Ethotype uses the folder only if it and the folders above it are yours and nobody else can write to them. |
| [Lean 4.37.1](#versions-of-lean) | Its kernel decides whether a proof is valid. The program compares the official release with a checksum before it unpacks it. If Elan already has this version, the program uses that copy as it is. |
| The npm package | GitHub builds the program from the public source, tests it on each platform and publishes the same files. You can also [build it yourself](install.md#without-nodejs). |

Proofs and gateways need no trust, because the program checks everything that they deliver. A catalog decides which rule a name stands for, so read the rule. It can also bring [names](format.md#names) for the definitions in the rule. `ethotype show` uses them only if they give exactly this rule, but what a name suggests is the word of its publisher.

## Versions of Lean

Each version of Ethotype has exactly one version of Lean, this one 4.37.1. It checks every rule, and no setting chooses another.

What a model means depends on Lean's own library, and a Lean release can change that library. So a later Ethotype with another Lean answers UNKNOWN for the rules of this one. No published CID changes with that, and an Ethotype with the old Lean still checks the rule.

The index of a [model](format.md#models) names the Lean that it means, because the model leaves out what `Init` and `Std` of that Lean declare. With any other Lean the answer is UNKNOWN and names the version that the model needs. This holds for the model without parts too, which is nothing but `Init` and `Std`.

To move a rule to another Lean, its author exports the model with that Lean. The new model has another CID, so the rule has another CID too and needs proofs of its own.

## Cost of large contracts

A proof never repeats the contract. Its first line binds the exact length and SHA-256 of the runtime, and a row `r` of the table stands for the list of bytes that the verifier makes from its own copy. A rule cannot use this row.

What costs time is the walk of the kernel over the bytes. [The rule of the own-model example](../examples/own-model/) walks over every byte once. For a contract of 24,576 bytes that are all `JUMPDEST`, the most instructions that a contract can have, its proof is 729 bytes, and a check takes 4 seconds and 1.4 GB. The kernel needs about 85% of [the steps that a proof has](format.md#limits). So a rule that does much more work for each byte has no proof for the largest contracts. [Authoring](authoring.md#look-at-the-bytes-of-a-contract) says how to write a rule that stays below.

The [boundary test](../tests/lean/test-bytes) checks this case, other rules about a contract of 24,576 bytes, and that a proof does not count for one changed byte.

## Demo choices

The [integration fixture](../tests/integration/e2e.py) selects three controllers and two deadlines, 0 and 48 hours. Other deadlines go in the author's Lean file. The [local payments demo](https://github.com/johba37/proof-carrying-contracts/blob/35af92bce5e5a226d4bce829ecc0ef620926923a/docs/payments.md) keeps its 512-byte reader, two signing rules and certificates. Neither fixture selects proofs for the IPFS checker.
