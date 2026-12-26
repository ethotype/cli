# What Ethotype fixes in code

The rule author chooses a predicate. The developer proves a fixed claim or proves a function that computes the answer for changing inputs. The wallet supplies the runtime bytes and any declared observations. [Right to exit](../examples/wallet-rules/RightToExit.lean) and [no outsider writes](../examples/wallet-rules/NoOutsiderWrites.lean) use the same commands and verifier.

## What the proof covers

| Fixed choice | Consequence |
| --- | --- |
| [Predicate arguments](../src/inputs.rs) | Each predicate takes the contract followed by `Nat` arguments from up to eight sources. The contract is a `Demo.Code`, or a `ByteArray` of its [plain bytes](authoring.md#rules-about-plain-bytes) in a `predicate-v2` or `predicate-v3` rule, which takes no `code:SLOT` source. Each leading `code:SLOT` or nested `code:SLOT/SLOT` supplies its runtime’s byte length and bytes as two natural numbers. The property CID fixes the input order and sources. The remaining arguments are unsigned 256-bit values from contract storage, the deployed address, the chain ID or named local inputs. |
| [Runtime input](../src/ethereum.rs) accepts 1–24,576 bytes | A deployed check uses `eth_getBlockByNumber` to select the latest block hash. Both `eth_getCode` and `eth_getStorageAt` must accept that hash with `requireCanonical`. If the service does not have the block there yet, the wallet [asks again](ipfs.md#check-values-that-can-change) for three seconds at most. The wallet trusts the selected RPC, by default [a public service](install.md#online-checks). There is no independent state proof or finality check. File checks trust the caller to identify the bytes and allow only local wallet arguments. |
| [Models](../src/models.rs) are the Lean definitions that a rule uses | The CID of a rule covers its model, so nobody can change the meaning of a published rule. Bytecode and ExitModel come with the installation and are compared with their [exports](../tools/exit-model/README.md). Any other model is [loaded as data](../lean/PccModel.lean). The kernel checks each of its declarations. It can't add axioms or change anything that the [Lean for this model](#versions-of-lean) already defines. |
| A [library](ipfs.md#libraries-of-theorems) belongs to a proof, never to a rule | A `proof-v3` names up to four libraries of theorems, one on the other, on a model in several parts. The checker fixes the rule and the statement about the contract on the model alone and reads the libraries after that. A library declares only names that are new and adds no axiom. Whoever writes a proof chooses its libraries, so nothing in them needs your trust: the kernel checks each declaration, and the checker reads what the proof uses down to the axioms. |
| A rule can [bring types](ipfs.md#rules-that-bring-types) of its own | A `predicate-v3` table declares structures and inductive types before its term, and the CID of the rule covers them. Such a type is named by the SHA-256 of its shape, which the checker computes itself from what the kernel has: the parameters, the indices, the type and the types of the constructors. The names that the author chose are no part of it. A model declares no name of this kind. A library declares one only for exactly the type that the name is the hash of, so the libraries of a proof cannot give a type of the rule another meaning. This rests on SHA-256: two shapes with one hash would be one name for two types. |
| A model says what its author wants it to say | The kernel checks that definitions are well formed, never that they describe Ethereum correctly. Names are the author's choice too. Read the definitions with `show RULE --print NAME`. A rule can use only what its own model declares, so a later Lean cannot change its meaning. A model that turns out wrong, or that the chain moves past, stays what it is. Its publisher can only [say so in a notice](notices.md), and then a check answers UNKNOWN. |
| The verifier's own modules are loaded beside the model | It rejects any predicate or proof that refers to them. For rules on the two installed models, other references to the standard library depend on the pinned Lean. |
| [Exit interpreter](../lean/ExitModel.lean) models five storage slots, 23 opcodes and 64 execution steps per call | These assumptions apply to rules using `Exit.run`. Unsupported execution returns `none`. A predicate must say how to handle that result. A byte-length rule never runs the interpreter. |

The [Lean Account demo](../examples/lean-account/) checks the implementation address and signer configuration. The [composition demo](../examples/composition/) also reads the implementation's code. Both rely on the same RPC. The property author must specify the correct pointer slot, storage context and execution semantics. Ethotype does not simulate a factory.

[Composition](../src/composition.rs) uses the Bytecode model. Only the wallet's chosen property can authorize code reads. Each pointer must be a nonzero 20-byte address distinct from its immediate parent, without packed high bits. A batch supports at most 100 targets at one block with identical ordered runtimes.

The [offline verifier](../src/verifier.rs) checks an acyclic graph of up to 32 claims with up to eight premises each. Each premise is a positive claim with no scalar inputs. Only the final claim may use scalar observations. The [resolver](../src/resolver.rs) bounds each graph search to four offers per lookup, 256 candidate expansions and four complete kernel replays. If the wallet finds no valid proof within the budget, it returns UNKNOWN. A failed premise alone cannot refute the final rule.

## What the tools assume

| Area | Fixed choices |
| --- | --- |
| [Authoring](../src/project.rs) | `ethotype.toml`, one local Lean file per rule, a definition matching its filename, helpers inlined. The [proof exporter](../lean/Prove.lean) requires a theorem named `certificate`. It proves the property or its negation for fixed claims. For additional arguments it proves an [equivalence for all values](../examples/owner-check/Proof.lean), or [one direction of it](authoring.md#prove-a-rule-for-some-inputs-only), which gives PASS or UNKNOWN. |
| [Evidence](../lean/Predicate.lean) | `predicate-v1`, `predicate-v2` and `predicate-v3` tables up to 256 KiB and 16,384 rows, with at most 64 rows that bring types, `proof-v2` and `proof-v3` tables up to 1 MiB and 65,536 rows. The kernel checks terms with only `propext`, `Classical.choice` and `Quot.sound` allowed as axioms. Lean 4.36.0 and 4.37.1 have these three and `sorryAx` for theorems, and no axiom that lets the kernel trust compiled code. The checker has time and memory limits: 35 seconds of processor time and 3072 MB for a check, 120 seconds and 4096 MB for a rule on a [model in several parts](ipfs.md#models-in-several-parts), or 150 seconds and 8192 MB for a proof with [libraries](ipfs.md#libraries-of-theorems). A check has the same limits when it imports what is [kept](ipfs.md#checked-once-then-kept) of such a model or library, and as much more memory as the kept files take. A proof that somebody else published can cost a wallet that much before the answer is UNKNOWN. |
| [IPFS](../src/ipfs.rs) | [HTTPS gateways](ipfs.md#reading-through-https), [a folder of blocks](ipfs.md#blocks-from-a-folder) or Kubo, CIDv1 with SHA-256, DAG-CBOR and raw blocks, zlib compression. Discovery uses the property CID and runtime SHA-256, and [proof indexes](ipfs.md#proof-indexes) selected by CID or secondary IPNS name (1–32, or those named by catalogs). A known proof CID skips the top-level lookup. A missed proof yields UNKNOWN. |
| [Catalogs](../src/catalog.rs) | At most 32 KiB of canonical JSON with nonempty labels up to 63 characters. Local TOML allows 256 KiB. A whole-catalog check requires every rule and runs once per distinct CID. |
| [Domains](../src/domains.rs) | Lowercase ASCII names, DNSLink at `_dnslink.pcc.<domain>` with DNSSEC for adoption and checking, validated locally whichever resolver answers, or onchain ENS contenthash at `pcc.<name>.eth` through a fixed Ethereum mainnet Universal Resolver. |
| [Notices](../src/notices.rs) | At most 32 KiB of canonical JSON about up to 64 models, from the domain of the catalog and from `winterlock.app`, at `_dnslink.notices.pcc.<domain>` with DNSSEC or at `notices.pcc.<name>.eth`. A notice turns PASS and FAIL into UNKNOWN and does nothing else. A copy of a list serves for a day, so a new notice arrives up to a day late, and [whoever blocks the lookup can hide it](notices.md#how-old-a-list-can-be): without a sign for a week, and after that with one line in each result. Whoever can also repeat an old signed DNS answer hides it until that signature expires, and then for this week. |

## What runs on your machine

| Part | What you trust it for |
| --- | --- |
| The [program](../src/) | It reads blocks, chain data and DNS answers, builds the exact statement for Lean and reports the answer. A mistake here can give a wrong verdict. `ethotype evaluate` relies on [its small interpreter](../src/predicate.rs) alone. |
| Its [crates](../Cargo.toml) | zlib, TLS, hashes and signatures, HTTP, JSON and TOML. [Cargo.lock](../Cargo.lock) fixes the version and checksum of each one. |
| The [Lean files](../lean/) in the program | They read the proof, check its axioms and hand it to the kernel. They are part of the program, so nobody can change them on disk. Lean compiles them on your machine, into a private cache. |
| The folder `~/.cache/ethotype-lean` | It holds those compiled files and each [model in several parts and library that the kernel has checked](ipfs.md#checked-once-then-kept). Lean trusts what it imports from there, so whoever can write into this folder can make a check say PASS. Ethotype uses the folder only if it and the folders above it are yours and nobody else can write to them. It compares each file with a SHA-256 that is stored beside it, which finds a damaged file and not one that somebody replaced together with its SHA-256. With `ETHOTYPE_NO_CACHE=1` nothing is read from the folder. |
| The folder `~/.cache/ethotype/notices` | It holds the last [list of notices](notices.md) that each domain published. A check uses a copy from there for a day without asking. Whoever can write into this folder can hide a notice and never make a verdict. Ethotype uses the folder only if it and the folders above it are yours and nobody else can write to them. |
| Lean 4.36.0, and Lean 4.37.1 for a rule on a model in several parts | The kernel of the [version for this rule](#versions-of-lean) decides whether a proof is valid. The program compares the official release with a checksum before it unpacks it. If Elan already has this version, the program uses that copy as it is. |
| The npm package | GitHub builds the program from the public source, tests it on each platform and publishes the same files. You can also [build it yourself](install.md#without-nodejs). |

Proofs and gateways need no trust, because the program checks everything that they deliver. A catalog decides which rule a name stands for, so read the rule.

## Versions of Lean

This version of Ethotype has two versions of Lean. The model of a rule says which one checks the rule and its proofs. No setting changes that, and neither does what is installed on your machine.

| Model of the rule | Lean |
| --- | --- |
| Bytecode, ExitModel and every other model in one or two blocks, `pcc-ndjson-zlib-v0` | 4.36.0 |
| A [model in several parts](ipfs.md#models-in-several-parts), `pcc-ndjson-zlib-v1` | 4.37.1, which its index names |

Ethotype installs each version when a check first needs it. Both run the same [Lean files](../lean/) of the checker. Each compiles its own copy of them, and neither reads what the other has compiled.

A model in one or two blocks repeats what it uses of Lean's own library, and its index names no Lean. What it repeats must be exactly what the Lean that checks it declares, and a proof can name more of that library than the model repeats. Lean 4.37.1 declares some of it in another way, for example `WellFounded.fixF`, which ExitModel repeats. It would answer UNKNOWN for proofs that Lean 4.36.0 accepts. So these rules stay with Lean 4.36.0, and published ones keep their CIDs, their proofs and their verdicts.

A model in several parts leaves out what `Init` and `Std` declare. Its index names the Lean whose `Init` and `Std` it means, and the CID of the rule covers that. So every wallet that gives a verdict on such a rule has read the same definitions. A wallet without this Lean answers UNKNOWN and names the version that the model needs. It never tries another one. The same definitions for another Lean are another model. Rules on it have other CIDs and need proofs of their own.

A version of Ethotype reads the Lean versions that its documentation names. A later one can have others, and it is open how long it keeps those that are here. No published CID changes with that. A rule whose Lean is gone gets UNKNOWN there, and a version of Ethotype that has its Lean still checks it.

## Cost of large runtimes

The [boundary test](../tests/lean/test-runtime) proves a claim over a 24 KiB input and rejects a one-byte change. Evidence binds the exact byte length and SHA-256 digest. A proof row `r` refers to the integer reconstructed from the verifier's own bytes. Predicates cannot use this reference.

| Same boundary test | Raw | zlib |
| --- | ---: | ---: |
| Previous repeated decimal runtime | 119,068 B | 57,323 B |
| Digest and local runtime reference | 765 B | 388 B |

This fixture deliberately mentions the whole runtime in its proof. Larger proofs dominated by other terms see smaller savings. The decompressed proof is limited to 1 MiB.

## Demo choices

The [integration fixture](../tests/integration/e2e.py) selects three controllers and two deadlines, 0 and 48 hours. Other deadlines go in the author's Lean file. The [local payments demo](https://github.com/johba37/proof-carrying-contracts/blob/35af92bce5e5a226d4bce829ecc0ef620926923a/docs/payments.md) keeps its 512-byte reader, two signing rules and certificates. Neither fixture selects proofs for the IPFS checker.
