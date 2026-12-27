# Publish a Lean security property

[Try a local proof before publishing](local-proofs.md) · [Inspect and type-check Lean files](lean-env.md)

An organization can publish a rule from its own repository. An account developer imports the rule by CID, then supplies a proof about a specific runtime. The wallet verifies both with Lean's kernel.

```mermaid
flowchart LR
    L["Local Lean file"] --> B["ethotype build"]
    B --> C["ethotype publish"]
    C --> I["Catalog on IPFS"]
    I --> P["Property CID"]
    P --> D["Developer proves it"]
    P --> W["Wallet checks it"]
    D -->|proof via IPFS| W
    R["Runtime from Ethereum"] --> W
```

The [example project](../examples/wallet-rules/) publishes a 48-hour exit rule and a separate restriction on outsider writes. The [StrictExit proof](../examples/strict-exit/Proof.lean) works with the exit rule.

## Create and review a project offline

[Install Ethotype](install.md), then start in a new directory.

```sh
mkdir wallet-rules
cd wallet-rules
ethotype init
```

This creates two files. The catalog label goes in `ethotype.toml`.

```toml
[properties]
size-limit = "SizeLimit.lean"
```

A rule is a definition of type `ByteArray → Prop`. Its name matches the filename.

```lean
def SizeLimit (code : ByteArray) : Prop := code.size < 512
```

Run the following only on trusted local sources. Compiling Lean can execute code.

```sh
reviewed=$(ethotype build)
ethotype list
ethotype show size-limit
ethotype id size-limit
```

The build prints the catalog CID on stdout and the rules and sizes on stderr. It inlines local helpers, exports the predicate as a [table of its terms](format.md#rules), and checks its type and dependencies with the installed kernel. It rejects unfinished terms and unauthorized axioms. Review what the predicate actually says. Lean can also type-check a rule that always returns true. Notation can hide something too, for example an unusual meaning of `<`. `show` then prints the rule a second time with everything spelled out.

Keep one file per property in the project directory. Put small helper definitions in that file. They are written out in the rule, so their names are not part of it. A rule can name everything that Lean's own `Init` and `Std` declare.

### Look at the bytes of a contract

The contract is Lean's own `ByteArray`. `code.size` is its length and `code.data.toList` is the list of its bytes. The checker applies the rule to one closed term, the one that Lean itself writes for these bytes:

```lean
ByteArray.mk (@List.toArray UInt8 [b₀, b₁, …])   -- each bᵢ is @OfNat.ofNat UInt8 n (@UInt8.instOfNat n)
```

Every byte of the contract is in the list, leading zero bytes too. `Target.runtime` is this term in a proof.

If a rule asks something about every instruction, walk over the bytes once, by recursion on `code.data.toList`, and do little work for each byte. Do not read by position in a loop: the kernel goes through the whole list each time a rule asks for the length or for a byte by its place, and a contract can have 24,576 bytes. Collect plain numbers with `byte.toNat`. The kernel decides `∀ n ∈ …` quickly over a list of `Nat` and extremely slowly over a list of `UInt8`. [This model](../examples/own-model/Opcodes.lean) does all of that. Its rule about the largest possible contract takes most of the [5,000,000 steps](format.md#limits) that the kernel has for a proof.

## Bring your own definitions

Some rules need more than the bytes, for example a list of all instructions, an interpreter or a larger part of the EVM. Put such definitions into one Lean file and name it at the top of `ethotype.toml`, above `[properties]`. The file must be in the folder of the project.

```toml
model = "Opcodes.lean"
```

Rules and proofs can then `import Opcodes`. New inductive types, structures and recursive functions are fine. Axioms, `sorry` and unsafe code are not. `build` exports what the file defines, and `publish` uploads the export with the rules that use it. This export is the [model](format.md#models) of these rules. It leaves out what `Init` and `Std` declare, because every wallet has them with the same Lean. Notation and tactics stay with you.

Wallets need no update. They fetch the definitions with the rule and check them with Lean's kernel. The CID of the rule covers them and the version of Lean, so any change to a definition gives the rule a new CID. Rules that use none of your definitions keep the CID that they have without the file.

Whoever writes a proof for such a rule needs your Lean file and the same line in their `ethotype.toml`. A model has at most 96 MiB of text in sixteen compressed blocks of 1 MiB. `build` cuts it for you.

[This example](../examples/own-model/) asks whether a contract is free of instructions that run foreign code. The [exit model](../examples/wallet-rules/Exit.lean) is a small interpreter for a wallet that can change its implementation.

## Publish the reviewed build

Use a [running Kubo node](catalogs.md#publish-from-a-shared-node). In the author project, run

```sh
catalog=$(ethotype publish --expect "$reviewed" --domain example.org)
ethotype list "$catalog"
```

Replace the example domain with yours or omit `--domain`. The CLI prints the DNSLink or ENS record for the owner to set. It pins the catalog, roots, predicate tables and each required model once. It checks every predicate before pinning. Changing the source files requires another build. `--expect` refuses publication if the catalog CID differs from the one you reviewed.

Commit the Lean sources and `ethotype.toml`. The local `.ethotype-build.json` is disposable. Ethotype only uses one that you built yourself on this machine, because a copied one could contain other rules than the sources. Source files, filenames and the build cache stay local. The published expressions reveal the logic of the rules.

## Prove and verify

A developer can inspect that predicate from the catalog CID alone. `fetch --predicate` writes its table. `fetch --definitions` writes the text of its model, which is empty for a rule that needs no definitions of its own.

```sh
ethotype show "$catalog/size-limit"
ethotype fetch --predicate "$catalog/size-limit" > size-limit.expr
ethotype fetch --definitions "$catalog/size-limit" > model.ndjson
```

For a runtime shorter than 512 bytes, the developer's local `Proof.lean` can be this small.

```lean
import Target

theorem certificate : Target.property Target.runtime := by
  unfold Target.property
  decide +kernel
```

```sh
# Developer
proof=$(ethotype publish proof "$catalog/size-limit" runtime.hex --lean Proof.lean)

# Wallet
ethotype check "$catalog/size-limit" "$address" --proof "$proof"
```

To publish many proofs under one stable name, set up a [proof index](ipfs.md#proof-indexes). Readers can then omit `--proof`.

The developer can also prove the negation with `¬ Target.property Target.runtime`. The wallet reconstructs the exact target from the selected predicate and Ethereum bytecode. It kernel-checks the downloaded data without compiling the author's or developer's source. A valid refutation yields FAIL. Unavailable or rejected evidence yields UNKNOWN.

If the rule has a `match`, its table has that written out as the `casesOn` of the type. Lean can then report a type mismatch between a theorem about your rule and `Target.property Target.runtime`, although both say the same. Its elaborator keeps a `match` folded, and the kernel does not. Ethotype compiles a proof with such a mismatch once more without that folding and tells you so, and the kernel checks the result like every proof. For your editor, put `set_option smartUnfolding false in` before the theorem. Or state it in the rule's own words, as in `theorem certificate : MyRule Target.runtime := …`. Then only the kernel compares the theorem with the table.

## Rules with types of their own

A rule can use a structure or an inductive type that its own file declares. Its table then [brings the type](format.md#types-that-a-rule-brings) under a name that is the SHA-256 of its shape.

```lean
-- Three.lean
structure Fits (code : ByteArray) (n : Nat) : Prop where
  sized : code.size = n
  small : n < 10

def Three (code : ByteArray) : Prop := Fits code 3
```

The table has none of the names `Fits`, `mk`, `sized` and `small`. Another author who writes the same structure with other names gets the same table and the same CID. That holds for the term that Lean makes of your source. A tactic inside a rule can look at names while it makes one: `simp [Nat.add_comm]` puts summands in the order of their names, for example, so its proof differs after a renaming, and with it the table. Keep proofs out of the statement of a rule where you can. A type with universe parameters cannot be brought yet, and types that refer to each other are named together, in the order in which you declare them.

`ethotype build`, `show` and `publish` work for such a rule as for any other. `show` prints the types under short names. A proof needs a [library](#proofs-with-a-library) that declares the types once more, and a project cannot name a library yet. So `ethotype prove` refuses these rules, and the proof takes the lower-level tools below. If you want to stay with `ethotype prove`, declare the type in the file of [your own definitions](#bring-your-own-definitions). The rule then names it as a part of the model, under your name for it.

The file of the library can use any names for the types. Write the library with `--for TABLE`: your types that have the shapes of the rule's types are then written as those, with their constructors and recursors. In a proof, `Target.property` is the rule with your types, so a theorem about your own structure proves it.

```lean
-- Lemmas.lean
structure Lemmas.Fits (code : ByteArray) (n : Nat) : Prop where
  sized : code.size = n
  small : n < 10

theorem Lemmas.fits (code : ByteArray) (h : code.size = 3) : Lemmas.Fits code 3 := ⟨h, by decide⟩
```

```lean
-- Proof.lean
import Target
import Lemmas

theorem certificate : Target.property Target.runtime := Lemmas.fits _ (by decide)
```

```sh
echo 60f400 > runtime.hex
ethotype lean-export --author Three.lean three.expr
ethotype lean-export --define-library Lemmas.lean lemmas.ndjson --for three.expr Lemmas.fits
ethotype lean-export --library Lemmas.lean lemmas.ndjson three.expr runtime.hex Proof.lean proof.pcc
ethotype lean-check --library lemmas.ndjson verify three.expr runtime.hex proof.pcc
```

Each of the last two commands prints PASS. `lean-export --author` also writes your names to `three.expr.names`, a file beside the table that is no part of the rule.

A library on such a library finds the types below it and needs no `--for` for them. A type that the model or a library below declares under its own name is never a type of the rule, even if it has the same shape.

If two of your types have the same shape, both are one type of the rule. `Target.property` then says for both of them the one from the uppermost library, and of two in one file the one whose name comes first in the alphabet, so a proof may have to build the other one anew. If a type has a field of each of the two, and the rule goes on into both fields, no single name fits. Ethotype then asks you to declare one type for both in the library.

## Proofs with a library

A proof table holds 1 MiB. A proof about a real contract in a large model needs more: lemmas about the model, and definitions that only proofs use. They go into a [library](format.md#libraries), which the proof names by its CID. Neither `ethotype.toml` nor `ethotype publish proof` writes one yet. The lower-level tools do, from trusted local sources:

```sh
# The model as text, and the lemmas that a proof needs. Name the theorems. What they use comes along.
ethotype lean-export --define Model.lean model.ndjson
ethotype lean-export --model Model.lean model.ndjson --define-library Lemmas.lean lemmas.ndjson Lemmas.sized Lemmas.other

# The blocks to pin: parts/part-00.zlib, … and parts/library.cbor. Prints the CID of the library.
model=$(ethotype lean-export --cut model.ndjson model-parts)
ethotype lean-export --cut lemmas.ndjson parts "$model"

# A proof that imports Lemmas.lean, and the check that a wallet's Lean runs.
ethotype lean-export --model Model.lean model.ndjson --library Lemmas.lean lemmas.ndjson rule.expr runtime.hex Proof.lean proof.pcc
ethotype lean-check --model model.ndjson --library lemmas.ndjson verify rule.expr runtime.hex proof.pcc
```

`Lemmas.lean` imports the model file, and `Proof.lean` imports `Target` and `Lemmas`. The library gets the named declarations and everything that they use, with the proofs of the theorems, and leaves out what the model and `Init` and `Std` declare. For a rule without definitions of its own, leave out `--model` and its two files. For a second library on the first, repeat `--library SOURCE TEXT` in order, and give `--cut` the CID of the library below. Four are the most.

A library declares only names that are new, so keep its names apart from those of the model. It has no axiom and nothing that Lean compiles without the kernel: `sorry`, `native_decide`, `partial` and `unsafe` definitions and `opaque` constants stay out. The tools refuse most of this when they write the library, and the wallet refuses a proof that uses the rest.

`proof.pcc` is the text of the proof. A wallet takes it compressed with zlib, as a file or as a raw block: pin that block and the blocks of the library on your node and give the wallet the CID with `--proof`. No command adds such a proof to a [proof index](ipfs.md#proof-indexes) yet.

A proof with a library can have [premises](#compose-proofs) too. Name the contract and the rule of each one at the end of the command, for example `… Proof.lean proof.pcc 0 small.expr 1 owned.expr`. All proofs that belong together must have their libraries on one chain, each resting on the one before. Otherwise a wallet answers UNKNOWN.

## Add deployment or wallet inputs

Declare up to eight distinct sources. For each scalar source, append a `Nat` argument to the Lean definition after the contract, in the same order. Scalar values are unsigned 256-bit integers. The [owner example](../examples/owner-check/) includes the full project and a reusable developer proof.

```toml
[properties]
owner-check = { file = "OwnerCheck.lean", inputs = ["storage:0", "wallet:owner"] }
```

| Source | Supplied by |
| --- | --- |
| `storage:0` | RPC storage word at the selected contract and block. Use a decimal slot index. |
| `wallet:owner` | Wallet via `--input owner=VALUE`. Use a public value in decimal or 0x hex. |
| `address` | The deployed address being checked |
| `chainid` | The chain ID reported by the configured RPC |

The property CID commits to the source list and its order. Concrete values stay out of IPFS discovery and publication. A check of a file can only take wallet inputs. Chain inputs require a deployed address. Supply each wallet label once. For catalog checks supply the union of the required wallet labels.

The developer defines `evaluate` with the same extra arguments and a Boolean result. The certificate proves the equivalence for all input values. The proof is reusable for every deployment with that exact runtime. The wallet verifies the proof on each check and kernel-checks the result for its actual inputs. The CLI currently performs both steps locally, without a verification cache.

### Prove a rule for some inputs only

The equivalence can be out of reach: for every input that breaks the rule, it needs an execution that shows this. Then prove only that the rule holds for some inputs, and write them as a condition of the theorem. This is a one-way proof.

```lean
-- HasRoom.lean
def HasRoom (code : ByteArray) (reserve limit : Nat) : Prop :=
  code.size + reserve ≤ limit
```

```toml
# ethotype.toml
[properties]
has-room = { file = "HasRoom.lean", inputs = ["wallet:reserve", "wallet:limit"] }

[contracts.three]
code = "three.hex"
proofs = ["ThreeHasRoom.lean"]
```

```lean
-- ThreeHasRoom.lean
import HasRoom
import Ethotype.Three

theorem Three.has_room (reserve limit : Nat) (covered : reserve ≤ 100 ∧ limit = 24576) :
    HasRoom Three.code reserve limit := by
  have ⟨small, same⟩ := covered
  show 3 + reserve ≤ limit
  omega
```

```sh
echo 60f400 > three.hex
ethotype prove has-room three.hex
ethotype check has-room three.hex --input reserve=50 --input limit=24576
ethotype check has-room three.hex --input reserve=50 --input limit=30000
```

`ethotype prove` and `ethotype build` recognise the form and say which kind of proof it is. The first check answers PASS. The second one answers UNKNOWN, although the rule holds there too: this proof does not cover the limit 30000. Wallets never get FAIL from a one-way proof, so prefer the equivalence where you can prove it: a theorem that says `HasRoom Three.code reserve limit ↔ …`. A proof index keeps one proof for each rule and contract, so a one-way proof replaces an equivalence that you published there before.

A one-way proof is for a rule with inputs. It can have [premises](#compose-proofs) of its own, and it cannot be one: a premise is a fact, without any condition on inputs. `ethotype prepare` refuses a one-way proof.

## Compose proofs

The wallet's property defines what to read. A developer can prove that property by combining claims about the target and any declared code inputs.

```toml
[properties]
owner-only = { file = "OwnerOnly.lean", inputs = ["code:1", "storage:0", "wallet:owner"] }
```

```sh
ethotype publish proof "$owner_only" Proxy.hex --lean Link.lean --using "0:$delegates" "1:$guarded"
```

The number before each property selects a contract. **0** means the target. **1** means the first code input, **2** the second, and so on. These are positions in the input list, independent of storage slot numbers. The order of the arguments after `--using` gives the Lean names `Target.p0`, `Target.p1`, etc. Several claims can use the same contract.

Declare all code inputs first. Each uses one of eight available sources and supplies one `ByteArray` argument. The wallet reads each pointer and runtime at the same block hash.

| Source | Where the wallet looks |
| --- | --- |
| `code:7` | Read slot 7 on the target, then fetch the code at that address. |
| `code:7/2` | Read slot 2 on the contract found through slot 7. Declare `code:7` first. |
| `storage:2` | Read a scalar word from the original target. |

A premise on subject 1 with its own `code:2` input needs the path `code:7/2` in the example above. Ethotype derives that mapping automatically. A delegate call using the original target's storage needs a path from the target.

Write the [theorem](../examples/composition/Link.lean) with one `ByteArray` argument per code input, then the premise proofs in order, then any scalar arguments. With scalar arguments, prove the equivalence to `evaluate` or [one direction of it](#prove-a-rule-for-some-inputs-only) for every value. Without them, [prove the conclusion or its negation directly](../examples/graph/Safe.lean). A proof can use up to 8 premises. Each premise says that its rule holds, and it can itself be proved from premises. A rule with scalar inputs cannot be a premise. All rules of one graph have the same model, so use one `ethotype.toml` for them or name the same file. See the [complete graph example](../examples/graph/) and [limits](format.md#limits).

## Test on a private network

From the full checkout, run `tools/test flow/author` with the [local demo dependencies](ipfs.md#run-the-whole-exchange-locally). It builds with IPFS disabled, uses three independent Kubo stores, verifies a deployed controller, and deliberately advertises the same proof against a stricter property.

## Identity

The CID of a rule is the CID of a small [DAG-CBOR block](format.md#rules) that links the model and the table of the rule. The label belongs to the catalog. Changing the label preserves the property CID and changes the catalog CID. To publish just one rule, run `ethotype publish property size-limit`. It returns the same CID as `ethotype id size-limit`. Two rules that produce different expression tables have different CIDs, even if they are mathematically equivalent.

For a real example, see [RightToExit.lean](../examples/wallet-rules/RightToExit.lean). The time limit is part of the predicate. The wallet applies every predicate to the deployed bytes in exactly the same way. See [the assumptions shared by all rules](assumptions.md).
