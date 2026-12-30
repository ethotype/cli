# Write a rule and prove it

[Try a local proof first](local-proofs.md) · [Read the statement of a rule](lean-env.md) · [The formats](format.md)

An organization can publish a rule from its own repository. The developer of an account proves it for the bytes of a contract. The wallet checks both with Lean's kernel.

```mermaid
flowchart LR
    L["Lean files and ethotype.toml"] --> B["ethotype build"]
    B --> C["ethotype publish"]
    C --> I["Document, rules and proofs on IPFS"]
    I --> D["ethotype init RULE<br>Somebody else proves it"]
    D -->|proof via IPFS| W
    I --> W["Wallet checks it"]
    R["Runtime from Ethereum"] --> W
```

## Create and review a project offline

[Install Ethotype](install.md), then start in a new directory.

```sh
mkdir wallet-rules
cd wallet-rules
ethotype init
```

This creates `ethotype.toml` and a first rule. The name of a rule stands before its file. [Project layout](project.md) lists every file of a project.

```toml
[properties]
size-limit = "SizeLimit.lean"
```

A rule is a definition of type `ByteArray → Prop`. Its name matches the filename.

```lean
def SizeLimit (code : ByteArray) : Prop := code.size < 512
```

Run the following only on Lean files that you trust. Lean can run code while it compiles a file.

```sh
reviewed=$(ethotype build)
ethotype list
ethotype show size-limit
ethotype id size-limit
```

`build` compiles what `ethotype.toml` names, writes each rule as a [table of its terms](https://github.com/ethotype/protocol/blob/main/Ethotype/Table.lean) and lets the installed kernel check it. It prints every rule that is new or has changed as its table says it, then the CIDs and sizes, and on stdout the CID of the [document](catalogs.md) that `publish` would send. It refuses unfinished terms and further axioms. Review what the rule really says. Lean also accepts a rule that is always true. Notation can hide something too, for example an unusual meaning of `<`. `show` then prints the rule a second time with everything spelled out.

Keep one file per rule. Put small helper definitions in that file. They are written out in the rule, so their names are not part of it. `build` puts the names into [a block of their own](https://github.com/ethotype/protocol/blob/main/Ethotype/Labels.lean), which the document names beside the rule. So `ethotype show` prints your definitions as you wrote them, for you and for everybody who reads it from your domain or document, and another name changes no CID but that of the document. Only names of ASCII letters are shown. A rule can name everything that Lean's own `Init` and `Std` declare. If one theorem imports several of your rules, and two of these files have a helper of the same name, make the helpers `private`. That changes no CID.

A folder that you have cloned or got from somebody else is not built until you run `ethotype build` or `ethotype prove` there yourself. `show`, `check`, `id` and `publish` stop with a message until then.

### Look at the bytes of a contract

The contract is Lean's own `ByteArray`. `code.size` is its length and `code.data.toList` is the list of its bytes. A rule without [definitions of your own](#bring-your-own-definitions) reads them like this. With such definitions, they read the bytes and the rule does not. The checker applies the rule to one closed term, the one that Lean itself writes for these bytes:

```lean
ByteArray.mk (@List.toArray UInt8 [b₀, b₁, …])   -- each bᵢ is @OfNat.ofNat UInt8 n (@UInt8.instOfNat n)
```

Every byte of the contract is in the list, leading zero bytes too. In a proof, `NAME.code` is this term for the contract `NAME`.

If a rule asks something about every instruction, walk over the bytes once, by recursion on `code.data.toList`, and do little work for each byte. Do not read by position in a loop: the kernel goes through the whole list each time a rule asks for the length or for a byte by its place, and a contract can have 24,576 bytes. Collect plain numbers with `byte.toNat`. The kernel decides `∀ n ∈ …` quickly over a list of `Nat` and extremely slowly over a list of `UInt8`. [This model](../examples/own-model/Opcodes.lean) does all of that. Its rule about the largest possible contract takes most of the [5,000,000 steps](format.md#limits) that the kernel has for a proof.

## Prove a rule for a contract

```sh
echo 0x00 > stop.hex
ethotype prove size-limit stop.hex
```

`prove` adds the contract to `ethotype.toml`, creates a first theorem and checks its proof. You can write all of that yourself too.

```toml
[contracts.stop]
code = "stop.hex"
proofs = ["StopSizeLimit.lean"]
```

```lean
import SizeLimit
import Ethotype.Stop

theorem Stop.size_limit : SizeLimit Stop.code := by
  unfold SizeLimit
  decide +kernel
```

`build` writes a Lean file for each contract into the folder `Ethotype`. A contract called `my-token` is `Ethotype.MyToken`, and its bytes are `MyToken.code`. The theorem can have any name. If a file has several theorems about one rule, name the one to publish: `{ file = "Stop.lean", theorem = "Stop.size_limit" }`.

`build` checks all proofs of the project, and `prove` checks one. In both cases Ethotype writes a proof from your theorem, and then the check of a wallet decides, from the blocks that would be published. How your theorem is read decides nothing.

The theorem can say one of these things. `Rule` is the name of the rule's definition and `T.code` a contract.

| Theorem | What a check answers |
| --- | --- |
| `Rule T.code` | PASS |
| `¬ Rule T.code` | FAIL |
| `(x y : Nat) : Rule T.code x y ↔ …` | PASS or FAIL for all [values of the inputs](#add-deployment-or-wallet-inputs) |
| `(x y : Nat) (h : …) : Rule T.code x y` | PASS where the condition holds, and UNKNOWN [for all other values](#prove-a-rule-for-some-inputs-only) |
| `(other : ByteArray) (h : Guarded other) : Rule T.code other` | The same, once somebody has proved [the premise](#compose-proofs) |

The conditions must be ones that Lean can decide, or a function with the result `Bool`, as in `test x y = true`.

A proof holds at most 1 MiB. Every definition and lemma that it uses beyond Lean's own is written out in it, unless the project has a library.

### Share lemmas in a library

Name the modules with lemmas for all contracts at the top of `ethotype.toml`. A folder stands for all Lean files in it and for the file with its name beside it, so `Lemmas` is `Lemmas/…` and `Lemmas.lean`.

```toml
library = ["Lemmas", "kit"]
```

They become a [library](https://github.com/ethotype/protocol/blob/main/Ethotype/Model.lean), which proofs name by its CID. With one, the theorems about each contract go into a further small library on it, so the size of a proof stays small whatever it uses. `build` prints how much of each [limit](format.md#limits) a library and a proof take. A library declares definitions and theorems, and no notation and no tactic: these are for authors only. `sorry`, `native_decide`, `partial` and `unsafe` definitions and `opaque` constants stay out too. `build` names what it had to leave out.

## Bring your own definitions

Some rules need more than the bytes, for example a list of all instructions, an interpreter or a larger part of the EVM. Put such definitions into modules of their own and name them above `[properties]`.

```toml
model = ["Opcodes"]
```

Rules, libraries and proofs can then `import Opcodes`. New inductive types, structures and recursive functions are fine. Axioms, `sorry` and unsafe code are not, and no name has a line break or another control character. `build` writes what these modules define into a [model](https://github.com/ethotype/protocol/blob/main/Ethotype/Model.lean), and `publish` sends it with the rules that use it. It leaves out what `Init` and `Std` declare, because every wallet has them with the same Lean. Notation and tactics stay with you.

A rule means what it says on the text of its model, because a wallet has nothing else. So `build` compiles each rule against that text too, and refuses one that your modules read differently, for example through a notation or an instance that the text lacks. The message shows both readings.

### Only the model reads code

A rule that uses your definitions leaves the bytes of the contract to them. It can compare code with `=` and hand it to a definition of the model. It cannot use `code.size`, `code.data` or any other name that Lean itself has for a `ByteArray`. That includes `code == other` and `if code = other then`, which need an instance for `ByteArray`. `build` refuses such a rule and names what it found, and every wallet refuses it too. Put what reads the bytes into the model:

```lean
-- Opcodes.lean, a module of the model
def Opcodes.size (code : ByteArray) : Nat := code.size
```

```lean
-- Small.lean, a rule
import Opcodes
def Small (code : ByteArray) : Prop := Opcodes.size code < 512 ∧ 0x54 ∉ Opcodes.instructions code
```

So everything that a rule assumes about how code is read and run is in its model, and nothing of it hides in the rule. A model is what a publisher names, and where a notice says for which fork it holds. The types that a rule brings are read like the rule. A proof and a library can use every name of Lean.

A rule without definitions of your own is the other case. Its model has no parts, so it has nothing but the bytes and reads them itself. The check asks only for the names of Lean. A definition of the model can still hand out single bytes.

Wallets need no update. They fetch the definitions with the rule and check them with Lean's kernel. The CID of the rule covers them and the version of Lean, so any change to a definition gives the rule a new CID. Rules that use none of your definitions keep the CID that they have without a model. A model has at most 64 MiB of text in sixteen compressed blocks of 1 MiB. `build` cuts it for you.

[This example](../examples/own-model/) asks whether a contract is free of instructions that run foreign code. The [exit model](../examples/wallet-rules/Exit.lean) is a small interpreter for a wallet that can change its implementation.

### Give the model a name

A model has no name of its own, only its CID, and the CID changes with every change to your modules. Say in `ethotype.toml` what you call the model, what it describes and what it leaves out:

```toml
[[models]]
name = "opcodes"
summary = "The length of every instruction of Osaka."
gaps = "It has no interpreter, so it says nothing about what the code does."
```

`build` puts these words into the document, for the model as it is in this build, and `publish` sends them. `ethotype show` then prints them below the CID of the model, for each rule of your document and with your domain. They are [your words](catalogs.md#say-what-a-model-is-called): nobody verifies them, and they change no verdict. Write `gaps` for somebody who has to decide whether a PASS on this model is enough.

### Use Lake and other packages

Definitions and proofs can come from Mathlib or any other package. If the folder has a `lakefile.toml` or a `lakefile.lean`, `build` lets Lake compile the modules that `ethotype.toml` names. Lake comes with a [full installation of Lean](https://lean-lang.org/install). The wallet of a reader needs neither Lake nor your packages: model, library and proofs have everything that they use in them. `publish` also notices a change in a library with a folder of its own and in a package that the lakefile names by a path. For a package from Git, the revision in `lake-manifest.json` counts. [The full EVM examples](../examples/full-model/) are such a project.

### Use a model that somebody has published

A model or a library can also be a CID. A published library needs the CID of its model too.

```toml
model = "bafy…"
library = "bafy…"
```

Files then `import Model` and `import Library`. This is how [`ethotype init RULE`](#prove-somebody-elses-rule) sets up a project. Without Lake, the project cannot have files of its own with these two names then. A published model has definitions and types only. It has no `simp` attributes, no notation, no default values of fields and none of the equation lemmas that Lean makes for its own `simp`. If you have the source of the model, name its modules instead. That gives the same CID, and your proofs can use everything in them.

## Publish the build

Use a [running Kubo node](catalogs.md#publish-from-a-shared-node). In the project, run

```sh
document=$(ethotype publish --expect "$reviewed" --domain example.org)
ethotype list "$document"
```

Replace the example domain with yours or omit `--domain`. `publish` sends what the last build has checked: rules, model, libraries, proofs and one [document](catalogs.md) that lists them. It compiles nothing. If a file has changed since the build, or a proof has not passed, it sends nothing and says so. `--expect` refuses a build other than the one you reviewed.

The runtime code of each contract with a proof goes along. A document and a proof name a contract by its hash, so [whoever finds the proof can check it](ipfs.md#get-a-contract-by-its-hash) without an address. Before anything is sent, `publish` prints the name, the size and the CID of each one. The code of a contract without a proof stays with you.

For a contract that is not released yet, `ethotype publish --without-code` leaves the code out. This hides less than its name says. A library and a proof are about the code, so they can contain it all the same, in whole or in part. From the published library of WETH9, for example, one definition gives all 3,124 bytes back. Nothing that is published can be taken back. If nobody may see the code yet, publish nothing about it before the release.

With `--domain`, the new document also keeps [what else the domain publishes](catalogs.md#what-a-command-changes-and-what-it-keeps), and the command prints [the one record to set](catalogs.md#name-the-document-in-your-domain). It then prints the CID of this document, which differs from that of the build if the domain has more. The first publication for a domain can need `--first`.

Anybody can now check the contracts of the project with the document alone.

```sh
ethotype check "$document/size-limit" stop.hex
```

A new rule or a new proof gives a new document and a new record. Without a domain, or if the record should not change for each proof, [send the proofs to an indexer](ipfs.md#list-your-proofs).

Commit the Lean files, the runtime files and `ethotype.toml`. The folders `.ethotype` and `Ethotype` can be built again at any time, and Git ignores them. File names stay local. The published terms reveal the logic of the rules, and a library has the names of its lemmas. A library or a proof can also contain the code of a contract, and without `--without-code` the code itself is published.

## Prove somebody else's rule

In a new directory, name the rule and your contract.

```sh
ethotype init example.org/size-limit
ethotype prove size-limit runtime.hex
```

`init` takes DOMAIN/NAME, CID/NAME with the CID of a document, or the CID of a rule. It fetches the rule, its model and the library that other proofs of this rule share, if the document leads to one, and names all of them in `ethotype.toml` by their CIDs. `ethotype show` prints the rule. `prove` writes a first theorem. If Lean cannot compute the answer, it says which file to edit. In your theorem, `import Ethotype.SizeLimit` gives you the rule, `import Model` its definitions and `import Library` the lemmas. If the publisher has [names](https://github.com/ethotype/protocol/blob/main/Ethotype/Labels.lean) for the rule, the entry in `ethotype.toml` has their CID, and a helper `small` of the author is `SizeLimit.small` in your theorem.

For a rule on a model of the whole EVM, Lean cannot compute the answer, and the proof is more work. [Write another one](../examples/full-model/README.md#write-another-one) says what such a proof consists of for another contract, and how the lifter writes its first files.

A project of your own can have such a rule beside others: `ethotype prove example.org/size-limit runtime.hex` adds it. Its entry in `ethotype.toml` names the domain as its `source`, so [`outdated` and `update`](catalogs.md#inspect-and-adopt) work for it, and the [notices](notices.md#which-documents-are-read) of the domain count.

`ethotype publish` sends your proof and the code of your contract with a document of your own. Whoever wants to check your contract can use that document. So that everybody finds the proof, [send it to an indexer](ipfs.md#list-your-proofs) with `ethotype publish --to ADDRESS`, or ask the author of the rule to add its CID to their `proofs`.

The wallet builds the statement from the rule that it has chosen and the bytes that it has read from Ethereum. It never compiles a Lean file of yours or of the author of the rule. Evidence that is missing or refused gives UNKNOWN.

If the rule has a `match`, its table has that written out as the `casesOn` of the type. A rule that you import by its CID looks like that too. `cases` and `split` work on it as usual.

## Rules with types of their own

A rule can use a structure or an inductive type that its own file declares. Its table then [brings the type](https://github.com/ethotype/protocol/blob/main/Ethotype/Table.lean) under a name that is the SHA-256 of its shape.

```lean
-- Three.lean
structure Fits (code : ByteArray) (n : Nat) : Prop where
  sized : code.size = n
  small : n < 10

def Three (code : ByteArray) : Prop := Fits code 3
```

A proof builds a value of the type as usual.

```toml
# ethotype.toml
[properties]
three = "Three.lean"

[contracts.tiny]
code = "tiny.hex"
proofs = ["Tiny.lean"]
```

```lean
-- Tiny.lean
import Three
import Ethotype.Tiny

theorem Tiny.three : Three Tiny.code := ⟨rfl, by decide⟩
```

```sh
echo 60f400 > tiny.hex
ethotype build
ethotype check three tiny.hex
```

The table has none of the names `Fits`, `mk`, `sized` and `small`. `show` prints the types under short names. Another author who writes the same structure with other names gets the same table and the same CID. That holds for the term that Lean makes of your source. A tactic inside a rule can look at names while it makes one: `simp [Nat.add_comm]` puts summands in the order of their names, for example, so its proof differs after a renaming, and with it the table. Keep proofs out of the statement of a rule where you can. A type with universe parameters cannot be brought yet, and types that refer to each other are named together, in the order in which you declare them.

If you import such a rule by its CID, its types are `T1`, `T2` and so on below the name of the rule, with the constructors `c0`, `c1` and so on: `Three.T1.c0`.

A library can speak about these types: it imports the file of the rule. If it declares types of the same shape under other names, they are the same types to a wallet. A type that the model or a library below declares under its own name is never a type of the rule, even if it has the same shape.

## Add deployment or wallet inputs

Declare up to eight distinct sources. For each scalar source, append a `Nat` argument to the Lean definition after the contract, in the same order. Scalar values are unsigned 256-bit integers. The [owner example](../examples/owner-check/) includes the full project and a reusable proof.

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

The CID of the rule commits to the source list and its order. Concrete values stay out of IPFS discovery and publication. A check of a file can only take wallet inputs. Chain inputs require a deployed address. Supply each wallet label once. For checks of all rules supply the union of the required wallet labels.

The theorem has one `Nat` argument for each scalar source, and says for which values the rule holds.

```lean
theorem ImmediateExit.owner_check (stored expected : Nat) :
    OwnerCheck ImmediateExit.code stored expected ↔ stored = expected := by
```

It covers all values, so one proof serves every deployment with these bytes. The wallet verifies the proof on each check and lets the kernel compute the right side for its actual values.

### Prove a rule for some inputs only

Such an equivalence can be out of reach: for every input that breaks the rule, it needs an execution that shows this. Then prove only that the rule holds for some inputs, and write them as a condition of the theorem. This is a one-way proof.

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

`ethotype prove` and `ethotype build` recognise the form and say which kind of proof it is. The first check answers PASS. The second one answers UNKNOWN, although the rule holds there too: this proof does not cover the limit 30000. Wallets never get FAIL from a one-way proof, so prefer the equivalence where you can prove it: a theorem that says `HasRoom Three.code reserve limit ↔ …`. A document lists up to four proofs for one rule and contract, so a one-way proof does not replace an equivalence that you published there before.

A one-way proof is for a rule with inputs. It can have [premises](#compose-proofs) of its own, and it cannot be one: a premise is a fact, without any condition on inputs.

## Compose proofs

A rule can read the code of several contracts. A developer proves it from rules about each of them.

```toml
[properties]
delegates = "Delegates.lean"
guarded = "Guarded.lean"
owner-only = { file = "OwnerOnly.lean", inputs = ["code:1", "storage:0", "wallet:owner"] }
```

Declare all code inputs first. Each uses one of eight available sources and supplies one `ByteArray` argument. The wallet reads each pointer and runtime at the same block hash.

| Source | Where the wallet looks |
| --- | --- |
| `code:7` | Read slot 7 on the target, then fetch the code at that address. |
| `code:7/2` | Read slot 2 on the contract found through slot 7. Declare `code:7` first. |
| `storage:2` | Read a scalar word from the original target. |

The theorem has one `ByteArray` argument per code input, and a hypothesis for each fact that it needs about one of the contracts. These are its premises.

```lean
theorem Proxy.owner_only (impl : ByteArray)
    (hp : Delegates Proxy.code) (hi : Guarded impl)
    (owner expected : Nat) :
    OwnerOnly Proxy.code impl owner expected ↔ owner = expected := by
```

A premise is a rule of `ethotype.toml` about the target or one of the code inputs. Its proof can come from your project or from somebody else: a wallet finds it in [the documents that it knows](ipfs.md#where-a-check-looks-for-proofs) by the rule and by the bytes that it has read. So the theorem above holds for every implementation that is `Guarded`, also for a later one.

A premise on the first code input with its own `code:2` input needs the path `code:7/2` in the example above. Ethotype derives that mapping automatically. A delegate call using the original target's storage needs a path from the target.

A proof can have up to 8 premises, and a premise can itself be proved from premises. A rule with scalar inputs cannot be a premise. All rules of one graph have the same model, and all libraries that a check loads rest on one another, so use one project for them or the same model and library. [Prove the conclusion or its negation directly](../examples/graph/SafeA.lean) if the rule has no scalar inputs. See the [composition](../examples/composition/), the [complete graph example](../examples/graph/) and the [limits](format.md#limits).

## Test on a private network

From the full checkout, run `tools/test flow/author` with the [local demo dependencies](ipfs.md#run-the-whole-exchange-locally). It builds with IPFS disabled, uses three independent Kubo stores, verifies a deployed controller, and deliberately advertises the same proof against a stricter property.

## Identity

The CID of a rule is the CID of a small [DAG-CBOR block](https://github.com/ethotype/protocol/blob/main/Ethotype/Rule.lean) that links the model and the table of the rule. The label belongs to the document. Changing the label preserves the CID of the rule and changes that of the document. Two rules that produce different expression tables have different CIDs, even if they are mathematically equivalent.

For a real example, see [RightToExit.lean](../examples/wallet-rules/RightToExit.lean). The time limit is part of the predicate. The wallet applies every predicate to the deployed bytes in exactly the same way. See [the assumptions shared by all rules](assumptions.md).
