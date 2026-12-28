# Formats

This document describes every block and table of Ethotype byte for byte, the order in which a checker works, what it has to refuse, and the limits. It is written for somebody who wants to write a second checker without reading our source. To use Ethotype you need none of it. Start with [IPFS](ipfs.md) or [authoring](authoring.md) instead.

A **rule** is a statement about the bytecode of a contract. A **model** has the definitions that rules use. A **proof** says something about one rule and one contract. A **library** has theorems that proofs use. All of them are data. Nothing in them is ever compiled or run as a program, and only the kernel of Lean decides whether a proof is right.

A checker gets the CID of a rule, the bytes of a contract and values for the inputs of the rule. It answers PASS (the rule holds), FAIL (it does not hold) or UNKNOWN. **Whatever is missing, broken, too large or not written as this document says gives UNKNOWN.** There is no case in which a checker repairs something or guesses.

The [test vectors](#test-vectors) have every example below, and many blocks that a checker must refuse.

## Common rules

**Blocks.** A block is a string of 1 to 1,048,576 bytes that is named by its CID. All CIDs here are CIDv1 with SHA-256, in lowercase base32 without padding, so each has 59 characters. The codec is either raw (`0x55`, the CID begins with `bafkrei`) or DAG-CBOR (`0x71`, it begins with `bafyrei`). A checker computes the SHA-256 of every block that it gets and compares it with the CID. No other spelling of a CID is accepted.

**Links.** A link inside a DAG-CBOR block takes 41 bytes: `d8 2a 58 25 00` and the 36 bytes of the CID, which are `01 55 12 20` or `01 71 12 20` and the SHA-256.

**One spelling.** Every block of links has one spelling. A checker accepts exactly the bytes that this document gives, with the keys in this order, and nothing after them.

**Numbers in text** are decimal, without sign and without leading zeros. `0` is a number, and `00`, `+1` and an empty word are not.

**Compressed blocks** are one complete zlib stream and nothing else. No byte follows the stream, and it does not unpack to nothing. The level of compression is not fixed. The same text compressed in another way is another block with another CID. The tools of Ethotype use level 9 for models and libraries and level 6 for proofs.

**Tables** are UTF-8 text. Every line ends with a line feed, the last one too. The first line is the head, and each further line is a row. Words are separated by exactly one space.

## Rules

### The block of a rule

A rule is named by the CID of a DAG-CBOR block of 99 bytes. It links the model and the table of the rule:

```
a2
  65 "model"      link to a DAG-CBOR block
  69 "predicate"  link to a raw block
```

`bafyreihlb5a4ivymdslp3cegplp5ioauc3fxopvjctzac73e5uwmyoliby` is the rule that the examples below begin with, "the contract has three bytes":

```
a2656d6f64656cd82a582500017112209bfae8b53259295105b214852b20a9da513a60be75b3e124f01acec3e576261b
69707265646963617465d82a582500015512203189bab8284d08221b77db5cac21a3848584d0ae9c9a6f1cdf935955df
a3841b
```

It links the model `bafyreie37lulkmszffiqlmququvsbko2ke5gbptvwpqsj4a2z3b6k5rgdm`, which is the model without parts, and the table `bafkreibrrg5lqkcnbarbw563lswcdi4eqwcnblu4tjxrzx4tlfk57i4edm`:

```
ethotype-rule-v1
c ByteArray
c Eq 1
c Nat
a 1 2
c ByteArray.size
b 0
a 4 5
a 3 6
n 3
a 7 8
l 0 9
```

As a term that is `fun code : ByteArray => Eq.{1} Nat (ByteArray.size code) 3`.

### The head of a table

The head is `ethotype-rule-v1` and then the name of each input, in the order of the arguments. There are at most 8 inputs, and all are different.

| Input | What it is |
| --- | --- |
| `code:SLOT` | The bytecode of another contract. Its address is the word in this storage slot of the contract. |
| `code:SLOT/SLOT` | The bytecode that is found the same way from the contract of the path before the last `/`. A path has at most 8 slots, and `code:` with the path before must be an earlier input. |
| `storage:SLOT` | The word in this storage slot of the contract, as a number. |
| `wallet:NAME` | A number that whoever asks supplies. The name has 1 to 63 lowercase letters, digits and single hyphens between them, begins with a letter and is no CID. |
| `address` | The address of the contract as a number. |
| `chainid` | The number of the chain. |

The word that names another contract must be an address: its first 12 bytes are zero, it is not zero, and it is not the address of the contract that has the slot. A slot is a number below 2^256. All `code:` inputs come before all others. The others are called values here.

The type of a rule follows from its inputs. It takes the contract as a `ByteArray`, one more `ByteArray` for each `code:` input and one `Nat` for each value:

```
ByteArray → ByteArray → … → Nat → … → Prop
```

This rule has two values. It says that the contract and a reserve fit into a limit, `code.size + reserve ≤ limit`, written with `Nat.ble`:

```
ethotype-rule-v1 wallet:reserve wallet:limit
c ByteArray
c Nat
c Eq 1
c Bool
a 2 3
c Nat.ble
c Nat.add
c ByteArray.size
b 2
a 7 8
a 6 9
b 1
a 10 11
a 5 12
b 0
a 13 14
a 4 15
c Bool.true
a 16 17
l 1 18
l 1 19
l 0 20
```

### Rows

A row stands for a term of Lean. Rows are counted from 0, and `x`, `t`, `v`, `b`, `f` below are the numbers of earlier rows. The last row is the rule or the proof.

| Row | Term |
| --- | --- |
| `a f x` | `f` applied to `x` |
| `l t b` | `fun _ : t => b` |
| `p t b` | `(_ : t) → b` |
| `d t v b` | `let _ : t := v; b` |
| `b i` | The variable that is bound `i` binders further out, so `b 0` is the nearest. |
| `c NAME LEVEL…` | The constant with these universe levels. |
| `j NAME i x` | Field `i` of `x`, where `x` has the structure type `NAME`. |
| `n N` | The number `N` as a literal. |
| `s LEVEL` | `Sort LEVEL`, so `s 0` is `Prop`. |
| `r` | The [contract](#the-contract-as-a-term). Only a proof has this row. |
| `t …` | [Types that a rule brings](#types-that-a-rule-brings). Only a rule has this row. |

- A name is written with dots between its parts, like `Nat.le_of_eq`. A part that has only digits is a number. Every other part begins with a letter or `_` and goes on with letters, digits, `_`, `'`, `!`, `?` and subscripts, as an identifier of Lean does.
- Universe levels are numbers. A rule or a proof has no universe variables, no metavariables and no free variables.
- There is no row for a string literal. A string can be in a definition of a model.
- Binders have no names and no kinds. The kernel does not look at them.

### One table for each rule

A rule has one table on its model, so no two CIDs stand for the same rule. The table is what the following gives, and a checker writes it anew and compares every byte.

Write a term by writing its parts first, from left to right in the order of the fields of its row, and then its own row. If the same row is there already, take that one and do not write it again. For a rule, do this for the [types that it brings](#types-that-a-rule-brings), in their order. For each row `t` write the terms in its fields from left to right and then the row `t` itself. Then write the rule. Its last row must be new.

So a table has no row twice and no row that nothing uses. Proofs need no such spelling. A proof can have any rows that make sense, because its CID means nothing beyond itself.

### Names that a rule can use

Each `c` and `j` of a rule names something that its model declares, that the modules `Init` and `Std` of the [Lean of the model](#models) declare, or that is of a type that the rule itself brings. That holds for every row. A rule never names a library.

### Types that a rule brings

A rule can use a definition of its author in the term itself. It writes the body in its place. A structure or an inductive type has no body that could be written out, so a rule brings such a type along. This is the rule `bafyreifz5b6rvdgdq7z6gj7um73eti745it3dmhemsl6k7q2anc5uix4ky`. Its author wrote it with a structure `Fits (code : ByteArray) (n : Nat) : Prop` with the two fields `code.size = n` and `n < 10`:

```
ethotype-rule-v1
c ByteArray
c Nat
s 0
p 1 2
p 0 3
c Eq 1
a 5 1
c ByteArray.size
b 1
a 7 8
a 6 9
b 0
a 10 11
c LT.lt 0
a 13 1
c instLTNat
a 14 15
a 16 8
c OfNat.ofNat 0
a 18 1
n 10
a 19 20
c instOfNatNat
a 22 20
a 21 23
a 17 24
c Rule.te15f7d5560463563eec6030b642a1c423682b74789f120aa4f93788817341e6c
b 3
a 26 27
b 2
a 28 29
p 25 30
p 12 31
p 1 32
p 0 33
t 2 e15f7d5560463563eec6030b642a1c423682b74789f120aa4f93788817341e6c 4 34
a 26 11
n 3
a 19 37
a 22 37
a 38 39
a 36 40
l 0 41
```

The row `t` declares the types:

```
t PARAMS DIGITS TYPE CONSTRUCTOR… / DIGITS TYPE CONSTRUCTOR… / …
```

`PARAMS` is the number of parameters, at most 255. `DIGITS` are 64 lowercase hex digits. `TYPE` is the row of the type of the type, and each `CONSTRUCTOR` the row of the type of a constructor. A `/` begins the next one of types that refer to each other. Those are declared in one row. The row declares the type `Rule.t` and the digits, with the constructors `c0`, `c1`, … under it. The kernel adds the recursor `rec` under it. No type here has universe parameters. As a term, a row `t` stands for its first type, and nothing needs that.

**The digits are the SHA-256 of the shape of the types.** The shape is this text, with a line feed after every line:

```
type-v1 PARAMS TYPES
ROW
…
INDICES TYPE CONSTRUCTOR…
…
PLACE
```

`TYPES` is the number of types that are declared together. The rows are those of all their terms, written as [above](#one-table-for-each-rule) into one table: for the first type its own type and then those of its constructors, and so on for the further types. The types themselves have no name yet, so in place of a row `c` for the i-th of them there is the row `m i`, counted from 0. After the rows comes a line for each type with the number of its indices, the row of its type and the rows of its constructors. The last line is the place of the type whose name is computed, counted from 0. For the type above that is:

```
type-v1 2 1
c ByteArray
c Nat
s 0
p 1 2
p 0 3
c Eq 1
a 5 1
c ByteArray.size
b 1
a 7 8
a 6 9
b 0
a 10 11
c LT.lt 0
a 13 1
c instLTNat
a 14 15
a 16 8
c OfNat.ofNat 0
a 18 1
n 10
a 19 20
c instOfNatNat
a 22 20
a 21 23
a 17 24
m 0
b 3
a 26 27
b 2
a 28 29
p 25 30
p 12 31
p 1 32
p 0 33
0 4 34
0
```

So the name covers everything that a type means and nothing that its author chose to call it. A checker lets the kernel add the types, reads the parameters, the indices and the types back from what the kernel has, computes the hash itself and compares it. The number of indices is not in the row `t`. It follows from the type.

- A type can be used by every row after its row `t`, and in its own terms.
- Something of each row `t` must be used, by the rule or by a later row `t`.
- `Rule.t` with 64 hex digits, and every name under it, stands for these types alone.

## Models

### The block of a model

```
a3
  64 "lean"      66 "4.37.1"
  65 "parts"     80 to 90, and a link to a raw block for each part
  68 "encoding"  77 "ethotype-ndjson-zlib-v1"
```

That is 53 bytes and 41 for each part. A model has 0 to 16 parts. `lean` is the version of Lean whose modules `Init` and `Std` the model rests on. A model with another version needs another checker, so the answer is UNKNOWN.

Each release of Ethotype knows exactly one version of Lean, now `4.37.1`. When a release changes to a new Lean, everything is built and published again: the models, with them the libraries and the rules, and then the proofs. The new blocks have new CIDs, because a model names its Lean, and a rule and a library name their model. Only a small proof without a library can come out as the same bytes, and it has to be checked for the new rule all the same. The old blocks stay as they are, and a release with the old Lean still checks them. See [why](assumptions.md#versions-of-lean).

**The model without parts** is what `Init` and `Std` declare and nothing more. It is the model of every rule that needs no definitions of its own:

```
bafyreie37lulkmszffiqlmququvsbko2ke5gbptvwpqsj4a2z3b6k5rgdm
a3646c65616e66342e33372e316570617274738068656e636f64696e67727063632d6e646a736f6e2d7a6c69622d7631
```

### The parts

The parts are one text that is cut at line ends. Each part is compressed by itself. All parts together unpack to at most 67,108,864 bytes, and those of a library that rests on another library to at most 16,777,216. The text alone says where it is cut:

- A part takes whole lines, as long as they have at most 1,048,576 bytes together. A longer line is a part of its own.
- If that gives more than 16 parts, a part takes up to twice as much, then three times, and so on up to five times. The first of these steps that gives 16 parts or fewer counts.

A checker unpacks the parts, cuts the text itself and refuses other cuts. The order of the parts is the order of the text.

### The text

The text is an export of [lean4export](https://github.com/leanprover/lean4export) in its format 3.1. Each line is a JSON object. `bafyreihfnpmyqil3xzd7c3wxuh7egb2hhusq3jnivlnyqqc4vwltgrzhim` is a model with one part, `bafkreiaaa7epfhw6s4gakm3awv7tzznj3zzbzazveicl5tpd3lxmopi66u`. It has one definition, `def Own.limit : Nat := 3`:

```
{"meta":{"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"Own"}}
{"in":2,"str":{"pre":1,"str":"limit"}}
{"in":3,"str":{"pre":0,"str":"Nat"}}
{"const":{"name":3,"us":[]},"ie":0}
{"ie":1,"natVal":"3"}
{"def":{"all":[2],"hints":{"regular":1},"levelParams":[],"name":2,"safety":"safe","type":0,"value":1}}
```

The first line has `meta.format.version`, which must be `3.1.0`. The rows after it declare names, universe levels, terms and constants. The first three get a number, and later rows refer to them by it. A number stands for what the last row before gave it. Fields that are not listed here are not read.

| Row | Meaning |
| --- | --- |
| `{"in":I,"str":{"pre":NAME,"str":TEXT}}` | A name. Name 0 is the empty one. |
| `{"in":I,"num":{"pre":NAME,"i":N}}` | A name whose last part is a number. |
| `{"il":I,"succ":LEVEL}`, `{"il":I,"max":[LEVEL,LEVEL]}`, `{"il":I,"imax":[LEVEL,LEVEL]}`, `{"il":I,"param":NAME}` | A universe level. Level 0 is zero. |
| `{"ie":I,"bvar":N}` | A bound variable. |
| `{"ie":I,"sort":LEVEL}` | A sort. |
| `{"ie":I,"const":{"name":NAME,"us":[LEVEL…]}}` | A constant. |
| `{"ie":I,"app":{"fn":TERM,"arg":TERM}}` | An application. |
| `{"ie":I,"lam":{"name":NAME,"type":TERM,"body":TERM,"binderInfo":KIND}}` | A function. `KIND` is `default`, `implicit`, `strictImplicit` or `instImplicit`. |
| `{"ie":I,"forallE":{…}}` | A function type, with the same fields. |
| `{"ie":I,"letE":{"name":NAME,"type":TERM,"value":TERM,"body":TERM}}` | A `let`. |
| `{"ie":I,"proj":{"typeName":NAME,"idx":N,"struct":TERM}}` | A field of a structure. |
| `{"ie":I,"natVal":"N"}`, `{"ie":I,"strVal":TEXT}` | A number or a string. |
| `{"def":{"name":NAME,"levelParams":[NAME…],"type":TERM,"value":TERM,"hints":HINT,"safety":"safe"}}` | A definition. `HINT` is `"abbrev"`, `"opaque"` or `{"regular":N}`. |
| `{"thm":{"name":NAME,"levelParams":[NAME…],"type":TERM,"value":TERM}}` | A theorem. |
| `{"inductive":{"types":[…],"ctors":[…],"recs":[…]}}` | Types that are declared together, with all of their constructors and recursors. Each entry has `name`, `levelParams`, `type` and `isUnsafe`. A type has `numParams` and its constructors as `ctors` too. |

### What a checker does with a text

It gives every declaration to the kernel, in the order of the text, on top of `Init` and `Std`. It refuses the text if one of these does not hold:

- The kernel accepts every declaration.
- The text has at least one declaration. A text without one would be a second model without parts.
- No declaration is an axiom, an opaque constant or a quotient, none is unsafe or partial, and there is no other kind of declaration than those in the table.
- Every declared name is new. It is not declared in `Init`, in `Std` or earlier in the text. It is not the empty name, and it does not begin with `_ethotype`. A checker uses those names itself.
- Lean has more modules than `Init` and `Std`, and our checker imports some of them for itself. A text can declare one of their names only as it is there, because whoever reads a rule may know the name from Lean. A checker that knows other modules has no other verdict. It only refuses other texts.
- No name is that of a [type by its shape](#types-that-a-rule-brings), or is under one. A library may declare these, a model may not.
- For an inductive type, the constructors and recursors that the text lists are those that the kernel derives, with the same types, and none is missing. The recursors of nested types, `rec_1` and so on, are listed too.
- Every constant that a term of the text names is declared, below or in the text.

A rule can use every name that the text declares, not only some that are marked.

## Libraries

A library is a text like that of a model, with theorems and definitions for proofs. It rests on a model or on another library:

```
a3
  64 "base"      link to a DAG-CBOR block, a model or a library
  65 "parts"     81 to 90, and a link to a raw block for each part
  68 "encoding"  77 "ethotype-ndjson-zlib-v1"
```

That is 87 bytes and 41 for each part. A library has 1 to 16 parts, cut and compressed like those of a model. `bafyreiawqq4eoa6e4e77iaaywplyuzcrd6rzct3ewtj62h474kbhhxdpyq` is a library with one theorem:

```
a36462617365d82a5825000171122084c7ea31cbce9b8acdd409d38157606d965465bd1a935cf50c868fc96f4a46f865
706172747381d82a5825000155122019156931487900a715ca57a1877ef2ea8c14c59e768ff91a6ef8f7779efd63bf68
656e636f64696e67776574686f747970652d6e646a736f6e2d7a6c69622d7631
```

It rests on `bafyreieey7vdds6otofm3vaj2oavoydnszkglpi2snopkdegr7ew6ssg7a`, and that one rests on the model without parts. Its text is:

```
{"meta":{"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"Top"}}
{"in":2,"str":{"pre":1,"str":"sized"}}
{"in":3,"str":{"pre":0,"str":"x"}}
{"in":4,"str":{"pre":0,"str":"ByteArray"}}
{"const":{"name":4,"us":[]},"ie":0}
{"in":5,"str":{"pre":0,"str":"Eq"}}
{"il":1,"succ":0}
{"const":{"name":5,"us":[1]},"ie":1}
{"in":6,"str":{"pre":0,"str":"Nat"}}
{"const":{"name":6,"us":[]},"ie":2}
{"app":{"arg":2,"fn":1},"ie":3}
{"in":7,"str":{"pre":4,"str":"size"}}
{"const":{"name":7,"us":[]},"ie":4}
{"bvar":0,"ie":5}
{"app":{"arg":5,"fn":4},"ie":6}
{"app":{"arg":6,"fn":3},"ie":7}
{"ie":8,"natVal":"3"}
{"app":{"arg":8,"fn":7},"ie":9}
{"bvar":1,"ie":10}
{"app":{"arg":10,"fn":4},"ie":11}
{"app":{"arg":11,"fn":3},"ie":12}
{"app":{"arg":8,"fn":12},"ie":13}
{"forallE":{"binderInfo":"default","body":13,"name":3,"type":9},"ie":14}
{"forallE":{"binderInfo":"default","body":14,"name":3,"type":0},"ie":15}
{"in":8,"str":{"pre":0,"str":"Low"}}
{"in":9,"str":{"pre":8,"str":"sized"}}
{"const":{"name":9,"us":[]},"ie":16}
{"thm":{"all":[2],"levelParams":[],"name":2,"type":15,"value":16}}
```

What was said about [the text of a model](#what-a-checker-does-with-a-text) holds for a library too, with two differences:

- "Below" is everything that the library rests on: `Init`, `Std`, the model and the libraries under it. So a library can add names, and it cannot change what a rule means.
- A library may declare a type by its shape, so that its theorems can speak about the types of a rule. The name must be the hash of the shape, and the constructors must be `c0`, `c1`, … The declaration is a row `inductive`, and no definition or theorem has a name under that of such a type. The kernel derives the recursors.

A library can name the axiom `sorryAx`, which Lean uses for an unfinished proof. That alone is no reason to refuse it. A proof that rests on such a theorem is refused.

## Proofs

A proof is a raw block, a compressed table. The table `bafkreigmbylmcnjk4ruv6lcmvcykzrvyerdpe6oupwf6nr5tvhvlc3kad4` proves the rule about three bytes for the contract `60f400`:

```
ethotype-proof-v1 PASS bafyreiex7edlt6fxq4guyz623wgwsmunjknwlokotkhwo4bsdcqerxxki4 3 480c18dd5a91639a76603eca4864f973e25e2aa031568d9bc4c1818addc95af9 - -
c Eq.refl 1
c Nat
a 0 1
n 3
a 2 3
```

### The head of a proof

```
ethotype-proof-v1 CLAIM RULE SIZE SHA256 LIBRARY EVALUATOR PREMISE…
```

- `CLAIM` is `PASS`, `FAIL`, `IFF` or `IF`. The first two are for rules without values, the last two for rules with values. A rule with values has no proof with the first two, and the other way round.
- `RULE` is the CID of the rule that the proof is about.
- `SIZE` and `SHA256` are the number of bytes of the contract and their SHA-256 in lowercase hex.
- `LIBRARY` is the CID of the library that the proof uses, or `-`. If that library rests on others, the proof uses those too.
- `EVALUATOR` is the number of a row for `IFF` and `IF`, and `-` for `PASS` and `FAIL`.
- Then come 0 to 8 premises. Each one is `CONTRACTS:RULE`, the CID of a rule and the contracts that it is about, with commas between them. `0` is the contract of this proof, and `i` the i-th `code:` input of its rule. There is one contract for the premise's own contract and one for each of its `code:` inputs, and none is named twice.

The head says what a proof is about, so that a proof from an unknown source needs nothing else to be found or to be put into a list. **It decides nothing.** Whoever checks a proof compares the head with the rule and the contract that he asks about, and refuses another one before Lean starts. The [statement](#statements) comes from that rule and those bytes alone.

The head has at most 843 bytes. The rows are those of a rule, without `t` and with `r`. All numbers and names are read as in a rule. The last row is the proof.

Each `c` and `j` of a proof names something of `Init` and `Std`, of the model, of the library that the proof names with those below it, or of a type that its rule or the rule of a premise brings. That holds for every row, also for one that nothing uses.

### The contract as a term

The row `r` and every statement have the contract as one closed term. For the bytes `60 f4 00` it is

```
ByteArray.mk (List.toArray.{0} UInt8
  (List.cons.{0} UInt8 (OfNat.ofNat.{0} UInt8 96 (UInt8.instOfNat 96))
    (List.cons.{0} UInt8 (OfNat.ofNat.{0} UInt8 244 (UInt8.instOfNat 244))
      (List.cons.{0} UInt8 (OfNat.ofNat.{0} UInt8 0 (UInt8.instOfNat 0))
        (List.nil.{0} UInt8)))))
```

The numbers are literals. Every byte is there, zeros at the front too. The contract without bytes is `ByteArray.mk (List.toArray.{0} UInt8 (List.nil.{0} UInt8))`. A contract has at most 24,576 bytes. A wallet asks about contracts with one byte or more, because an address without code has no contract.

### Statements

A proof does not say what it proves. The checker writes the statement from the rule, the contract, the claim, the evaluator and the premises, always in the same way:

```
∀ (c₁ … cₖ : ByteArray), P₁ → … → Pₘ → S
```

`c₁ … cₖ` are the `code:` inputs of the rule. `Pᵢ` is the rule of the i-th premise, applied to the contracts that the head names for it: to the term of the contract for `0` and to `cⱼ` for `j`. `S` depends on the claim. `R` is the rule, `C` the term of the contract, `T` the evaluator and `x₁ … xₙ` are the values:

| Claim | S |
| --- | --- |
| `PASS` | `R C c₁ … cₖ` |
| `FAIL` | `Not (R C c₁ … cₖ)` |
| `IFF` | `∀ x₁ … xₙ : Nat, Iff (R C c₁ … cₖ x₁ … xₙ) (Eq.{1} Bool (T x₁ … xₙ) Bool.true)` |
| `IF` | `∀ x₁ … xₙ : Nat, Eq.{1} Bool (T x₁ … xₙ) Bool.true → R C c₁ … cₖ x₁ … xₙ` |

The evaluator `T` is a row of the proof, a closed term of the type `Nat → … → Nat → Bool` with one `Nat` for each value.

- The proof is the last row, a closed term. The kernel must accept it as a proof of the statement.
- What the proof and the evaluator use, down through all definitions and theorems, may have the axioms `propext`, `Classical.choice` and `Quot.sound` and no others. It may use nothing that is unsafe or partial.

This proof has the claim `IFF`. It is about the rule with the two values, and its evaluator is row 11, `fun reserve limit => Nat.ble (3 + reserve) limit`:

```
ethotype-proof-v1 IFF bafyreihqvygbbyce4sbasbi7g2vu44s32vhq3uz7gl2lt47wgoh37fxbj4 3 480c18dd5a91639a76603eca4864f973e25e2aa031568d9bc4c1818addc95af9 - 11
c Nat
c Nat.ble
c Nat.add
n 3
a 2 3
b 1
a 4 5
a 1 6
b 0
a 7 8
l 0 9
l 0 10
c Iff.refl
c Eq 1
c Bool
a 13 14
a 15 9
c Bool.true
a 16 17
a 12 18
l 0 19
l 0 20
```

This one has the claim `IF` and covers only a limit that fits exactly, `3 + reserve = limit`:

```
ethotype-proof-v1 IF bafyreihqvygbbyce4sbasbi7g2vu44s32vhq3uz7gl2lt47wgoh37fxbj4 3 480c18dd5a91639a76603eca4864f973e25e2aa031568d9bc4c1818addc95af9 - 11
c Nat
c Nat.beq
c Nat.add
n 3
a 2 3
b 1
a 4 5
a 1 6
b 0
a 7 8
l 0 9
l 0 10
c Eq 1
c Bool
a 12 13
a 14 9
c Bool.true
a 15 16
c Nat.ble_eq_true_of_le
b 2
a 4 19
a 18 20
a 21 5
c Nat.le_of_eq
a 23 20
a 24 5
c Nat.eq_of_beq_eq_true
a 26 20
a 27 5
a 28 8
a 25 29
a 22 30
l 17 31
l 0 32
l 0 33
```

This one uses the library above:

```
ethotype-proof-v1 PASS bafyreihlb5a4ivymdslp3cegplp5ioauc3fxopvjctzac73e5uwmyoliby 3 480c18dd5a91639a76603eca4864f973e25e2aa031568d9bc4c1818addc95af9 bafyreiawqq4eoa6e4e77iaaywplyuzcrd6rzct3ewtj62h474kbhhxdpyq -
c Top.sized
r
a 0 1
c Eq.refl 1
c Nat
a 3 4
n 3
a 5 6
a 2 7
```

### Premises

A premise is a rule that the proof takes as a fact. So somebody has to prove it: a check has a proof for each premise as well, and that one can have premises again. This proof uses the rule about three bytes and proves another one about the same contract, `bafyreigx3kqir4byo3fqa6gsilu5qr2zqnqr7qpwhzdoirum6hfavkigoe`:

```
ethotype-proof-v1 PASS bafyreigx3kqir4byo3fqa6gsilu5qr2zqnqr7qpwhzdoirum6hfavkigoe 3 480c18dd5a91639a76603eca4864f973e25e2aa031568d9bc4c1818addc95af9 - - 0:bafyreihlb5a4ivymdslp3cegplp5ioauc3fxopvjctzac73e5uwmyoliby
c ByteArray
c Eq 1
c Nat
a 1 2
c ByteArray.size
b 0
a 4 5
a 3 6
n 3
a 7 8
l 0 9
r
a 10 11
c And.intro
a 4 11
a 3 14
a 15 8
a 13 16
c True
a 17 18
a 19 5
c True.intro
a 20 21
l 12 22
```

Its proof is a function. It takes the code inputs, here none, and then a proof of each premise.

All proofs of one check form a graph without cycles, with the proof of the question at its end. For each proof the checker knows which contracts its rule is about. They are all among the contract of the question and its `code:` inputs.

- A proof about the contracts `s₀ … sₖ` has a premise `j₀,…:RULE`. Then there is a proof of `RULE` about the contracts `s_{j₀}, …`, in this order. Its own head has the CID `RULE` and the size and the SHA-256 of `s_{j₀}`.
- That proof has the claim `PASS`. So its rule has no values. A proof with any claim can have premises.
- All rules of the graph have the same model.
- Each proof is needed by the question. No two are about the same rule and the same contracts.
- The `code:` inputs of a premise are found in the head of the rule that uses it. If premise `j₀` is the contract at the path `p` and its rule has the input `code:q`, then the input `code:p/q` must be the one that the head names, or `code:q` if `j₀` is 0.
- The libraries that the proofs name rest on each other, so that all of them are on one chain above the model. Each proof uses only the library that it names and those below.

## How a check works

The order matters. The meaning of the question is fixed before anything is read that a stranger wrote for the proof.

1. Compare every block with its CID, and read the blocks of links and the heads. The rule comes from the CID that the question names, and the model from the rule. Compare the head of each proof with the rule and the contract that it is needed for.
2. Load `Init` and `Std` of the Lean of the model from the installed Lean, and the text of the model on them.
3. Read every rule of the graph on the model alone. The kernel adds the types that a rule brings and checks the rule against its type. Compare the table with [the one table](#one-table-for-each-rule) of this rule. What a rule and its types use is held to the same three axioms as a proof.
4. Write the statement of every proof, and let the kernel check on the model, with the types of the rules, that it is a proposition for every evaluator.
5. Only now read the libraries, from the lowest one upwards.
6. Add the types that the rules bring where no library has them. Where a library declares one, its shape must have the same hash there, and all that the kernel derived from it, the constructors and the recursors with their rules, must be the same as on the model alone.
7. For each proof compare the names in its table with what it may use, and let the kernel check its evaluator and then the proof against its statement. Look for axioms.
8. Put the proofs together. Apply each one to its contracts and to those of its premises, and let the kernel check the result: `S` for these contracts, without any premise. The last one answers the question.
9. Compute the answers.

### Answers

Without values the answer is the claim of the last proof, `PASS` or `FAIL`.

With values, a check has 1 to 100 rows of them. Each value is below 2^256. A row with another value, or with too many or too few, has the answer UNKNOWN, and the other rows keep theirs. For each other row the kernel is asked whether `Eq.refl.{1} Bool Bool.true` proves `Eq.{1} Bool (T x₁ … xₙ) Bool.true`, where the values are literals, and then the same for `Bool.false`. If the first question runs out of steps, the second one is not asked.

| The evaluator gives | `IFF` | `IF` |
| --- | --- | --- |
| `true` | PASS | PASS |
| `false` | FAIL | UNKNOWN. The proof does not cover these values. |
| neither, or not within the limits | UNKNOWN | UNKNOWN |

A row that uses up its steps never changes the answer for another one, because all rows together fit into the time of a check. Everything that goes wrong before this step gives UNKNOWN for all rows, and so does a check that runs out of its time or memory.

A verdict is about the model. Somebody can publish that the rule or the model is [wrong](#what-is-replaced), or that the model [no longer describes the chain](#which-model-describes-a-chain). Then a wallet answers UNKNOWN in place of PASS or FAIL.

## Documents of publishers

A publisher has one document. It gives rules a name, lists proofs, and says what is replaced and which model describes a chain. Nobody has to trust its list of proofs, because every proof is checked. The rest is the word of whoever controls the domain.

**Links go from what changes to what never changes.** The document is the only thing that a publisher can change, and everything that it links is fixed. It repeats some facts about what it links, so that a reader needs fewer blocks. Such a copy cannot get old, and a false one is found.

It is a DAG-CBOR block of at most 1,048,576 bytes with these keys. Each one except `format` is optional, and an empty list is left out:

| Key | What it has |
| --- | --- |
| `format` | `ethotype-document-v1` |
| `rules` | Maps with `name`, `rule`, `model`, `summary?`, `fail?`, `details?`, `names?` |
| `replaced` | Maps with `old`, `by?`, `kind`, `reason` |
| `places` | Maps with `chain`, `from`, `fork?`, `model?`, `reason?` |
| `proofs` | Maps with `rule`, `contract`, `proof`, `library?`, `code?` |
| `older` | Links to [pages with older proofs](#older-proofs) |
| `indexers` | Addresses of services that collect proofs |
| `blocks` | Blocks as strings of bytes |

`bafyreicnxsyclwzvaix7gso5wfmolnyzywyvmg55s66kq5372e7hcojoqi` names one rule and leads to it from an older one. It has two places and one proof with the code of its contract:

```
a56572756c657381a4646e616d656b74687265652d62797465736472756c65d82a58250001711220eb0f41c4570c1c96
fd88867adfd4381416cb773ea914f2017f64ed2ccc39680e656d6f64656cd82a582500017112209bfae8b53259295105
b214852b20a9da513a60be75b3e124f01acec3e576261b6773756d6d617279781d4861732074686520636f6e74726163
742074687265652062797465733f66666f726d6174746574686f747970652d646f63756d656e742d763166706c616365
7382a464666f726b6a307830376339343632656466726f6d1a695db05765636861696e686569703135353a31656d6f64
656cd82a582500017112209bfae8b53259295105b214852b20a9da513a60be75b3e124f01acec3e576261ba364666f72
6b6a307862353830313963376466726f6d1a6b58b05765636861696e686569703135353a316670726f6f667381a46463
6f6465d82a58250001551220480c18dd5a91639a76603eca4864f973e25e2aa031568d9bc4c1818addc95af96472756c
65d82a58250001711220eb0f41c4570c1c96fd88867adfd4381416cb773ea914f2017f64ed2ccc39680e6570726f6f66
d82a58250001551220fe80e1f485721a9696617205e4b6b5839d58108bc710270bc30c9fb2e51eaf5368636f6e747261
63745820480c18dd5a91639a76603eca4864f973e25e2aa031568d9bc4c1818addc95af9687265706c6163656481a462
6279d82a58250001711220eb0f41c4570c1c96fd88867adfd4381416cb773ea914f2017f64ed2ccc39680e636f6c6478
3b6261667972656968717679676262796365347362617362693767327675343473333276687133757a37676c326c7434
3777676f6833376678626a34646b696e64686f7574646174656466726561736f6e6b416e206578616d706c652e
```

**One encoding.** Every number and every length takes as few bytes as possible. The keys of a map are in order: a shorter one comes before a longer one, and two of the same length are in the order of their bytes. No key is there twice. `true`, `false` and `null` are the only simple values, a floating point number has 64 bits and is finite, and the only tag is 42, for a link. The document is level 0, what a list or a map holds is one level below it, and level 16 is the last one.

**A reader refuses the whole document** if a field is missing or has a wrong type, order, length or spelling. It treats this one as a lookup that failed, so the last document that it has keeps counting. A reader that uses a copy compares it with the block. If only a copy is false, that ends its row and no other one. A check by Ethotype takes these facts from the blocks alone, so a false copy cannot change its answer.

**Unknown keys are ignored,** in the document and in a row, whatever value they have. Whoever writes a new document for the same name keeps them. So a later version can add something, on one condition: it may only add places to look. An old reader has the same verdicts then, or UNKNOWN because it finds less. Whatever can take a verdict away and is not described here needs `ethotype-document-v2`, which an old reader refuses.

**Links and texts.** `rule`, `model`, `by`, `library` and `older` link DAG-CBOR blocks. `names`, `proof` and `code` link raw blocks. A text in the lists below is one line. It has none of these code points, in hex: 0-1F, 7F-A0, AD, 600-605, 61C, 6DD, 70F, 890-891, 8E2, 1680, 180E, 2000-200F, 2028-202F, 205F-2064, 2066-206F, 3000, E000-F8FF, FEFF, FFF9-FFFB, 110BD, 110CD, 13430-1343F, 1BCA0-1BCA3, 1D173-1D17A, E0001, E0020-E007F, F0000-FFFFD, 100000-10FFFD. They are control characters, spaces other than the usual one, and characters that are invisible or have no fixed meaning. The list does not follow new versions of Unicode, so two readers always agree. Lengths of texts count code points.

A list has at most 8,192 rows. They are in order, and no two are the same in what orders them. Links are compared as the bytes of their CIDs, and texts as UTF-8 bytes.

### Rules with names

In the order of `name`.

- `name` has the form of an [input of a wallet](#the-head-of-a-table) and is not the CID of a block.
- `model` is a copy from the block of the rule.
- `summary` and `fail` have 1 to 160 characters and `details` has 1 to 1,200.
- `names` is a block with [names](#names) for the rule.

The texts and the names are the word of the publisher. A checker does not read them.

### What is replaced

In the order of `old`, with one row for each. `old` is a text and no link, so that nobody who pins the document has to keep what is wrong. It is one of these:

| `old` | What it is | Whose rows count |
| --- | --- | --- |
| The CID of a rule | What an author asks | Only the domain that the rule was taken from |
| The CID of a model | The description of a machine | That domain, for its own rules, and `ethotype.eth`, for all |
| `lean:4.37.1` | The version of Lean whose kernel checks | Only `ethotype.eth` |
| `checker:3d42af42ff2d` | The checker of Ethotype, as `ethotype --version` prints it | Only `ethotype.eth` |

- `kind` is `outdated` or `wrong`. After `outdated` a verdict stands, and the reader hears about `by`. After `wrong` the answer is UNKNOWN. Any other kind counts as `wrong`. It has the form of a name and at most 32 characters.
- `by` is the rule or the model that takes its place. It is only there for a rule or a model.
- `reason` has 1 to 160 characters.
- A program is a word of 1 to 16 small letters, a colon, and 1 to 64 small letters, digits, dots and hyphens. A reader ignores a word that it does not know. It compares the row with the program that has checked, and not with the version that the model names.

A publisher keeps these rows, because following `by` leads from any old CID to the present one. A circle is an error for whoever follows it.

### Which model describes a chain

In the order of `chain`, `from` and `model`, a row without `model` before one with it. A row says that from this time on the model describes this chain. It counts until a later row for the same chain, and there is no end date. **Without `model` it says that a fork begins that nobody has described yet.**

- `chain` is written as in [CAIP-2](https://chainagnostic.org/CAIPs/caip-2). After `eip155:` come digits that do not begin with 0.
- `from` is a Unix time before the year 10000. 0 is the beginning of the chain.
- `fork` is the ID of the fork that a node reports with [`eth_config`](https://eips.ethereum.org/EIPS/eip-7910): `0x` and 8 small hex digits for `eip155`, and otherwise 1 to 32 small letters, digits, dots and hyphens. Two rows with the same chain and time have the same one, or both have none. For `eip155`, each ID is the CRC-32 of `from` as 8 bytes, the highest first, continued from the ID before.
- `reason` has 1 to 160 characters. A reader shows it if the row speaks against a verdict.

This is asked after Lean has accepted a proof about a contract on a chain, of the document of the domain that the rule was taken from and of that of `ethotype.eth`:

1. A list knows the model on this chain if it has a row with both.
2. In such a list, the rows count that have the latest `from` not after the time of the block. One of them must have the model.
3. If this row has a `fork` and the node reports one, they must be the same.
4. **Every list that knows the model has to agree, and at least one has to know it.**

Otherwise the answer is UNKNOWN. If no node reports a fork, or the row has none, the time alone decides, and the result says that the fork is not confirmed. A question about bytes that are on no chain needs no place, and neither does a rule on the [model without parts](#models).

### Proofs of rules

In the order of `rule`, `contract` and `proof`, with at most four for the same rule and contract.

- `contract` is a string of 32 bytes, the SHA-256 of the contract that the question is about. The contracts of its `code:` inputs are not named.
- `library` is a copy from the [head of the proof](#the-head-of-a-proof). It is left out if the proof has none.
- **A row says where a proof is, and not what came out.** What the proof shows is in its first line, and only a check tells whether it is true.
- `code` links the raw block with the code, if the publisher shares it. Its hash is `contract`. A reader who has the block can check the proof without a chain.

A [premise](#premises) is a rule that somebody else has to show, so its proof needs a row of its own, here or elsewhere.

### Older proofs

`older` has up to 16 different links to blocks with the keys `format`, which is `ethotype-page-v1`, and `proofs`, with at least one row of the form above. A reader looks into the document first and then into these pages in their order. The number of four proofs counts for each block alone. Whoever writes a document moves all of its proofs into a new page when it would get larger than 262,144 bytes. A page never changes.

### Indexers

`indexers` has 1 to 8 different addresses in the order in which they are asked. Each is `https://`, a host of small letters, digits, dots and hyphens, and maybe a colon and a port from 1 to 65535 that does not begin with 0. There is nothing after that, and an address has at most 255 characters. Only the list of `ethotype.eth` counts.

An indexer is a service with a document that lists the proofs of everybody. It has an address in place of a domain. It can leave a proof out and cannot make a verdict.

| Request | Answer |
| --- | --- |
| `GET ADDRESS/document` | The bytes of its document, as `application/vnd.ipld.dag-cbor`, with the CID in quotation marks as `ETag`. With the same `If-None-Match` the answer is 304. |
| `GET ADDRESS/ipfs/CID` | The bytes of a block that the document or one of its pages links, as `application/vnd.ipld.raw` |
| `POST ADDRESS/document` | Takes a document with `proofs`, and with the proofs themselves in `blocks`. The answer is JSON, `{"document": CID, "proofs": [CID]}` with the proofs that it lists now, or `{"error": TEXT}`. `?name=DOMAIN`, up to 8 times, says who has published the rules. An indexer that does not know a rule can read these documents before it answers. |

Both answers to `GET` have the header `Access-Control-Allow-Origin: *`, so that a page in a browser can read them. All answers have at most 1,048,576 bytes, and a reader follows no redirect. It checks each block against its CID, and the form of the document, because it knows no CID for that one.

### Blocks that come along

`blocks` has blocks that a reader would ask for next, in any order: rules and their tables, the lists of parts of models and libraries, proofs. None is empty, and each is written as it is published. A reader computes its SHA-256 and uses it where a link asks for this hash. All of them are published on their own too, so leaving them out changes no answer.

### Where a domain names its document

A name in DNS has one TXT record at `_dnslink.etho.DOMAIN` with the text `dnslink=/ipfs/DOCUMENT`.

A name in ENS has the text record with the key `eth.ethotype` on `NAME.eth` itself. Its value is `ipfs://DOCUMENT`, 66 characters with nothing before or after them. An IPNS name, a path, a CID alone and the address of a gateway are wrong. Only an empty value says that the name has no document. A reader that gets anything else, or an error, has not found out what the name publishes.

ENS has a record for the address of a website, which one name can use once and for one purpose. A text record leaves that one alone and needs no subname. It also makes publishers possible to find, because a resolver writes each change into its log. The second search field of these two events is the Keccak-256 of the key, for `eth.ethotype` `87ef8a99d159d868c9cba060bec7dde91443534383c6b69a5dbc5344f257f57d`:

- `TextChanged(bytes32 indexed node, string indexed indexedKey, string key, string value)` in resolvers of the first ENS. The entry has only the hash of the name.
- `TextUpdated(uint256 indexed recordId, string indexed keyHash, string key, string value)` in [resolvers of ENSv2](https://docs.ens.domains/ensv2/indexing). The entry has the number of a record and no name. `Linked(uint256 indexed recordId, bytes32 indexed node, bytes name)` in the log of the same resolver says which names have this record. One record can belong to several names, and a name without a link of its own has the record of the root name.

So one query for each of the two events finds the candidates, and the names have to be found after that. **Such an entry is only a hint.** Anybody can write a contract that logs it, and the value and the links can have changed since. A reader takes the value that the name has now.

[Publishing under a domain](catalogs.md) and [notices](notices.md) say how Ethotype looks a record up. A checker of proofs needs none of this.

### Roots of version 0.3

A record of version 0.3 names a raw block, a root, which leads to a catalog, a list of notices and indexes of proofs. Ethotype still reads these and writes none. [The description of version 0.3](https://github.com/winterlock-eth/ethotype/blob/v0.3.0/docs/format.md#proof-indexes) has their form. A notice that a model covers a chain until some time is read as a list of its own with two places, this model from 0 on and none from that time on. If that time is 0, the list withholds the verdict at any time. Every other notice is read as a row in `replaced` with the kind `wrong`. A root that names an index of proofs by its IPNS name is refused.

## Names

A table has no names for its definitions, types and variables. Its author had some, and with them the rule is easier to read. A block of names gives them back. **It is no part of a rule.** Only the [document of a publisher](#rules-with-names) leads to it, so no CID of a rule or a proof depends on it, and no checker needs it for an answer. `ethotype show` prints the rule with the names if they fit, and without them otherwise.

The block is text of at most 262,144 bytes. `bafkreienag4ayws7pdy3l5fh4zwlarr6zi2m66fqg6kyit7ytjhasxron4` has names for [the rule that brings a type](#types-that-a-rule-brings):

```
ethotype-names-v1
c ByteArray
c Nat
s 0
p - 1 2
p - 0 3
c Eq 1
a 5 1
c ByteArray.size
b 1
a 7 8
a 6 9
b 0
a 10 11
c LT.lt 0
a 13 1
c instLTNat
a 14 15
a 16 8
c OfNat.ofNat 0
a 18 1
n 10
a 19 20
c instOfNatNat
a 22 20
a 21 23
a 17 24
c Rule.te15f7d5560463563eec6030b642a1c423682b74789f120aa4f93788817341e6c
b 3
a 26 27
b 2
a 28 29
p small 25 30
p sized 12 31
p n 1 32
p code 0 33
t 2 Fits e15f7d5560463563eec6030b642a1c423682b74789f120aa4f93788817341e6c 4 mk 34
a 26 11
n 3
a 19 37
a 22 37
a 38 39
e three 40
a 36 41
l code 0 42
```

The head is `ethotype-names-v1`, and up to 4,096 rows follow. They are the [rows](#rows) of a rule with these differences:

| Row | What it is |
| --- | --- |
| `l X T B`, `p X T B`, `d X T V B` | A row `l`, `p` or `d` whose variable is called `X` |
| `e NAME V` | The definition `NAME`, which stands for the term of row `V`. Every row that means this definition refers to this row, and no row names it with `c`. The term of row `V` has no variable of something around it |
| `t PARAMS NAME DIGITS TYPE CTOR ROW …` | A row `t` in which the type is called `NAME`, and each constructor `NAME.CTOR`. A further type follows after `/`, with a `NAME` of its own |

In place of a name there can be `-`, which gives none. A constructor has one only if its type has one. The rows `c` and `j` have the types of the rule under `Rule.t…`, like the table of the rule. There is no row `m` or `r`. The last row is the rule. Every other row is needed by the last one or by a row `t`.

**The names fit a rule if the table of the rule comes out when all of them are left out.** Whoever reads such a block writes each definition out in its place, drops the names of variables and of types, and writes the result as [the one table](#one-table-for-each-rule) of a rule. Its rows and those of the rule are the same bytes. Each row makes one term, so this takes no more work than there are rows, however large the term would be without sharing. So a publisher can choose what something is called, and which parts of the rule get a name. He cannot make the rule look like another one.

A name also has to be safe to show:

- It has at most 128 bytes in parts between single points. A part begins with a letter or `_` and goes on with letters, digits, `_`, `'`, `!` and `?`. All letters are ASCII, so no name looks like another one because of a letter of another script. `CTOR` and the names of variables have one part.
- The name of a definition or a type does not begin with `_` and is not `Rule.t` with 64 hex digits, or below such a name.
- `Init`, `Std` and the model of the rule do not declare it, and nothing in the block has it twice.
- It does not go on after the name of a value. Lean writes `x.size` for the size of `x`, so there is no definition `x.size` beside a definition `x` that is no type and no function.
- No variable is called like the first part of a declared name.

If any of this is not so, no name of the block is used. What a name suggests is the word of the publisher all the same, and `ethotype show` says so.

## Limits

These are all limits, for the program and for its checker in Lean. They are in one file, [EthotypeLimits.lean](../lean/EthotypeLimits.lean).

| Name | Number | What it limits |
| --- | ---: | --- |
| `block` | 1,048,576 | Bytes of a block |
| `parts` | 16 | Parts of a model or a library |
| `cut` | 1,048,576 | Bytes of text in a part, before it is compressed |
| `cuts` | 5 | How many times that a part can take, if a text would have too many parts |
| `text` | 67,108,864 | Bytes of the text of a model, or of the library on it |
| `upperText` | 16,777,216 | Bytes of the text of a library that rests on another library |
| `libraries` | 4 | Libraries in one check, each on the one before |
| `entries` | 8,192 | Rows in each list of a document |
| `ruleBytes` | 262,144 | Bytes of the table of a rule |
| `ruleRows` | 2,048 | Rows of a rule |
| `proofBytes` | 1,048,576 | Bytes of the table of a proof |
| `proofRows` | 65,536 | Rows of a proof |
| `rowBytes` | 1,300 | Bytes of a row |
| `proofHeader` | 843 | Bytes of the head of a proof |
| `families` | 64 | Rows `t` of a rule |
| `level` | 8 | A universe level in a row, and how many a constant has |
| `field` | 255 | The number of a field, and the parameters of a type that a rule brings |
| `bound` | 16,384 | The number in a row `b` |
| `namesBytes` | 262,144 | Bytes of the names for a rule |
| `namesRows` | 4,096 | Rows of the names for a rule |
| `nameBytes` | 128 | Bytes of one name |
| `inputs` | 8 | Inputs of a rule |
| `slots` | 8 | Slots in a path of `code:` |
| `contract` | 24,576 | Bytes of a contract |
| `premises` | 8 | Premises of a proof |
| `nodes` | 32 | Proofs in one check |
| `rows` | 100 | Rows of values in one check |
| `steps` | 5,000,000 | Steps of the kernel for each rule, statement, evaluator, proof and use of premises |
| `rowSteps` | 50,000 | Steps for each of the two questions about a row of values |
| `modelSteps` | 5,000,000 | Steps for a model |
| `librarySteps` | 25,000,000 | Steps for the library on a model |
| `upperSteps` | 10,000,000 | Steps for a library that rests on another library |
| `depth` | 8,192 | How deep the kernel goes into a term |
| `seconds` | 60 | Processor time of a check without a library |
| `memory` | 4,096 | Megabytes of a check without a library |
| `librarySeconds` | 150 | Processor time of a check with libraries |
| `libraryMemory` | 8,192 | Megabytes of a check with libraries |
| `wait` | 240 | Seconds on the clock for every check |

A step is what the kernel of Lean counts against `maxHeartbeats`, about one small allocation of memory. The depth is its `maxRecDepth`. Each of the things that have steps of their own begins to count from zero.

The limits down to `rows` are part of the format. Whatever exceeds them is UNKNOWN for every checker. The limits after that depend on the machine and on the kernel. A checker with other ones may answer UNKNOWN where this one has a verdict, or the other way round. It never has the opposite verdict.

## Test vectors

[golden.json](../tests/data/golden.json) has small blocks of every kind with their CIDs and what a checker must answer. [vectors.py](../tests/integration/vectors.py) writes them with [formats.py](../tests/integration/formats.py), which builds every format of this document a second time and does not use the program. `tests/lean/test-golden` asks the program for all answers.

- `blocks` maps each CID to its block in base64.
- `checks` has a question under each name. `contracts` are the contract and then the contracts of its `code:` inputs, in hex. `values` are the rows of values. `proofs` are all proofs, premises first and the proof of the question last, each with the CID of its rule, its own CID, the `contracts` that it is about and the places of its `premises` in this list. `answers` has PASS, FAIL, UNKNOWN or UNCOVERED for each row. UNCOVERED is an UNKNOWN of the claim `IF`. If `answers` is null, a checker must refuse, and `because` says why.
- `lists` has the blocks of the other kinds: documents, pages and names for a rule, and the indexes, catalogs, lists of notices and roots of version 0.3. `good` says whether a reader accepts the block, and `because` why it does not. A reader gets a catalog or a list of notices only through a root that names it, and a page only through a document.

The other keys of the file are the CIDs and verdicts of the examples in this repository.
