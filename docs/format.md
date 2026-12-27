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

`bafyreihy5pykzd53p5v2zbrb5jhlstmkzbal7a44yron4u6hnf4ca7hlqa` is the rule that the examples below begin with, "the contract has three bytes":

```
a2656d6f64656cd82a58250001711220a49965cc8ebcbfe0a3b71857cf7f66722b63a44ea26787f4413d876b5fa77f48
69707265646963617465d82a582500015512205a3aea66a67a778d57e5e7d56e8225adcbfb0eb30368f075241aba9939
d60433
```

It links the model `bafyreifetfs4zdv4x7qkhnyyk7hx6ztsfnr2itvcm6d7iqj5q5vv7j37ja`, which is the model without parts, and the table `bafkreic2hlvgnjt2o6gvpzph2vxiejnnzp5q5mydndyhkja2xkmttvqegm`:

```
pcc-rule-v1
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

The head is `pcc-rule-v1` and then the name of each input, in the order of the arguments. There are at most 8 inputs, and all are different.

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
pcc-rule-v1 wallet:reserve wallet:limit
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

A rule can use a definition of its author in the term itself. It writes the body in its place. A structure or an inductive type has no body that could be written out, so a rule brings such a type along. This is the rule `bafyreifcvdeydhjfrquzedw6z4eue6f7di37nntx4qfy6jyefvnbwfexwi`. Its author wrote it with a structure `Fits (code : ByteArray) (n : Nat) : Prop` with the two fields `code.size = n` and `n < 10`:

```
pcc-rule-v1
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
  68 "encoding"  72 "pcc-ndjson-zlib-v1"
```

That is 48 bytes and 41 for each part. A model has 0 to 16 parts. `lean` is the version of Lean whose modules `Init` and `Std` the model rests on. A model with another version needs another checker, so the answer is UNKNOWN.

Each release of Ethotype knows exactly one version of Lean, now `4.37.1`. When a release changes to a new Lean, everything is built and published again: the models, with them the libraries and the rules, and then the proofs. The new blocks have new CIDs, because a model names its Lean, and a rule and a library name their model. Only a small proof without a library can come out as the same bytes, and it has to be checked for the new rule all the same. The old blocks stay as they are, and a release with the old Lean still checks them. See [why](assumptions.md#versions-of-lean).

**The model without parts** is what `Init` and `Std` declare and nothing more. It is the model of every rule that needs no definitions of its own:

```
bafyreifetfs4zdv4x7qkhnyyk7hx6ztsfnr2itvcm6d7iqj5q5vv7j37ja
a3646c65616e66342e33372e316570617274738068656e636f64696e67727063632d6e646a736f6e2d7a6c69622d7631
```

### The parts

The parts are one text that is cut at line ends. Each part is compressed by itself. All parts together unpack to at most 67,108,864 bytes, and those of a library that rests on another library to at most 16,777,216. The text alone says where it is cut:

- A part takes whole lines, as long as they have at most 1,048,576 bytes together. A longer line is a part of its own.
- If that gives more than 16 parts, a part takes up to twice as much, then three times, and so on up to five times. The first of these steps that gives 16 parts or fewer counts.

A checker unpacks the parts, cuts the text itself and refuses other cuts. The order of the parts is the order of the text.

### The text

The text is an export of [lean4export](https://github.com/leanprover/lean4export) in its format 3.1. Each line is a JSON object. `bafyreignrl5ggtwar7j5ksbbao32rn4ze7bnjug2nfpvx7rvlt7jo5wnl4` is a model with one part, `bafkreiaaa7epfhw6s4gakm3awv7tzznj3zzbzazveicl5tpd3lxmopi66u`. It has one definition, `def Own.limit : Nat := 3`:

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
- Every declared name is new. It is not declared in `Init`, in `Std` or earlier in the text. It is not the empty name, and it does not begin with `_pcc`. A checker uses those names itself.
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
  68 "encoding"  72 "pcc-ndjson-zlib-v1"
```

That is 82 bytes and 41 for each part. A library has 1 to 16 parts, cut and compressed like those of a model. `bafyreibecb7rzooxy636oeuk3byzq24peqsvldr4i63fdgc6pmtx53ik7q` is a library with one theorem:

```
a36462617365d82a5825000171122059a3d84639f6e029b53dec15d035087d37ef4aba0a1d8a5ebdccefad919b470665
706172747381d82a5825000155122019156931487900a715ca57a1877ef2ea8c14c59e768ff91a6ef8f7779efd63bf68
656e636f64696e67727063632d6e646a736f6e2d7a6c69622d7631
```

It rests on `bafyreiczupmemopw4au3kppmcxidkcd5g7xuvoqkdwff5pom56wzdg2hay`, and that one rests on the model without parts. Its text is:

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

A proof is a raw block, a compressed table. The table `bafkreigcyrrs3ygshsoh4tmu3h6a5hdnial7jdtyj2r7g744sts5ekne5a` proves the rule about three bytes for the contract `60f400`:

```
pcc-proof-v1 PASS bafyreiet5jrv2wpy7mr32n6sy74xhxp6jptlil5qai5x4na2vmrwbflsny 3 480c18dd5a91639a76603eca4864f973e25e2aa031568d9bc4c1818addc95af9 - -
c Eq.refl 1
c Nat
a 0 1
n 3
a 2 3
```

### The head of a proof

```
pcc-proof-v1 CLAIM RULE SIZE SHA256 LIBRARY EVALUATOR PREMISE…
```

- `CLAIM` is `PASS`, `FAIL`, `IFF` or `IF`. The first two are for rules without values, the last two for rules with values. A rule with values has no proof with the first two, and the other way round.
- `RULE` is the CID of the rule that the proof is about.
- `SIZE` and `SHA256` are the number of bytes of the contract and their SHA-256 in lowercase hex.
- `LIBRARY` is the CID of the library that the proof uses, or `-`. If that library rests on others, the proof uses those too.
- `EVALUATOR` is the number of a row for `IFF` and `IF`, and `-` for `PASS` and `FAIL`.
- Then come 0 to 8 premises. Each one is `CONTRACTS:RULE`, the CID of a rule and the contracts that it is about, with commas between them. `0` is the contract of this proof, and `i` the i-th `code:` input of its rule. There is one contract for the premise's own contract and one for each of its `code:` inputs, and none is named twice.

The head says what a proof is about, so that a proof from an unknown source needs nothing else to be found or to be put into an index. **It decides nothing.** Whoever checks a proof compares the head with the rule and the contract that he asks about, and refuses another one before Lean starts. The [statement](#statements) comes from that rule and those bytes alone.

The head has at most 838 bytes. The rows are those of a rule, without `t` and with `r`. All numbers and names are read as in a rule. The last row is the proof.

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
pcc-proof-v1 IFF bafyreicqgfjf2oic4i7q3wjyullqv7uoyq42hnjpeue7jcblkald5vtbyi 3 480c18dd5a91639a76603eca4864f973e25e2aa031568d9bc4c1818addc95af9 - 11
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
pcc-proof-v1 IF bafyreicqgfjf2oic4i7q3wjyullqv7uoyq42hnjpeue7jcblkald5vtbyi 3 480c18dd5a91639a76603eca4864f973e25e2aa031568d9bc4c1818addc95af9 - 11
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
pcc-proof-v1 PASS bafyreihy5pykzd53p5v2zbrb5jhlstmkzbal7a44yron4u6hnf4ca7hlqa 3 480c18dd5a91639a76603eca4864f973e25e2aa031568d9bc4c1818addc95af9 bafyreibecb7rzooxy636oeuk3byzq24peqsvldr4i63fdgc6pmtx53ik7q -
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

A premise is a rule that the proof takes as a fact. So somebody has to prove it: a check has a proof for each premise as well, and that one can have premises again. This proof uses the rule about three bytes and proves another one about the same contract, `bafyreic53qb4jualkhg43ap44oupp4y5x4ftm6fxsozho7vz2jroikcjne`:

```
pcc-proof-v1 PASS bafyreic53qb4jualkhg43ap44oupp4y5x4ftm6fxsozho7vz2jroikcjne 3 480c18dd5a91639a76603eca4864f973e25e2aa031568d9bc4c1818addc95af9 - - 0:bafyreihy5pykzd53p5v2zbrb5jhlstmkzbal7a44yron4u6hnf4ca7hlqa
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

With values, a check has 1 to 100 rows of them. Each value is below 2^256. For each row the kernel is asked whether `Eq.refl.{1} Bool Bool.true` proves `Eq.{1} Bool (T x₁ … xₙ) Bool.true`, where the values are literals, and then the same for `Bool.false`. If the first question runs out of steps, the second one is not asked.

| The evaluator gives | `IFF` | `IF` |
| --- | --- | --- |
| `true` | PASS | PASS |
| `false` | FAIL | UNKNOWN. The proof does not cover these values. |
| neither, or not within the limits | UNKNOWN | UNKNOWN |

A row that uses up its steps never changes the answer for another one, because all rows together fit into the time of a check. Everything that goes wrong before this step gives UNKNOWN for all rows, and so does a check that runs out of its time or memory.

A verdict is about the model. Somebody can publish a [notice](#notices-about-models) that a model is wrong. Then a wallet answers UNKNOWN in place of PASS or FAIL.

## Proof indexes

An index says where proofs are. It is a DAG-CBOR block, and nobody has to trust it, because every proof is checked:

```
map
  "format"  "pcc-index-v1"
  "proofs"  map
    RULE      map
      CONTRACT  link to a raw block, a proof
      …
    …
```

`RULE` is the CID of a rule in its 59 characters, and `CONTRACT` is the SHA-256 of a contract in lowercase hex. An index has one proof for each pair of them. Every tool that reads DAG-CBOR can show what is in an index, and the first line of each proof says the same again. So anybody can write an index from proofs alone, and can put two indexes together.

The code of `CONTRACT`, if a publisher shares it, is the raw block with that SHA-256. Its CID is `b` and the base32 of the bytes `01 55 12 20` and the hash, and a reader who has the block can check the proof without a chain. A missing block is no error of the index.

The block has the canonical form of DAG-CBOR. A map with up to 23 entries has the head `a0` to `b7`, one with up to 255 has `b8` and a byte, and a larger one `b9` and two bytes. The keys of a map are in the order of their characters. A `RULE` is `78 3b` and its characters, and a `CONTRACT` `78 40` and its characters. The map of a rule has at least one contract. `proofs` can be empty, as in the first index of a new IPNS name.

An index has at most 8,192 proofs, which also fit into one block if they are all about one rule. If they are about many rules, the size of a block is reached first: with one proof for each, 6,204 rules fit.

`bafyreihkdevl4qn3qz3hilzz5wj4kha46rctnbgc2uyhsot7tx7we7oeui` has three proofs. Two are for the contract `60f400` and one is for `60f4`:

```
a266666f726d61746c7063632d696e6465782d76316670726f6f6673a2783b626166797265696335337162346a75616c
6b68673433617034346f757070347935783466746d366678736f7a686f37767a326a726f696b636a6e65a17840343830
633138646435613931363339613736363033656361343836346639373365323565326161303331353638643962633463
31383138616464633935616639d82a5825000155122033f14ae3d4dbd819091d452d20c8e33a3c6b498dadb883f9ad5c
f3871a870476783b6261667972656968793570796b7a643533703576327a627262356a686c73746d6b7a62616c376134
3479726f6e347536686e6634636137686c7161a278403438306331386464356139313633396137363630336563613438
3634663937336532356532616130333135363864396263346331383138616464633935616639d82a582500015512208f
9d5ceb9ff953953cff6f6297e2364bf3570b5f7c94ab88a02164cb62833fa07840616530393132323136633038316330
303962666633313964326236383737616234613337656361386561646438393734663561386164383339373639633132
38d82a58250001551220ea4f060ff3b68848c3d1fec7f35824bb3856145fc875f0ac06e9d9d83beac332
```

## Roots

A root is the one block that a domain names. It says where a publisher has rules, notices about models and proofs. It is a raw block of canonical JSON of at most 4,096 bytes. `bafkreigsjq4hatb2oofw7u3mkytfufmoaktnhue55juokakotniu6f5oge` is one:

```
{"format":"pcc-root-v1","notices":"bafkreigmqo6aunsy3bi3qinvnudvkrrqsul2dlqtlw2oj6ykcuejnkafzm","proofs":["bafyreihkdevl4qn3qz3hilzz5wj4kha46rctnbgc2uyhsot7tx7we7oeui","k51aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"],"rules":"bafkreidzb32bbrnknsjur7socz2yg2narq3hudcqz3ryorjcstnhn6epce"}
```

**Canonical JSON** has the keys of every object in the order of their characters, no spaces between the parts and no line end. Every character outside of ASCII and every control character is written as `\n`, `\r`, `\t`, `\b`, `\f` or `\u` and four lowercase hex digits, as two of these if it is above U+FFFF. A quotation mark and a backslash have a backslash before them, and nothing else has one.

- `format` is `pcc-root-v1`.
- `rules` is the CID of a [catalog](#catalogs).
- `notices` is the CID of a [list of notices](#notices-about-models). A root without it says that this publisher has no notices.
- `proofs` is a list of 1 to 4 [indexes](#proof-indexes), each the CID of a DAG-CBOR block or an IPNS name. A name begins with `k51` and has 62 lowercase letters and digits.

Each of the three is optional, and a root has at least one of them. A type that a publisher does not have has no key: `null` or an empty list in its place is wrong.

**A later version can add a type under another key.** The key has the form of a [name](#the-head-of-a-table), and its value is any canonical JSON in which every number is whole, from 0 to 2^64 - 1. A reader ignores what it does not know, and whoever publishes a new root for the domain keeps it. So this one is a root too, and it leads this version to the rules alone:

```
{"attestations":{"chain":1,"schemas":["x"]},"format":"pcc-root-v1","rules":"bafkreidzb32bbrnknsjur7socz2yg2narq3hudcqz3ryorjcstnhn6epce"}
```

This has one condition. **A new type may only add places to look.** An old reader ignores it and has the same verdicts, or UNKNOWN because it finds less. Whatever can take a verdict away needs a new version of the format, `pcc-root-v2`, which an old reader refuses. The same holds if one of the three known types gets another meaning.

### Where a domain names its root

A name in DNS has one TXT record at `_dnslink.etho.DOMAIN` with the text `dnslink=/ipfs/ROOT`.

A name in ENS has the text record with the key `eth.ethotype` on `NAME.eth` itself. Its value is `ipfs://ROOT`, 66 characters with nothing before or after them. An IPNS name, a path, a CID alone and the address of a gateway are wrong. Only an empty value says that the name has no root. A reader that gets anything else, or an error, has not found out what the name publishes.

ENS has a record for the address of a website, which one name can use once and for one purpose. A text record leaves that one alone and needs no subname. It also makes publishers possible to find, because a resolver writes each change into its log. The second search field of these two events is the Keccak-256 of the key, for `eth.ethotype` `87ef8a99d159d868c9cba060bec7dde91443534383c6b69a5dbc5344f257f57d`:

- `TextChanged(bytes32 indexed node, string indexed indexedKey, string key, string value)` in resolvers of the first ENS. The entry has only the hash of the name.
- `TextUpdated(uint256 indexed recordId, string indexed keyHash, string key, string value)` in [resolvers of ENSv2](https://docs.ens.domains/ensv2/indexing). The entry has the number of a record and no name. `Linked(uint256 indexed recordId, bytes32 indexed node, bytes name)` in the log of the same resolver says which names have this record. One record can belong to several names, and a name without a link of its own has the record of the root name.

So one query for each of the two events finds the candidates, and the names have to be found after that. **Such an entry is only a hint.** Anybody can write a contract that logs it, and the value and the links can have changed since. A reader takes the value that the name has now.

[Publishing under a domain](catalogs.md) and [notices](notices.md) say how Ethotype looks a record up. A checker of proofs needs none of this.

## Catalogs

A catalog is a list of rules with names. It is a raw block of canonical JSON of at most 32,768 bytes. `bafkreidzb32bbrnknsjur7socz2yg2narq3hudcqz3ryorjcstnhn6epce` is one:

```
{"format":"pcc-catalog-v1","properties":{"room":{"cid":"bafyreicqgfjf2oic4i7q3wjyullqv7uoyq42hnjpeue7jcblkald5vtbyi","names":"bafkreiejf3axil2bblovsw2cf5iecamyiqx6ixeda66wdgh6otytajsmpi"},"three-bytes":{"cid":"bafyreihy5pykzd53p5v2zbrb5jhlstmkzbal7a44yron4u6hnf4ca7hlqa","summary":"Has the contract three bytes?"}}}
```

- `format` is `pcc-catalog-v1`, and there is no other key beside it and `properties`. So the CID of a catalog changes only when a rule or its words change. Where the proofs are is in the [root](#roots).
- `properties` has at least one name. A name has the form of an [input of a wallet](#the-head-of-a-table).
- `cid` is the CID of the rule. `summary` and `fail` have 1 to 160 characters and `details` has 1 to 1,200. All three are optional. They are one line and have no control characters and no invisible ones.
- `names` is the CID of a raw block with [names](#names) for the rule. It is optional too. There are no other keys.

The texts and the names are the word of the publisher. A checker does not read them.

## Names

A table has no names for its definitions, types and variables. Its author had some, and with them the rule is easier to read. A block of names gives them back. **It is no part of a rule.** Only the entry of a catalog leads to it, so no CID of a rule, a proof or an index depends on it, and no checker needs it for an answer. `ethotype show` prints the rule with the names if they fit, and without them otherwise.

The block is text of at most 262,144 bytes. `bafkreicoj7uravqyadrqqyepklj7s5igmlxpyjsfan4lu5r5ddxymkn64m` has names for [the rule that brings a type](#types-that-a-rule-brings):

```
pcc-names-v1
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

The head is `pcc-names-v1`, and up to 4,096 rows follow. They are the [rows](#rows) of a rule with these differences:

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

## Notices about models

A publisher says in such a list that a model is wrong, or that it describes a chain only before some time. [Notices](notices.md) explains where a wallet finds the lists and what it does with them. A list is a raw block of canonical JSON of at most 32,768 bytes. `bafkreigmqo6aunsy3bi3qinvnudvkrrqsul2dlqtlw2oj6ykcuejnkafzm` is one:

```
{"format":"pcc-notices-v1","models":{"bafyreifetfs4zdv4x7qkhnyyk7hx6ztsfnr2itvcm6d7iqj5q5vv7j37ja":[{"kind":"wrong","reason":"A test."}]}}
```

- `format` is `pcc-notices-v1`, and `models` maps up to 64 CIDs of models to 1 to 8 notices each. It is there, also if it is empty. There are no other keys.
- `{"kind":"wrong","reason":TEXT}` says that the model is wrong. It counts against every verdict on this model.
- `{"chain":N,"kind":"covers","reason":TEXT,"until":TIME}` says that the model describes this chain, only before this Unix time. It counts against a verdict about a block of this chain that is as late or later, and, if the model has parts, a verdict about a chain that nobody names does not count either. `N` is 1 or more and below 2^64, and the time is before the year 10000.
- `reason` is one line of 1 to 160 characters without control and invisible characters.
- `kind` has the form of a name with at most 32 characters. A notice of another kind, or one with other fields, stays in the list and counts against the model, because nobody knows what it says.

## Limits

These are all limits, for the program and for its checker in Lean. They are in one file, [PccLimits.lean](../lean/PccLimits.lean).

| Name | Number | What it limits |
| --- | ---: | --- |
| `block` | 1,048,576 | Bytes of a block |
| `parts` | 16 | Parts of a model or a library |
| `cut` | 1,048,576 | Bytes of text in a part, before it is compressed |
| `cuts` | 5 | How many times that a part can take, if a text would have too many parts |
| `text` | 67,108,864 | Bytes of the text of a model, or of the library on it |
| `upperText` | 16,777,216 | Bytes of the text of a library that rests on another library |
| `libraries` | 4 | Libraries in one check, each on the one before |
| `entries` | 8,192 | Proofs in an index |
| `ruleBytes` | 262,144 | Bytes of the table of a rule |
| `ruleRows` | 2,048 | Rows of a rule |
| `proofBytes` | 1,048,576 | Bytes of the table of a proof |
| `proofRows` | 65,536 | Rows of a proof |
| `rowBytes` | 1,300 | Bytes of a row |
| `proofHeader` | 838 | Bytes of the head of a proof |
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
- `lists` has the blocks of the other kinds: indexes, catalogs, lists of notices, roots and names for a rule. `good` says whether a reader accepts the block, and `because` why it does not. A reader gets a catalog or a list of notices only through a root that names it.

The other keys of the file are the CIDs and verdicts of the examples in this repository.
