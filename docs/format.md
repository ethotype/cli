# The formats

**The formats are defined in [github.com/ethotype/protocol](https://github.com/ethotype/protocol), as a program in Lean.** Give it any bytes, and it says whether they are a rule, a model, a library, a proof, a document or names. Give it a question with its proofs, and it says PASS, FAIL or UNKNOWN. To write a checker of your own, begin there. It has diagrams and test files for every language. To use Ethotype you need none of it. Start with [IPFS](ipfs.md) or [authoring](authoring.md) instead.

| What | Defined in |
| --- | --- |
| Blocks, CIDs and the one spelling of DAG-CBOR | [Blocks.lean](https://github.com/ethotype/protocol/blob/main/Ethotype/Blocks.lean) |
| A rule, its inputs and its rows | [Rule.lean](https://github.com/ethotype/protocol/blob/main/Ethotype/Rule.lean), [Table.lean](https://github.com/ethotype/protocol/blob/main/Ethotype/Table.lean) |
| A type that a rule brings, named by its shape | [Table.lean](https://github.com/ethotype/protocol/blob/main/Ethotype/Table.lean) |
| A model or a library, how it is cut, and its text | [Model.lean](https://github.com/ethotype/protocol/blob/main/Ethotype/Model.lean), [Text.lean](https://github.com/ethotype/protocol/blob/main/Ethotype/Text.lean) |
| A proof and its first line | [Proof.lean](https://github.com/ethotype/protocol/blob/main/Ethotype/Proof.lean) |
| What a proof has to prove | [Statement.lean](https://github.com/ethotype/protocol/blob/main/Ethotype/Statement.lean) |
| From a question and its proofs to an answer | [Check.lean](https://github.com/ethotype/protocol/blob/main/Ethotype/Check.lean) |
| The document of a publisher, and a page of older proofs | [Document.lean](https://github.com/ethotype/protocol/blob/main/Ethotype/Document.lean) |
| What a verdict is worth after a rule was replaced or a chain had a fork | [Standing.lean](https://github.com/ethotype/protocol/blob/main/Ethotype/Standing.lean) |
| Names for the parts of a rule | [Labels.lean](https://github.com/ethotype/protocol/blob/main/Ethotype/Labels.lean) |

The definition says what is right. This page has what a program needs beside that.

## How a check works

The order matters. The meaning of the question is fixed before anything is read that a stranger wrote for the proof.

1. Compare every block with its CID, and read the blocks of links and the heads. The rule comes from the CID that the question names, and the model from the rule. Compare the head of each proof with the rule and the contract that it is needed for.
2. Load `Init` and `Std` of the Lean of the model from the installed Lean, and the text of the model on them. A text with a control character or a line separator in a name is no model: whoever prints such a name would print a line that the author of the model made up.
3. Read every rule of the graph on the model alone. The kernel adds the types that a rule brings and checks the rule against its type. Compare the table with [the one table](https://github.com/ethotype/protocol/blob/main/Ethotype/Table.lean) of this rule. What a rule and its types use is held to the same three axioms as a proof. On a model with parts, [only the model reads code](https://github.com/ethotype/protocol/blob/main/Ethotype/Check.lean): a rule and its types use no name of `Init` or `Std` that has `ByteArray` in its type, except `ByteArray` itself. A field out of a structure counts as the constructor of that structure, because a `String` is built on a `ByteArray`. A rule on the model without parts reads the bytes itself.
4. Write the statement of every proof, and let the kernel check on the model, with the types of the rules, that it is a proposition for every evaluator.
5. Only now read the libraries, from the lowest one upwards.
6. Add the types that the rules bring where no library has them. Where a library declares one, its shape must have the same hash there, and all that the kernel derived from it, the constructors and the recursors with their rules, must be the same as on the model alone.
7. For each proof compare the names in its table with what it may use, and let the kernel check its evaluator and then the proof against its statement. Look for axioms.
8. Put the proofs together. Apply each one to its contracts and to those of its premises, and let the kernel check the result: what its claim says about these contracts, without any premise. The last one answers the question.
9. Compute the answers.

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

**The limits down to `rows` are part of the format.** `tests/lean/test-definition` compares them with the definition, all but `cuts`, `text`, `upperText`, `libraries` and `nodes`. Whatever exceeds them is UNKNOWN for every checker. The limits after that depend on the machine and on the kernel. A checker with other ones may answer UNKNOWN where this one has a verdict, or the other way round. It never has the opposite verdict.

A step is what the kernel of Lean counts against `maxHeartbeats`, about one small allocation of memory. The depth is its `maxRecDepth`. Each rule, statement, evaluator, proof, model and library begins to count from zero, and so does each row of values. So a row that uses up its steps never changes the answer for another one.

Two checkers can also differ about a model that repeats a name of Lean outside of `Init` and `Std`. Ours imports some more modules for itself and takes such a name only as it is there, because whoever reads a rule may know the name from Lean. This too only refuses more.

## Documents

**A reader refuses the whole document** if one field is wrong. It treats this as a lookup that failed, so the last document that it has keeps counting. A document repeats some facts about what it links, such as the model of a rule. A reader that uses such a copy compares it with the block. If only a copy is false, that ends its row and no other one. A check by Ethotype takes these facts from the blocks alone, so a false copy cannot change its answer.

**Unknown keys are ignored,** and whoever writes a new document for the same name keeps them. So a later version can add something, on one condition: it may only add places to look. An old reader has the same verdicts then, or UNKNOWN because it finds less. Whatever can take a verdict away needs `ethotype-document-v2`, which an old reader refuses.

**What a document calls a model is only words.** `models` has what a publisher calls a model, what the model describes and what it leaves out. No check reads this list. `ethotype show` prints the words of the document that the rule came from, and for a model without parts the name `code-alone`, which every reader uses.

**Names count only on the model of the rule.** The definition says whether a block of names is written correctly and belongs to the rule. Whoever shows them needs the model for three more questions: `Init`, `Std` and the model declare none of these names, no definition is called `x.size` beside a definition `x` that is a value, and no variable is called like the first part of a name that they declare. If any of this is not so, no name of the block is used.

## Indexers

An indexer is a service with a document that lists the proofs of everybody. It has an address in place of a domain. It can leave a proof out and cannot make a verdict. Only the `indexers` in the document of `ethotype.eth` count, in their order.

| Request | Answer |
| --- | --- |
| `GET ADDRESS/document` | The bytes of its document, as `application/vnd.ipld.dag-cbor`, with the CID in quotation marks as `ETag`. With the same `If-None-Match` the answer is 304. |
| `GET ADDRESS/ipfs/CID` | The bytes of a block that the document or one of its pages links, as `application/vnd.ipld.raw` |
| `POST ADDRESS/document` | Takes a document with `proofs`, and with the proofs themselves in `blocks`. The answer is JSON, `{"document": CID, "proofs": [CID]}` with the proofs that it lists now, or `{"error": TEXT}`. `?name=DOMAIN`, up to 8 times, says who has published the rules. An indexer that does not know a rule can read these documents before it answers. |

Both answers to `GET` have the header `Access-Control-Allow-Origin: *`, so that a page in a browser can read them. All answers have at most 1,048,576 bytes, and a reader follows no redirect. It checks each block against its CID, and the form of the document, because it knows no CID for that one.

## Where a domain names its document

A name in DNS has one TXT record at `_dnslink.etho.DOMAIN` with the text `dnslink=/ipfs/DOCUMENT`.

A name in ENS has the text record with the key `eth.ethotype` on `NAME.eth` itself. Its value is `ipfs://DOCUMENT`, 66 characters with nothing before or after them. An IPNS name, a path, a CID alone and the address of a gateway are wrong. Only an empty value says that the name has no document. A reader that gets anything else, or an error, has not found out what the name publishes.

ENS has a record for the address of a website, which one name can use once and for one purpose. A text record leaves that one alone and needs no subname. It also makes publishers possible to find, because a resolver writes each change into its log. The second search field of these two events is the Keccak-256 of the key, for `eth.ethotype` `87ef8a99d159d868c9cba060bec7dde91443534383c6b69a5dbc5344f257f57d`:

- `TextChanged(bytes32 indexed node, string indexed indexedKey, string key, string value)` in resolvers of the first ENS. The entry has only the hash of the name.
- `TextUpdated(uint256 indexed recordId, string indexed keyHash, string key, string value)` in [resolvers of ENSv2](https://docs.ens.domains/ensv2/indexing). The entry has the number of a record and no name. `Linked(uint256 indexed recordId, bytes32 indexed node, bytes name)` in the log of the same resolver says which names have this record. One record can belong to several names, and a name without a link of its own has the record of the root name.

So one query for each of the two events finds the candidates, and the names have to be found after that. **Such an entry is only a hint.** Anybody can write a contract that logs it, and the value and the links can have changed since. A reader takes the value that the name has now.

[Publishing under a domain](catalogs.md) and [notices](notices.md) say how Ethotype looks a record up. A checker of proofs needs none of this.

## Test vectors

[golden.json](../tests/data/golden.json) has small blocks of every kind with their CIDs and what a checker must answer, and [vectors.json](../tests/data/documents/vectors.json) has documents. `tests/lean/test-golden` and `cargo test` ask the program for all answers. `tests/lean/test-definition` asks the definition in Lean for the same, and for blocks that are exactly as large as a limit and one larger. So a difference between the two shows.

- `blocks` maps each CID to its block in base64.
- `checks` has a question under each name. `contracts` are the contract and then the contracts of its `code:` inputs, in hex. `values` are the rows of values. `proofs` are all proofs, premises first and the proof of the question last, each with the CID of its rule, its own CID, the `contracts` that it is about and the places of its `premises` in this list. `answers` has PASS, FAIL, UNKNOWN or UNCOVERED for each row. UNCOVERED is an UNKNOWN of the claim `IF`. If `answers` is null, a checker must refuse, and `because` says why.
- `lists` has the blocks of the other kinds: documents, pages and names for a rule. `good` says whether a reader accepts the block, and `because` why it does not.

The other keys of the file are the CIDs and verdicts of the examples in this repository.
