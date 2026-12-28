# Notices about rules, models and chains

Lean checks a proof against the rule and its model. Nothing checks that a rule asks the right question, or that a model describes Ethereum correctly, and neither can be corrected once it is published, because its CID follows from its content. So a correct proof can say something untrue:

- The rule or the model is found wrong.
- The model describes a chain only up to some fork, and after the next one a contract can run in another way. Another chain can differ from the start.
- The program that has checked the proof accepts false ones.

A publisher can say each of these in [their document](catalogs.md). A check reads two documents, that of the domain of the rule and that of `ethotype.eth`. **What they say can only take a verdict away.** It never makes a PASS or a FAIL, never chooses a proof and never changes what a rule means.

## Whose word counts

| About | Whose word counts | What it can say |
|---|---|---|
| A rule | The domain that the rule was taken from | `outdated`, `wrong` |
| A model | That domain, for its own rules, and `ethotype.eth`, for all | `outdated`, `wrong` |
| Lean and the checker of Ethotype | `ethotype.eth` | `outdated`, `wrong` |
| Which model describes a chain now | Both. Each one that knows the model on this chain has to agree, and at least one has to know it. | The model, or that nobody has described the fork yet |

So nobody else can revoke the rule of an author, and one row of `ethotype.eth` is enough if a version of Lean turns out to accept false proofs.

- After `wrong` the answer is UNKNOWN. A kind that this version does not know counts as `wrong` too, and the message asks you to update Ethotype.
- After `outdated` the verdict stands, and a line names the current rule or model. Nothing that you have saved changes by itself. [`ethotype update`](catalogs.md#inspect-and-adopt) takes the new rule.

## What a check does

A check first works as always: it finds a proof and Lean checks it. Only if Lean says PASS or FAIL does the check look at what the publishers say. If something speaks against this check, the answer is UNKNOWN with exit code 2, and the reason names the source.

```console
$ ethotype check quiet-transfer 0xC02aaA39b223FE8D0A0e5C4F27eAD9083C756Cc2
UNKNOWN … Lean accepted a proof, but its verdict does not count, because a notice speaks against the model of this rule. ethotype.eth: The model is known to be wrong. SSTORE refunds are wrong. To let the verdict count anyway, add --accept-model bafyreifhdkahmzehxnn4v3pdmvdwxt5u5yowvinhyqpi45z33wwvvlclla
```

The answer does not say whether Lean found PASS or FAIL. What does not speak against this check changes nothing in the answer. It is still shown: on stderr for a line, in `notices` for JSON, and as a row of the answer on a terminal. A check of all rules of a domain says it once, not for each rule. `ethotype show` prints all that the publishers say about a rule and its model.

With `--json` the result has these fields, each only if there is something to say:

| Field | Meaning |
|---|---|
| `model` | The CID of the model of the rule |
| `notices` | What the publishers say about this rule, its model and the programs that check, each with its `source`, its `kind` and `applies`: whether it speaks against this check. For `outdated` and `wrong` there is also `old`, `reason` and maybe `by`. `covers` says which `chain` the model describes `from` when on, maybe `until` when and with which `fork`. One that this version cannot read has `"unread":true`. |
| `unknown_place` | Why nobody says that the model describes this chain now |
| `fork_confirmed` | `false` if a place names a fork and no service could confirm it, so that the verdict counts by the time of the block |
| `accepted_model` | The model, if something speaks against it and you accepted it. Then the verdict stands. |
| `unread_notice_lists` | The sources that could not be read, each with `copy_age` in seconds if an older copy was used. It is `null` if nobody knows the age of the copy. |

## Does the model describe this chain now?

A check of an address on a chain needs a publisher who says so, if the rule is on a model of the EVM. Each document has a list of [places](catalogs.md#say-which-model-describes-a-chain): this chain is described by this model from this time on.

1. A list knows the model on this chain if it has a row with both.
2. In such a list, the last row counts that has begun at the time of the block. It must name the model.
3. If this row names a fork, Ethotype asks the Ethereum service with `eth_config` which fork the chain runs. If the two differ, the answer is UNKNOWN. If your own service does not know this question, a public one is asked. It names no address.
4. Every list that knows the model has to agree, and at least one has to know it.

So **after a fork that nobody has described yet, the answer is UNKNOWN** and never a PASS that nobody has checked for the new rules. The same holds for a chain that no list names, such as a testnet:

```
UNKNOWN … because nobody says that the model of this rule describes this chain now. …
```

- A check of a runtime file reads no chain and needs no place. Neither does a rule that uses nothing but the bytes, because its model has no parts.
- The `[[places]]` in the `ethotype.toml` of your folder count like those of one more publisher in every check from there. So say there which model describes your own local chain. They cannot overrule the others.

  ```toml
  [[places]]
  chain = "eip155:31337"
  from = 0
  model = "<MODEL_CID>"
  ```

- What cannot be found out counts against the model: if the service does not say which chain it serves, or the block has no time, the answer is UNKNOWN. The time is that of the block that the check read, not that of your clock.
- If no service reports a fork, the time alone decides. A line and `fork_confirmed` say so.

## Accept a model in spite of a notice

Read what the publisher says. If you still want the verdict, name the model with its exact CID:

```console
$ ethotype check quiet-transfer "$address" --accept-model bafyreifhdkahmzehxnn4v3pdmvdwxt5u5yowvinhyqpi45z33wwvvlclla
Notice from ethotype.eth: The model is known to be wrong. SSTORE refunds are wrong. You accept the model with --accept-model, so the verdict stands.
PASS … accepted_model=bafyreifhdkahmzehxnn4v3pdmvdwxt5u5yowvinhyqpi45z33wwvvlclla
```

This also works if no list says that the model describes the chain. The line of such a verdict ends with `accepted_model=`, so a script can tell it from a verdict that nobody questions. The option accepts one model. Repeat it for rules on several models. A CID of another model changes nothing, and a value that is no model CID is a wrong command line. There is no way to accept all models at once.

**No option lets a verdict stand if the rule itself or the program is wrong.** There is another one to use in its place: the rule in `by`, or a newer Ethotype.

## Which documents are read

| The rule is named as | Documents that count |
|---|---|
| `DOMAIN/NAME`, or `DOMAIN` for all of its rules | That of the domain and that of `ethotype.eth` |
| `CID/NAME`, or `CID` for all rules of a document | This document and that of `ethotype.eth` |
| A name in `ethotype.toml` that `ethotype add`, `init` or `prove` saved from a domain or a document, so its entry has a `source` | That of the source and that of `ethotype.eth`, also in a project with contracts and rules of its own |
| A property CID, a fetched copy, or a rule of your own project | That of `ethotype.eth` |

**A document with a CID never changes, and neither does what it says.** If the publisher finds a mistake later, a rule that you read or saved by the CID of a document never hears of it. `add`, `init` and `prove` say so. Use DOMAIN/NAME if the publisher has a domain.

`ethotype check --local` gives a rule that the folder saved under several names one answer, so the documents of all sources that it was saved from count for it. One command asks up to 16 of them and `ethotype.eth`. If a folder names more, it says which one it has not read, and the next command asks for that one.

A document that can be read and says nothing about a rule has no notice about it. Then there is nothing to warn about.

`ethotype.eth` is the one source that comes with the program. It is the home of the protocol and publishes no rules of its own. [Its document](../catalogs/ethotype.eth.toml) is published like every other one, and nothing else about it is built in. **It always has places.** So an empty record, a name without a resolver or a document without places is no answer there, but a lookup that failed. The last document keeps counting. This also holds if you name `ethotype.eth` in `ETHOTYPE_NOTICES`.

Only a DNS answer with a valid DNSSEC signature counts here. Ethotype takes no notice from an unsigned answer, also not with a warning. ENS has no signatures that a wallet could check without a node of its own. So [two public Ethereum services](install.md#online-checks) have to give the same answer, also that there is no record. If you have set your own service in `ENS_RPC_URL`, Ethotype asks only that one and trusts it.

`ETHOTYPE_NOTICES` replaces all of these sources, for every rule:

```sh
export ETHOTYPE_NOTICES=example.org,bafyrei…   # up to 8 domains or CIDs of documents
export ETHOTYPE_NOTICES=none                   # ask nobody
```

Each source that you name can speak about everything: the rule, its model and the program. With `none`, nobody says which model describes a chain, and no verdict is held back for that. A line says so. Any other value is an error, and the check answers UNKNOWN. A service on a machine without a network gets the document as a block in the [folder of `ETHOTYPE_BLOCKS`](ipfs.md#blocks-from-a-folder) and names its CID in `ETHOTYPE_NOTICES`. Somebody has to bring it a new one when there is any.

Ethotype downloads a whole document and looks for the rule and its model on your machine. So a resolver sees the name `_dnslink.etho.<domain>.`, the Ethereum services see that your address asks for `ethotype.eth` or another name in ENS, and a gateway sees the CID of the document. None of them learns from this which rule or model you check. Your own resolver is asked first. If it gives no signed answer, or none after one second, Ethotype asks 1.1.1.1 too, which then sees the name. With `IPFS_PATH` or `ETHOTYPE_DNS_SERVER` set, 1.1.1.1 is never asked. With `IPFS_PATH` set, the blocks also come through your own node. The Ethereum services are asked all the same, because no node of IPFS knows the record. To ask no public one, set `ENS_RPC_URL` to your own on mainnet. `ETH_RPC_URL` serves contracts and is never asked for a record, so with that one alone the public services still see the name.

## How old a list can be

A check must not get slow or fail because of a list. So Ethotype keeps what the last document of each domain says about this, with the time, in `$XDG_CACHE_HOME/ethotype/notices`, normally `~/.cache/ethotype/notices`.

- A command that names a domain, like `ethotype check example.org/size-limit`, reads its document in any case. What it says counts at once and takes the place of the copy.
- Otherwise a copy that is less than a day old is used, and nobody is asked. This is so for `ethotype.eth` and for a rule that you have saved.
- After a day Ethotype asks again, beside the check. It waits at most four seconds for the answer, counted from the start of the lookup.
- If asking fails, the check uses the copy and gives its verdict. It asks again after an hour at the earliest.
- If no answer came in the four seconds, the next lookup gets eight, and those after it sixteen, until the domain answers. So a slow network gets the list in the end. Where the lookup is blocked, one check in an hour takes up to sixteen seconds.
- If the copy is older than a week, or there is none, a check that could not read the list says so in one line on stderr and in `unread_notice_lists`, and gives its verdict.
- If the clock of the machine was set back after a copy was read, nobody knows how old the copy is. It keeps counting. Ethotype asks at once, and if that fails, the check says that the copy is of unknown age until the domain answers.

```
The document of ethotype.eth could not be read. No public Ethereum service gave the text record eth.ethotype of ethotype.eth. Set ENS_RPC_URL to use your own. The copy in use is 8 days old, so a notice can go unseen.
```

The time of a copy is the time at which the domain named the list. Commands can run side by side, and one can come to its answer late. It then uses what another one has read after that, and never puts an older list back.

A document that is named by its CID is read each time and has no copy. The check waits at most four seconds for it.

This has a price, and you should know it:

- **A new notice of `ethotype.eth`, or one about a rule that you have saved, reaches a machine up to a day late.**
- **Whoever can block the lookup can hide a new notice.** That is somebody who controls your network, your resolver or the gateways. For a name in ENS one of the two Ethereum services is enough, with an answer that differs. For a week after the last read nothing shows this. After that every check says that the list could not be read, for as long as the lookup is blocked, and still gives its verdict. A script that does not read stderr or `unread_notice_lists` never notices.
- **Whoever can answer DNS in place of the domain can repeat an old signed answer.** It names the old document, and the machine takes that for a fresh read. So a new notice stays hidden without a sign until the old signature expires. The zone decides when that is, often after days or weeks. Then the week above begins.
- **Two Ethereum services that lie in the same way can replace the list of `ethotype.eth`**, or of another name in ENS. They can name an old document, which hides a new notice for as long as they do. They can also name one of their own, with notices that nobody has published, or without one that your machine has read before.
- **Whoever controls the name `ethotype.eth` can turn a PASS into UNKNOWN for everybody**, with a notice against the model or without its places, and can take a notice back. They can never turn anything into a PASS or a FAIL this way, and neither can those services. You can [accept the model](#accept-a-model-in-spite-of-a-notice) or name other sources.
- Nobody can add a notice for a domain in DNS without its signature. A notice that your machine has read keeps counting while the list cannot be read, however long.
- An answer "no such record" counts only with a proof. For DNS that is a DNSSEC signature, and only BIND `delv` can check one here, because the validator that is part of Ethotype verifies records and not their absence. For ENS it is an empty text record from two Ethereum services or from your own, and for `ethotype.eth` nothing counts as one. Without a proof the lookup has failed, and the check says so like in every other case. So nobody can hide a list by saying that there is none.
- Whoever can write into the folder of copies can hide notices. Ethotype uses the folder only if it and the folders above it are yours and nobody else can write to them. With `ETHOTYPE_NO_CACHE=1` there are no copies and every check asks.

If a verdict must not stand on an old list, treat a result with `unread_notice_lists` as UNKNOWN in your own code.

## Publish a notice

Write it into `ethotype.toml` of your project, or into a file of its own, and publish that with a running [Kubo node](catalogs.md#publish-from-a-shared-node).

```toml
[[replaced]]
old = "bafyreihxnkkztncqleg6ufb33prx4xc47b3xfavwrrxkhf3ewukzzb4ahq"
by = "bafyreiazgdm32wodvtsgfo3cdne3nzw766paeqzrgqxgvkajjdy2gbbemq"
kind = "wrong"
reason = "It gives PASS to contracts whose owner can never switch: one runs out of gas on far memory, another waits for a time in slot 3."
```

```sh
ethotype publish catalog notices.toml --domain example.org
```

The document keeps the rules and proofs of the domain, and the command prints the record to set. [Say what is replaced](catalogs.md#say-what-is-replaced) and [which model describes a chain](catalogs.md#say-which-model-describes-a-chain) explain all fields, and [the format](format.md#what-is-replaced) describes them byte for byte. The reason is one line of up to 160 characters.

A row stays in every later document, so nobody loses it by publishing something else. To take it back, publish it with the kind `withdrawn`. Readers see a change after a day at the latest, if nobody blocks their lookup.

The reason is the publisher's word. Nobody verifies it, and Ethotype prints it only inside a line that starts with other words, so it cannot look like a verdict.

Version 0.3 had a list of notices of its own. Ethotype still [reads it](format.md#roots-of-version-03).

## Run it locally

The unit tests try every state of both sources with every verdict and compare each answer with the same check without notices. The [black-box test](../tests/lean/test-notices) checks real proofs with documents from a folder of blocks. The [private flow](../tests/integration/notices_flow.py) uses fixture answers for DNS and ENS, real isolated Kubo nodes, Anvil and Lean.

```sh
cargo test notice
tools/test notices          # real proofs, with documents from a folder
tools/test flow/notices     # needs Kubo and Foundry
```
