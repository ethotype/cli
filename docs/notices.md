# Notices about models

Lean checks a proof against the model that the rule links. Nothing checks that the model describes Ethereum correctly, and a published model cannot be corrected, because its CID follows from its content. Two things can make a correct proof say something untrue:

- The model is found wrong.
- The model, or the rules on it, describe a chain only up to some fork. After the next fork a contract can run in another way than they say. Another chain can differ from the start.

So a publisher can say this in a list of notices. A check reads the lists and answers UNKNOWN where a notice speaks against the model of its rule. **A notice can only take a verdict away.** It never makes a PASS or a FAIL, never chooses a proof and never changes what a rule means.

## What a check does

`ethotype show` prints the CID of a rule's model as `Definitions`, and after it what publishers say against this model.

```console
$ ethotype show sole-exit-permission-48h
…
Property     bafyreibkuglsh7cppx6v572zmgxnqj4xus3ngdt3zrbgflnrdny4p5l4xe
Definitions  bafyreihdtuz4n4lfqcqrjcv5vbtmgi7p25dbuxtlzg7ozxew3lj3ih24ba
Notice       wallet.winterlock.app: The model is known to be wrong. SSTORE refunds are wrong.
```

A check first works as always: it finds a proof and Lean checks it. Only if Lean says PASS or FAIL does the check look for notices about the model. If one speaks against this check, the answer is UNKNOWN with exit code 2, and the reason names the source and the notice.

```console
$ ethotype check sole-exit-permission-48h runtime.hex
UNKNOWN source=runtime Lean accepted a proof, but its verdict does not count, because a notice speaks against the model of this rule. wallet.winterlock.app: The model is known to be wrong. SSTORE refunds are wrong. To let the verdict count anyway, add --accept-model bafyreihdtuz4n4lfqcqrjcv5vbtmgi7p25dbuxtlzg7ozxew3lj3ih24ba
```

The answer does not say whether Lean found PASS or FAIL. With `--json` the result has the same reason and these fields:

```json
{"model":"bafyreihdtu…","notices":[{"applies":true,"kind":"wrong","reason":"SSTORE refunds are wrong.","source":"wallet.winterlock.app"}],"reason":"Lean accepted a proof, but …","verdict":"UNKNOWN"}
```

| Field | Meaning |
|---|---|
| `model` | The CID of the model of the rule. Only there if a list has a notice about it. |
| `notices` | Each notice about the model with its `source`, and `applies`: whether it speaks against this check. A notice that this version cannot read has `"unread":true` in place of its fields. |
| `accepted_model` | The model, if a notice speaks against the check and you accepted the model. Then the verdict stands. |
| `unread_notice_lists` | The sources whose list could not be read, each with `copy_age` in seconds if an older copy was used. It is `null` if nobody knows the age of the copy. |

A result without notices and with every list read has none of these fields.

A notice that does not speak against this check changes nothing in the answer. It is still shown: on stderr for a line, in `notices` for JSON, and as a row of the answer on a terminal. A check of all rules of a domain says it once, not for each rule.

```console
$ ethotype check sole-exit-permission-48h runtime.hex
Notice from wallet.winterlock.app: The model describes chain 1 only before 2027-01-26T14:40:23Z. Amsterdam changes the EVM. It does not speak against this check.
PASS source=runtime proof=bafkreiaczgmuwdbw5jqqpbkpy7qtub7u2x2rjdojgqvrhxe752nbwjlpkm runtime_sha256=eabc7a70…
```

## When a notice speaks against a check

A list maps the CID of a model to notices. Only the notices under the CID of the model of the rule count, and only after Lean gave a verdict. There are two kinds.

| Kind | Says | Speaks against |
|---|---|---|
| `wrong` | The model is wrong. | Every check of a rule on this model, of an address or of a file. |
| `covers` | The model describes the chain with the number `chain`, only before the Unix time `until`, and no chain that no such notice names. | A check of a deployed address on that chain, if the block that the check read has a `timestamp` of `until` or later. Also a check on a chain that no `covers` notice about this model names. |

So the first `covers` notice about a model limits it to the chains that are named. The notices of all lists that a check reads count together: if one of them names chain 1 and another one chain 10, the model describes both. A testnet and a local chain need a notice too. For your own tests on such a chain, [accept the model](#accept-a-model-in-spite-of-a-notice). Without any `covers` notice about a model, nobody has said which chains it describes, and a check does not hold that against it.

The number of the chain is what the service answers to `eth_chainId`. A `covers` notice says nothing about a check of a runtime file, which reads no chain. What cannot be found out counts against the model: if the service does not say which chain it serves, or the block has no time, the answer is UNKNOWN.

The time is the time of the block that the check read, not the time of your clock. A publisher who wants to warn earlier writes an earlier time.

A notice of a kind that this version does not know, or with fields that it cannot read, counts against the model for every check. The reason says so and asks you to update Ethotype. Its text is not shown.

## Accept a model in spite of a notice

Read the notice. If you still want the verdict, name the model with its exact CID:

```console
$ ethotype check sole-exit-permission-48h runtime.hex --accept-model bafyreihdtuz4n4lfqcqrjcv5vbtmgi7p25dbuxtlzg7ozxew3lj3ih24ba
Notice from wallet.winterlock.app: The model is known to be wrong. SSTORE refunds are wrong. You accept the model with --accept-model, so the verdict stands.
PASS source=runtime proof=bafkreiaczgmuw… runtime_sha256=eabc7a70… accepted_model=bafyreihdtuz4n4lfqcqrjcv5vbtmgi7p25dbuxtlzg7ozxew3lj3ih24ba
```

The line of a verdict that stands against a notice ends with `accepted_model=`, so a script can tell it from a verdict that nobody questions. The option accepts one model. Repeat it for rules on several models. A CID of another model changes nothing, and a value that is no model CID is a wrong command line. There is no way to accept all models at once.

## Where the lists come from

| The rule is named as | Lists that count |
|---|---|
| `DOMAIN/NAME`, or `DOMAIN` for all of its rules | The list of that domain and the list of `ethotype.eth`. For a rule from `wallet.winterlock.app` these are the lists of `wallet.winterlock.app` and `ethotype.eth`. |
| `ROOT_CID/NAME`, or `ROOT_CID` for all of its rules | The list in that root and the list of `ethotype.eth`. |
| A name in `ethotype.toml` that `ethotype add`, `init` or `prove` saved from a domain or a root, so its entry has a `source` | The list of that domain or root and the list of `ethotype.eth`, also in a project with contracts and rules of its own. |
| A property CID, a fetched copy, or a rule of your own project | The list of `ethotype.eth`. |

**A root with a CID never changes, and neither do its notices.** If the publisher warns about the model later, a rule that you read or saved by the CID of a root never hears of it. `add`, `init` and `prove` say so. Use DOMAIN/NAME if the publisher has a domain.

`ethotype check --local` gives a rule that the folder saved under several names one answer, so the lists of all domains and roots that it was saved from count for it. One command asks up to 16 of them and `ethotype.eth`. If a folder names more, it says which list it has not read, and the next command asks for that one.

A domain has [one record](catalogs.md#name-the-root-in-your-domain), and it names the root that has its rules, its notices and its proofs. A root that can be read and names no list says that this publisher has no notices. Then there is nothing to warn about.

`ethotype.eth` is the one source that comes with the program. It is the home of the protocol and publishes notices only, no rules and no proofs. Its list is published like every other one, and nothing else about notices is built in. **It always has a list, which can be empty.** So an empty record, a name without a resolver or a root without a list is no answer there, but a lookup that failed. The last list keeps counting. This also holds if you name `ethotype.eth` in `ETHOTYPE_NOTICES`.

Only a DNS answer with a valid DNSSEC signature counts here. Ethotype never reads a list by an unsigned answer, also not with a warning. ENS has no signatures that a wallet could check without a node of its own. So [two public Ethereum services](install.md#online-checks) have to give the same answer, also that there is no record. If you have set your own service in `ENS_RPC_URL`, Ethotype asks only that one and trusts it.

`ETHOTYPE_NOTICES` replaces all of these sources, for every rule:

```sh
export ETHOTYPE_NOTICES=example.org,bafkrei…   # up to 8 domains or CIDs of roots
export ETHOTYPE_NOTICES=none                   # read no list
```

A value that is neither is an error, and the check answers UNKNOWN. A service on a machine without a network gets the root and its list as blocks in the [folder of `ETHOTYPE_BLOCKS`](ipfs.md#blocks-from-a-folder) and names the CID of the root in `ETHOTYPE_NOTICES`. Somebody has to bring it new ones when there are any.

Ethotype downloads a whole list and looks for the model on your machine. So a resolver sees the name `_dnslink.etho.<domain>.`, the Ethereum services see that your address asks for `ethotype.eth` or another name in ENS, and a gateway sees the CIDs of the root and the list. None of them learns from this which rule or model you check. Your own resolver is asked first. If it gives no signed answer, or none after one second, Ethotype asks 1.1.1.1 too, which then sees the name. With `IPFS_PATH` or `ETHOTYPE_DNS_SERVER` set, 1.1.1.1 is never asked. With `IPFS_PATH` set, the blocks also come through your own node. The Ethereum services are asked all the same, because no node of IPFS knows the record. To ask no public one, set `ENS_RPC_URL` to your own on mainnet. `ETH_RPC_URL` serves contracts and is never asked for a list, so with that one alone the public services still see the name.

## How old a list can be

A check must not get slow or fail because of a list. So Ethotype keeps the last list that it read from each domain, with the time, in `$XDG_CACHE_HOME/ethotype/notices`, normally `~/.cache/ethotype/notices`.

- A copy that is less than a day old is used, and nobody is asked.
- After a day Ethotype asks again, beside the check. It waits at most four seconds for the answer, counted from the start of the lookup.
- If asking fails, the check uses the copy and gives its verdict. It asks again after an hour at the earliest.
- If no answer came in the four seconds, the next lookup gets eight, and those after it sixteen, until the domain answers. So a slow network gets the list in the end. Where the lookup is blocked, one check in an hour takes up to sixteen seconds.
- If the copy is older than a week, or there is none, a check that could not read the list says so in one line on stderr and in `unread_notice_lists`, and gives its verdict.
- If the clock of the machine was set back after a copy was read, nobody knows how old the copy is. It keeps counting. Ethotype asks at once, and if that fails, the check says that the copy is of unknown age until the domain answers.

```
The list of notices of ethotype.eth could not be read. No public Ethereum service gave the text record eth.ethotype of ethotype.eth. Set ENS_RPC_URL to use your own. The copy in use is 8 days old, so a notice about a model can go unseen.
```

The time of a copy is the time at which the domain named the list. Commands can run side by side, and one can come to its answer late. It then uses what another one has read after that, and never puts an older list back.

A list from a root that is named by its CID is read each time and has no copy. The check waits at most four seconds for it.

This has a price, and you should know it:

- **A new notice reaches a machine up to a day late.**
- **Whoever can block the lookup can hide a new notice.** That is somebody who controls your network, your resolver or the gateways. For a name in ENS one of the two Ethereum services is enough, with an answer that differs. For a week after the last read nothing shows this. After that every check says that the list could not be read, for as long as the lookup is blocked, and still gives its verdict. A script that does not read stderr or `unread_notice_lists` never notices.
- **Whoever can answer DNS in place of the domain can repeat an old signed answer.** It names the old root, and the machine takes that for a fresh read. So a new notice stays hidden without a sign until the old signature expires. The zone decides when that is, often after days or weeks. Then the week above begins.
- **Two Ethereum services that lie in the same way can replace the list of `ethotype.eth`**, or of another name in ENS. They can name an old root, which hides a new notice for as long as they do. They can also name a root of their own, with notices that nobody has published, or without one that your machine has read before.
- **Whoever controls the name `ethotype.eth` can turn a PASS into UNKNOWN for everybody**, with a notice against the model, and can take a notice back. They can never turn anything into a PASS or a FAIL this way, and neither can those services. You can [accept the model](#accept-a-model-in-spite-of-a-notice) or name other sources.
- Nobody can add a notice for a domain in DNS without its signature. A notice that your machine has read keeps counting while the list cannot be read, however long.
- An answer "no such record" counts only with a proof. For DNS that is a DNSSEC signature, and only BIND `delv` can check one here, because the validator that is part of Ethotype verifies records and not their absence. For ENS it is an empty text record from two Ethereum services or from your own, and for `ethotype.eth` nothing counts as one. Without a proof the lookup has failed, and the check says so like in every other case. So nobody can hide a list by saying that there is none.
- Whoever can write into the folder of copies can hide notices. Ethotype uses the folder only if it and the folders above it are yours and nobody else can write to them. With `ETHOTYPE_NO_CACHE=1` there are no copies and every check asks.

If a verdict must not stand on an old list, treat a result with `unread_notice_lists` as UNKNOWN in your own code.

## Publish a list

Write the notices in a TOML file, one table for each.

```toml
[[notices]]
model = "bafyreihdtuz4n4lfqcqrjcv5vbtmgi7p25dbuxtlzg7ozxew3lj3ih24ba"
kind = "covers"
chain = 1
until = 1800974423
reason = "Amsterdam changes the EVM."

[[notices]]
model = "bafyreihdtuz4n4lfqcqrjcv5vbtmgi7p25dbuxtlzg7ozxew3lj3ih24ba"
kind = "wrong"
reason = "SSTORE refunds are wrong."
```

`model` is what `ethotype show` prints as `Definitions`. `kind` is `wrong` or `covers`, and only `covers` has `chain` and `until`. `reason` is one line of up to 160 characters. With Kubo running and `IPFS_PATH` set, publish the list:

```console
$ ethotype publish notices notices.toml --domain example.org
Reading what example.org publishes now…
bafyreihdtu…  The model describes chain 1 only before 2027-01-26T14:40:23Z. Amsterdam changes the EVM.
bafyreihdtu…  The model is known to be wrong. SSTORE refunds are wrong.
list of notices bafkreigbyv2hzjmsqhloksajrgfz66advocsb5ndh36dejlr3orapoxvya (241 bytes)
root bafkreifl6dmqmxnsgc3sglmx5jcgrqcfkah2a6uwfzghibk2bak2yqxwlq (239 bytes)
Compared with bafkreidn3bllbyxdyclcy2kbyielq67nmajz7fb4465nt2jqaswk2elvra, the present root of example.org: rules kept, notices new, proofs kept.
Put this record in place of the present one, before you publish anything else for the domain:
_dnslink.etho.example.org. IN TXT "dnslink=/ipfs/bafkreifl6dmqmxnsgc3sglmx5jcgrqcfkah2a6uwfzghibk2bak2yqxwlq"
bafkreifl6dmqmxnsgc3sglmx5jcgrqcfkah2a6uwfzghibk2bak2yqxwlq
```

The command checks that each CID names a model, pins the list and prints the CID of a root with it on stdout. With `--domain` that root keeps the [rules and proofs of the domain](catalogs.md#what-a-command-replaces-and-what-it-keeps), and the command prints the record on stderr. It changes no domain. Only the owner of the domain can set the record, and a DNS zone must be signed.

A new list replaces the earlier one, so keep every notice that still holds. To withdraw all notices, publish a file with the single line `notices = []` and set the record to its root. Keep a node serving the blocks. Whoever publishes rules or proofs for the domain later keeps the list, because `ethotype publish --domain` reads it first and refuses to go on without it.

Readers see a change after a day at the latest, if nobody blocks their lookup.

## Format

A list is a raw IPFS block of canonical JSON, up to 32 KiB, like a catalog. [The format](format.md#notices-about-models) describes it byte for byte. It has notices about up to 64 models, 1 to 8 for each, or none at all.

A later version can add kinds and fields. A notice that this version cannot read as `wrong` or `covers` stays in the list, counts against its model and never shows its text. A block that is no list at all is treated like a lookup that failed.

The reason is the publisher's word. Nobody verifies it, and Ethotype prints it only inside a line that starts with other words, so it cannot look like a verdict.

## Run it locally

The unit tests try every state of both sources with every verdict and compare each answer with the same check without notices. The [black-box test](../tests/lean/test-notices) checks real proofs with lists from a folder of blocks. The [private flow](../tests/integration/notices_flow.py) uses fixture answers for DNS and ENS, real isolated Kubo nodes, Anvil and Lean.

```sh
cargo test notice
tools/test notices          # real proofs, with lists from a folder
tools/test flow/notices     # needs Kubo and Foundry
```
