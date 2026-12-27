# Can two rules share a proof?

An account lists two candidate payment handlers. The wallet requires both to attempt zero payment to outsiders. It also requires the first to attempt the full balance for the owner.

Run from the [repository root](../../README.md) with the [local demo tools](../../docs/ipfs.md#run-the-whole-exchange-locally).

```sh
./tools/examples graph
```

```mermaid
flowchart BT
    GA["Guarded A"] --> SA["A pays no outsider"]
    GA --> PA["A attempts full payment to owner"]
    GB["Guarded B"] --> SB["B pays no outsider"]
    SA --> R["Candidates and owner match the wallet rule"]
    PA --> R
    SB --> R
```

The [wallet property](Candidates.lean) fixes the [observations](ethotype.toml). Slot 1 supplies handler A, slot 2 supplies handler B and slot 0 supplies the owner. The wallet compares that owner with its own local input. The [test](../../tests/integration/graph_flow.py) starts six private IPFS nodes and a fresh wallet. The wallet needs only the final property CID, account and expected owner.

```sh
ethotype check "$candidates" "$account" --input owner="$alice"
```

The demo checks the six proof CIDs against the online result, then passes the same claims and observations to a fresh [offline verifier](../../docs/ipfs.md#verify-offline). This second process has no access to the wallet’s resolver, CLI or RPC adapter.

## What the proof authors publish

The examples use the [Guarded](../composition/Guarded.lean) property and [A](../composition/A.lean) and [B](../composition/B.lean) proofs from the proxy example. Each of the others has a project with the published rules and a theorem of their own. Each publisher runs `ethotype build` and `ethotype publish`, which prints the CID of their [document](../../docs/catalogs.md). The wallet names all of them in [`ETHOTYPE_INDEXES`](../../docs/ipfs.md#where-a-check-looks-for-proofs).

| Theorem | Its premises |
| --- | --- |
| [SafeA](SafeA.lean): A pays no outsider | A is guarded |
| [PaidA](PaidA.lean): A attempts the full payment to its owner | A is guarded |
| [SafeB](SafeB.lean): B pays no outsider | B is guarded |
| [Link](Link.lean): the rule of the wallet | What the three theorems above say, about the first and the second code input |

The premises are [hypotheses of the theorem](../../docs/authoring.md#compose-proofs). The wallet checks six proofs. SafeA and PaidA both use the same checked fact about A.

| Change | Wallet result |
| --- | --- |
| Both handlers proved and owner matches | PASS |
| Wallet supplies a different owner | FAIL |
| Slot 2 points to code with no proof | UNKNOWN |
| Restore the original code | PASS |
| Replace the shared proof with invalid evidence | UNKNOWN |

In one private run the six compressed proof blocks totaled 9,179 bytes. The fresh wallet received 19,332 bytes over Bitswap, including properties and discovery data. This excludes the installed checker and the RPC reads.

The fixture actually routes calls through slot 1. This rule vets the two listed handlers in a small model of attempted payments. The [proxy example](../composition/) includes a claim about routing.
