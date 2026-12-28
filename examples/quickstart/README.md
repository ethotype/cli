# Verify two exit proofs offline

From the checkout, run `cargo build --release`, then `./tools/examples quickstart`. The [demo](../../tests/integration/quickstart.py) uses the same [offline verifier](../../src/verifier.rs) as `ethotype check`. It checks both the rule and the proof against the supplied runtime bytes.

```text
PASS  ImmediateExit  The owner can switch in one call.
FAIL  VendorVeto     The vendor can block the switch.
```

The demo succeeds when Lean establishes both results. A failed proof check would produce UNKNOWN.

## Inspect the question

The [Lean rule](../wallet-rules/RightToExit.lean) asks whether the owner can change implementations within 172,800 seconds. [RightToExit.expr](RightToExit.expr) is its 193-byte expression table, and [Exit.zlib](Exit.zlib) holds the definitions that it uses, the [model](../../docs/format.md#models). The verifier derives the property CID from these two files, then compares it to the pinned CID.

```text
bafyreibynngugavddxbtfg4oqnivndxpmsm3qrk75s27qbgt7yxlhyxkhe
```

[ImmediateExit](../../tests/contracts/src/Exit.sol) accepts a new implementation directly from the owner. VendorVeto requires prior approval. [The counterexample](../../tests/contracts/Controllers.lean) starts with no approval and a silent vendor.

## Inspect the evidence

Each file is a compressed block. The example uses runtime hex from [tests/contracts/runtime](../../tests/contracts/runtime/). The installed checker reads data from the proof blocks. It never compiles code supplied inside a block.

| File | Compressed bytes | CID |
| --- | ---: | --- |
| ImmediateExit.zlib, a proof | 9,353 | `bafkreihel7fevwzdzfpj3kkykqrg62fco6piq37gufnh5q75op4rxkdsh4` |
| VendorVeto.zlib, a proof | 11,669 | `bafkreidgpowasmhfgfo6rmqkq2fym5pwqqmuberxsi2qodxu4327awriyi` |
| Exit.zlib, the one part of the model | 25,539 | `bafkreicnq7ymdgzweftn57xztxi57s65jjgs6zll46pw3m2u7ba4exqzea` |

## Reproduce from source

With the [full demo prerequisites](../../docs/ipfs.md#run-the-whole-exchange-locally), run `./tools/examples ipfs --hours 48`. It rebuilds the Solidity runtimes and Lean proofs, deploys to Anvil, and uses three independent Kubo nodes. The wallet receives the property CID and deployed addresses and discovers the evidence over IPFS. It also checks a contract with a 48-hour delay and another contract with no proof.
