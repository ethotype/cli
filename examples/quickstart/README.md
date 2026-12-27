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
bafyreifilrapaqri6nptdchanu2igjanrax3tpmpjmrbeaudpgkvpge44y
```

[ImmediateExit](../../tests/contracts/src/Exit.sol) accepts a new implementation directly from the owner. VendorVeto requires prior approval. [The counterexample](../../tests/contracts/Controllers.lean) starts with no approval and a silent vendor.

## Inspect the evidence

Each file is a compressed block. The example uses runtime hex from [tests/contracts/runtime](../../tests/contracts/runtime/). The installed checker reads data from the proof blocks. It never compiles code supplied inside a block.

| File | Compressed bytes | CID |
| --- | ---: | --- |
| ImmediateExit.zlib, a proof | 15,703 | `bafkreiaczgmuwdbw5jqqpbkpy7qtub7u2x2rjdojgqvrhxe752nbwjlpkm` |
| VendorVeto.zlib, a proof | 13,192 | `bafkreigy3im22bjrv2nkdde5nuy33lv4c4rkm7xg2xkfwxyxrmwq2gkn24` |
| Exit.zlib, the one part of the model | 33,500 | `bafkreihba6ysbxi5r4p42npniqjsgnkr55hzx72j2d4af5gqfwboymhbqy` |

## Reproduce from source

With the [full demo prerequisites](../../docs/ipfs.md#run-the-whole-exchange-locally), run `./tools/examples ipfs --hours 48`. It rebuilds the Solidity runtimes and Lean proofs, deploys to Anvil, and uses three independent Kubo nodes. The wallet receives the property CID and deployed addresses and discovers the evidence over IPFS. It also checks a contract with a 48-hour delay and another contract with no proof.
