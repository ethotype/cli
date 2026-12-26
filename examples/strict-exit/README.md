# StrictExit

[StrictExit](src/StrictExit.sol) lets the owner change the implementation immediately. Send exactly 20 bytes containing a nonzero address. An empty call reads the current address. A 32-byte ABI word or a valid address with trailing bytes reverts.

## Build and prove locally

From the repository root, use Foundry with Solidity 0.8.33 installed.

```sh
cd examples/strict-exit
forge test --offline
forge inspect --offline StrictExit deployedBytecode > runtime.hex
cd ../wallet-rules
ethotype build
ethotype prove right-to-exit ../strict-exit/runtime.hex --lean ../strict-exit/Proof.lean --out ../strict-exit/strict.pcc
ethotype check right-to-exit ../strict-exit/runtime.hex --proof ../strict-exit/strict.pcc
```

The [exporter](../../lean/Prove.lean) generates a temporary `Target.lean` from the 51-byte runtime and the [wallet’s selected predicate](../wallet-rules/RightToExit.lean). It compiles [Proof.lean](Proof.lean) and rechecks the resulting proof before writing `strict.pcc`. The commands run in the directory of the rule, because the proof needs [the model](../wallet-rules/Exit.lean) that the rule names. `prove` should print `CHECKED` and `check` should print `PASS`. Compile only trusted local Lean source.

The proof reduces the instructions for arbitrary calls and starting states. It shows the owner can switch in one call, outsiders cannot change storage, and the timestamp invariant holds. The wallet verifies the same [exit policy](../wallet-rules/Exit.lean#L119-L141) used by other implementations. The [tests](test/StrictExit.t.sol) also check the getter and input lengths. This controller only stores a pointer. It does not forward transactions.

## Publish and discover

From the repository root run `./tools/examples external` for the [private IPFS workflow](../../docs/ipfs.md). The wallet checks the same address twice. It reports `UNKNOWN` before the developer publishes a proof and `PASS` after discovering and verifying it.

With a published catalog and a running Kubo node, use `ethotype publish proof "$catalog/right-to-exit" runtime.hex --lean Proof.lean` to discover the property via IPFS and publish the proof.
