# StrictExit

[StrictExit](src/StrictExit.sol) lets the owner change the implementation immediately. Send exactly 20 bytes containing a nonzero address. An empty call reads the current address. A 32-byte ABI word or a valid address with trailing bytes reverts.

## Build and prove locally

From the repository root, use Foundry with Solidity 0.8.33 installed.

```sh
cd examples/strict-exit
forge test --offline
forge inspect --offline StrictExit deployedBytecode > runtime.hex
ethotype build
ethotype check sole-exit-permission-48h runtime.hex
```

[ethotype.toml](ethotype.toml) names the [published rule](../wallet-rules/RightToExit.lean) and [its model](../wallet-rules/Exit.lean) by their CIDs, as `ethotype init wallet.winterlock.app/sole-exit-permission-48h` writes them. So `build` reads both through IPFS the first time. It writes them and the 51-byte runtime as Lean files that [Proof.lean](Proof.lean) can import, and checks the proof as every wallet does. `check` should print `PASS`. Compile only trusted local Lean source.

The proof reduces the instructions for arbitrary calls and starting states. It shows the owner can switch in one call, outsiders cannot change storage, and the timestamp invariant holds. The wallet verifies the same [exit policy](../wallet-rules/Exit.lean#L119-L141) used by other implementations. The [tests](test/StrictExit.t.sol) also check the getter and input lengths. This controller only stores a pointer. It does not forward transactions.

## Publish and discover

From the repository root run `./tools/examples external` for the [private IPFS workflow](../../docs/ipfs.md). The wallet checks the same address twice. It reports `UNKNOWN` before the developer publishes a proof and `PASS` after discovering and verifying it.

With a running Kubo node, `ethotype publish` sends this proof to the configured IPFS network.
