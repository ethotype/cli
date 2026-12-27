# Prove a rule against your runtime locally

Start with the [Ethotype installation](install.md). This exercise publishes nothing and works offline once Lean is installed. Only compile Lean sources you trust. Lean can run code while compiling them.

## Try a one-byte contract

In a new directory, make a rule that requires fewer than 512 bytes and a contract that consists of one EVM `STOP` instruction.

```sh
mkdir proof-demo && cd proof-demo
ethotype init
echo 0x00 > stop.hex
ethotype prove size-limit stop.hex
ethotype check size-limit stop.hex
```

Expect **CHECKED** from `prove` and **PASS** from `check`. PASS is 0, FAIL is 1, and UNKNOWN is 2.

`prove` adds the contract to `ethotype.toml` and compiles the rule in `SizeLimit.lean`. Then it creates `StopSizeLimit.lean`, compiles it and checks the result with the same verifier as every wallet.

```lean
import SizeLimit
import Ethotype.Stop

theorem Stop.size_limit : SizeLimit Stop.code := by
  unfold SizeLimit
  decide +kernel
```

`Stop.code` is the contract, from a Lean file that Ethotype writes into the folder `Ethotype`. It has the exact bytes of `stop.hex`. The theorem claims that the rule holds for those bytes. The two tactics expand the rule and let Lean compute the answer. The proof does not expand `Stop.code`. It is a list with a term for each byte, and only the kernel walks through it.

As long as you leave this file as it is, `prove` also tries the opposite claim. So it gives CHECKED for a contract that breaks the rule too, and `check` answers **FAIL**. If neither works, the question stays open. Then write a better proof into the file and run `prove` again. `prove` never overwrites the file.

The proof is a block in `.ethotype/blocks`, the same block that goes to IPFS. `check` finds it in the current directory by the bytes that it is about.

If you rename the rule, keep the definition and the filename in sync. For example, `def TinyRuntime` goes in `TinyRuntime.lean`. Update the filename in `ethotype.toml`. The name of the rule can still be `size-limit`.

## Replay from a separate directory

Whoever has the rule, the contract and the blocks can check the proof without your Lean files and without a network.

```sh
ethotype id size-limit
ethotype fetch size-limit --out reviewed
cp -r stop.hex .ethotype/blocks reviewed/
(
  cd reviewed &&
  ethotype id size-limit &&
  ETHOTYPE_BLOCKS=blocks ethotype check size-limit stop.hex --proof "$proof"
)
```

Set `proof` to the CID after `proof=` in the output of `prove`. The two IDs should match. A recipient with the same Ethotype installation can repeat the last two commands in the saved directory. Compare the ID with the one you reviewed separately. Changing the contract requires a new proof even if it still meets the size limit.

## Use your Solidity build

From a Foundry project, export the deployed bytecode and use its absolute path in your Ethotype project.

```sh
forge inspect MyContract deployedBytecode > MyContract.hex
runtime="$PWD/MyContract.hex"
```

Use the runtime hex only, between 1 and 24,576 bytes, with an optional `0x` prefix. Creation bytecode includes constructor logic. Check the actual deployed bytes if your deployment links libraries or patches immutable values. Compiler version, optimizer settings and metadata can also change the bytes. A changed runtime needs its own evidence.

In the directory with the size-limit rule, prove it for this contract.

```sh
ethotype prove size-limit "$runtime"
ethotype check size-limit "$runtime"
```

If the contract has at least 512 bytes, the claim is false and `check` answers **FAIL**. For more complex rules, `decide` may fail even though the claim holds. To refute one yourself, put `¬` before the name of the rule, as in `¬ SizeLimit MyContract.code`. Read the goal in the Lean diagnostic, then replace the starter tactics with a proof specific to the rule. See the [eight-case proof](../examples/restore/PhoneFirst.lean) and [single counterexample](../examples/restore/Backdoor.lean). Check [which compiled layouts the model supports](../examples/restore/README.md) before interpreting a refutation.

## Choose a published rule

Run `ethotype list DOMAIN` and `ethotype show DOMAIN/NAME` to inspect the rule and its inputs. Then [make a project for it](authoring.md#prove-somebody-elses-rule) in a new directory.

```sh
ethotype init DOMAIN/NAME
ethotype prove NAME "$runtime"
```

`init` reads the rule and its model through IPFS. After that everything works offline. Compare the CID of the rule with the one you reviewed.

- For a rule with values as inputs, the first theorem covers **all** values. Supply wallet values to `check` with `--input NAME=VALUE`. For chain inputs, give `check` the deployed address instead of a file. See the [Safe proof](../examples/safe/Proof.lean).
- A rule that reads the code of further contracts needs [premises about them](authoring.md#compose-proofs).
- To share the result, [publish the build](authoring.md#publish-the-build).
