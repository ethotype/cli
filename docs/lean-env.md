# Review the Lean statement

To read a definition behind a published rule, ask for it by its fully qualified name.

```sh
ethotype show wallet.winterlock.app/sole-exit-permission-48h --print Exit.ExitWithin
```

The first expression applies `Exit.Policy` with a 172,800-second budget. Its unfolding shows two obligations. The requested definition then shows the quantifiers over states, destinations, calls and times. To review the other obligation against the **same property**, copy the property CID from the output.

```sh
property=bafyreiazgdm32wodvtsgfo3cdne3nzw766paeqzrgqxgvkajjdy2gbbemq
ethotype show "$property" --print Exit.NoOutsiderWrites
```

`show` checks the predicate before displaying it. Without `--print`, the last lines say what the rule does with code: through which definitions of its model it handles the contract, or with which names of Lean it reads the bytes itself if its model has no parts. The name selects a definition or a type from the model of that predicate, or from the modules `Init` and `Std` of Lean on which every model rests. You can also inspect a helper such as `Exit.run` or `ByteArray.size`. A successful lookup means that a rule on this model can use the name. The predicate may use only some of the available definitions.

## Reproduce the property ID from source

The [right-to-exit source](../examples/wallet-rules/RightToExit.lean) is in the [wallet-rules example](../examples/wallet-rules/). A fetched property contains the exported expression and definitions. To compare the author's Lean source with that export, review the example files first. Then run these commands from the repository root with the pinned toolchain installed.

```sh
(
  cd examples/wallet-rules &&
  ethotype build &&
  ethotype id right-to-exit
)
```

Compare the last line to the property CID above. A match identifies the same exported rule. Checking a specific runtime also requires [proof evidence](local-proofs.md).

## Run a trusted file offline

**Lean files can execute code.** Use this command only on files you trust. No model comes with Ethotype. To explore the model of the exit rules, save the following as `Review.lean` in `examples/wallet-rules`, where [ethotype.toml](../examples/wallet-rules/ethotype.toml) names the model.

```lean
import Exit

#print Exit.ExitWithin
#check Exit.run
example : (ByteArray.mk #[0]).size = 1 := rfl
```

Run it from that directory. Ethotype uses the Lean files of a project only after you have built it here once.

```sh
ethotype build
ethotype env lean Review.lean
```

Ethotype compiles the [model of your project](authoring.md#bring-your-own-definitions) and the other files that yours imports, then runs Lean with their modules. That includes the files that it writes itself, such as `Ethotype.Stop` with the bytes of a contract. Your default toolchain and editor configuration stay unchanged. The command ends with 0 if Lean accepts the file and with 2 if it reports an error, never with 1, which stands for FAIL. A file that uses only `Init` and `Std` needs no project.

Ethotype can reuse compiled copies of its own Lean modules in the user's private `~/.cache/ethotype-lean` directory. The cache key covers the sources and the toolchain. Ethotype checks the file digests before reuse. This cache also holds each [model and library that the kernel has checked](ipfs.md#checked-once-then-kept). Proofs and verdicts are checked on each run. Set `ETHOTYPE_NO_CACHE=1` to compile the modules afresh.

This command accepts one local Lean file. Use [`ethotype build`](authoring.md#create-and-review-a-project-offline) to check whether a rule can be published and to compute its CID.
