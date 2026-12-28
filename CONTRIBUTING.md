# Work on Ethotype

You need [Rust](https://rustup.rs/) and a C compiler. The tests and tools also use Python 3.11 or later.

```sh
cargo build --release    # the program, at target/release/ethotype
tools/test               # unit, Lean and contract tests, in parallel
tools/test --flows       # also private IPFS and Anvil runs
tools/npm build          # the program for this machine as npm ships it
tools/npm pack           # the npm packages, into dist/npm
tools/npm trial          # install them from there into an empty home and check a contract
```

`src` holds the program. `lean` holds the checker, which the program contains. It holds no model: models are published blocks like rules and proofs. The formats are [defined in Lean](docs/format.md) in a repository of their own, and `lean/EthotypeLimits.lean` has every limit. To change a format, change it there first. `tests/lean/test-definition FOLDER` asks your checkout of it, and `tests/format` names the commit that counts.
