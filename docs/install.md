# Install Ethotype

With [Node.js](https://nodejs.org/) 18 or later, run

```sh
npm install -g ethotype
ethotype --version
```

The npm package has no third-party npm dependencies and runs no install scripts. It brings one program for your platform, inside the package folder. The first command that needs Lean downloads the official release of [Lean 4.37.1](assumptions.md#versions-of-lean), compares it with a checksum that is part of Ethotype, and unpacks the part that Ethotype needs in `~/.local/share/ethotype`. Then it compiles its checker and adds the manual page. This is a download of about 700 MB and takes 1.3 GB on disk, 2 GB while unpacking. To do it at a time that suits you, for example before going offline or while building an image, run `ethotype setup`.

If [Elan](https://github.com/leanprover/elan) already has this Lean version, Ethotype uses that and downloads nothing. Install it with `elan toolchain install leanprover/lean4:v4.37.1` if you want `import Lean` for your own tactics, Lake or an editor. Ethotype's own copy leaves those out. Ethotype never uses another `lean` that is on your `PATH`, because that program would produce the verdicts. To use a Lean 4.37.1 that you built yourself, for example on a system without glibc, link its folder as `~/.elan/toolchains/leanprover--lean4---v4.37.1`.

For the offline reference, run `man ethotype`. For a local proof from an empty directory, run `ethotype help tutorial`.

To remove everything, run `npm uninstall -g ethotype` and delete `~/.local/share/ethotype`, `~/.cache/ethotype` and `~/.cache/ethotype-lean`.

## Without Node.js

Build the program from source. You need [Rust](https://rustup.rs/) 1.98 or later and a C compiler.

```sh
cargo install --locked --git https://github.com/winterlock-eth/ethotype
```

This puts one file at `~/.cargo/bin/ethotype`. It needs nothing else and installs Lean at the first check, as above. To remove it, run `cargo uninstall ethotype`.

## Supported systems

Linux on x64 and arm64, and macOS on Intel and Apple silicon. On Windows, use WSL.

The program runs on every Linux distribution. Lean needs glibc, so it does not run on Alpine Linux. There you can use `ethotype list` and `ethotype id`, but not `ethotype check`.

## Online checks

Ethotype reads public rules and proofs through HTTPS gateways by default. You can inspect a rule, save it, prove it locally and verify a certificate without installing IPFS. Ethotype checks each block against its content identifier before use.

For a domain name such as `wallet.winterlock.app`, Ethotype asks DNS for the one record of the domain, which names its rules, proofs and notices. It asks your own resolver first. Many routers and Ubuntu's default setup drop the DNSSEC signatures it needs, so it then asks 1.1.1.1. The signature is always checked on your machine, by BIND's `delv` if you have a working one and otherwise by [a small validator](../src/dnssec.rs) that is part of Ethotype. The `delv` that comes with macOS cannot check signatures. The public resolver sees which domain you looked up. To avoid that, set `ETHOTYPE_DNS_SERVER` to a DNSSEC-capable resolver you prefer. Ethotype never asks 1.1.1.1 when that is set or when you read through Kubo. You can also name a [document by its CID](catalogs.md#read-what-a-domain-publishes).

For a name such as `johba37.eth`, Ethotype asks two public Ethereum mainnet services at the same time. Nothing signs what they answer, so it counts only if both say the same. There are four operators in a fixed order, and the next one takes the place of one that fails or is silent for a second. If two answers differ, or only one comes, the lookup has failed. These services see the name that you looked up.

A check also reads the [notices about rules and models](notices.md) of two sources, once a day for each: the domain of the rule, and `ethotype.eth`, the one source that comes with Ethotype. A domain in DNS is looked up as above, and the resolver sees its name and not what you check. A check does not wait long for that, so 1.1.1.1 is asked here as soon as your own resolver has not answered for a second. For `ethotype.eth` the Ethereum services are asked, also if you check a file. They see that your address asks for `ethotype.eth`, and not which rule, model or contract you check. Set `ETHOTYPE_NOTICES=none` to ask nobody, or name your own sources there.

For a deployed address, Ethotype uses the first of the four services that answers, so that everything comes from one chain, and names it in the result. That service sees which address you check, and a wrong answer from it can lead to a wrong verdict. Set `ETH_RPC_URL` to an endpoint you trust, or to one for another chain, and Ethotype reads contracts only there. To check code from your build, give a file with its runtime bytecode instead of an address. That works for rules that need no chain state.

`ETH_RPC_URL` is for the chain that the contracts are on, and it is never asked about a name. It can be a local copy of mainnet, which would say what a name had when the copy was made. `ENS_RPC_URL` is for names and has to be Ethereum mainnet. Ethotype then asks only that one, trusts it, and asks nobody else if it fails. **If you have a mainnet node of your own, set both to it.** With `ETH_RPC_URL` alone, two public services still see the names that you look up, and that you ask for `ethotype.eth`:

```sh
export ETH_RPC_URL=http://localhost:8545 ENS_RPC_URL=http://localhost:8545
```

## Behind a proxy

Ethotype uses the proxy in `HTTPS_PROXY`, `HTTP_PROXY` or `ALL_PROXY`, in capital or small letters. `NO_PROXY` lists the hosts to reach directly. For an Ethereum node on your own machine, set `NO_PROXY=localhost,127.0.0.1`. DNS queries do not go through the proxy.

Ethotype trusts the certificate authorities that Mozilla trusts, not those of your system. If your network has its own authority, set `SSL_CERT_FILE` to a PEM file with its certificate.

## Checked models and libraries

Ethotype [keeps each model and each library that the kernel has checked](ipfs.md#checked-once-then-kept) in `~/.cache/ethotype-lean`, beside the compiled Lean files of the checker, which take 9 MB. Later checks then take seconds and not a minute. A kept model or library takes about two thirds of the size of its text. For a proof about WETH9 on a model of the whole EVM that is 6 MB for the model and 39 MB for three libraries.

Ethotype removes a kept model or library that no check has used for 30 days. If all of them together take more than 4 GB, it removes those that were used longest ago until they fit, a library before the model that it rests on. A check does this after its answer, and it [removes nothing but the two files of such a model or library and their folder](ipfs.md#checked-once-then-kept). The next check that needs one of them lets the kernel go through its text again. A version of Ethotype with other Lean files starts a new folder. The compiled Lean files of the old version stay, and what the old version kept goes after its 30 days. Delete `~/.cache/ethotype-lean` when you want all of the space back. That is safe at any time: the next check compiles and checks again what it needs. To keep nothing there at all, set `ETHOTYPE_NO_CACHE=1`.

## Temporary files

Lean gets the files for each check in a private folder below `TMPDIR`, normally `/tmp`. Ethotype refuses a place where other users could replace them, such as a folder with mode 777. Empty volumes in Kubernetes are mounted like that. Then set `TMPDIR` to a folder of your own.

## Publishing and private networks

You need no IPFS node to read or check anything. Ethotype uses HTTPS gateways and never touches a node on your machine unless you tell it to.

`ethotype publish` uses your own [Kubo](https://docs.ipfs.tech/install/command-line/) node. Run `ipfs init` once, start `ipfs daemon` and set `IPFS_PATH` to its repository, for example `export IPFS_PATH="$HOME/.ipfs"`. Only [`publish --to`](ipfs.md#list-your-proofs) needs no node. Ethotype then reads through that node too and makes no public gateway requests. Set this before using private content. Names in ENS and `ethotype.eth` still come from the [Ethereum services](#online-checks), because your node cannot know them. If no public service may see that you ask, set `ENS_RPC_URL` to your own mainnet endpoint. `ETH_RPC_URL` alone doesn't change who is asked for names. `ETHOTYPE_NOTICES=none` leaves `ethotype.eth` out.

[Gateway settings](ipfs.md#reading-through-https) · [Blocks from a folder, without a network](ipfs.md#blocks-from-a-folder) · [Lists of proofs and mirrors](ipfs.md#where-a-check-looks-for-proofs) · [Local proofs](local-proofs.md) · [Examples](examples.md)
