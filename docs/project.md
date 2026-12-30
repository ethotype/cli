# Project layout

A project is a folder with an `ethotype.toml`. [`ethotype init`](authoring.md#create-and-review-a-project-offline) starts one with a rule of your own, `ethotype init RULE` one for [a rule that somebody has published](authoring.md#prove-somebody-elses-rule), and `ethotype add` one that only [remembers published rules](catalogs.md#use-a-short-name). `ethotype fetch` makes a folder of another kind, [a copy of one rule](saving.md#whats-in-the-directory).

Every command looks only in the folder in which you run it. None searches the folders above.

## What you write

Commit these files.

| File | What it has |
| --- | --- |
| `ethotype.toml` | The names of rules and contracts, and everything that belongs to them. The other files count only because it names them, or because one of them imports another. |
| `SizeLimit.lean`, … | [Rules](authoring.md#create-and-review-a-project-offline), [definitions](authoring.md#bring-your-own-definitions), [lemmas](authoring.md#share-lemmas-in-a-library) and [proofs](authoring.md#prove-a-rule-for-a-contract). They can be in folders. The module `rules.SizeLimit` is the file `rules/SizeLimit.lean`. |
| `token.hex`, … | The runtime bytecode of a contract as hex. |
| `lakefile.toml` or `lakefile.lean`, `lake-manifest.json`, `lean-toolchain` | Only in a project that [uses Lake](authoring.md#use-lake-and-other-packages). |

A whole `ethotype.toml` can look like this:

```toml
model = ["Opcodes"]             # modules, or the CID of a published model
library = ["Lemmas"]            # modules, or the CID of a published library
proofs = ["bafk…"]              # what others have proved, for the document of this project

[properties]
size-limit = "SizeLimit.lean"                                    # yours
bounded = { file = "Bounded.lean", inputs = ["wallet:most"] }    # yours, with an input
account-exit = { cid = "bafy…", source = "example.org" }         # published by somebody

[contracts.token]
code = "token.hex"
proofs = ["TokenSizeLimit.lean"]
```

`[[replaced]]`, `[[places]]`, `[[models]]` and `indexers` say more in the document that you publish. [Publish under a domain](catalogs.md#say-what-is-replaced) explains them. The places also count for every check in this folder, so a project can have a model of its own for a local chain.

## What Ethotype writes

You can delete these at any time. Git ignores the first two without any setting.

| Folder | What it has |
| --- | --- |
| `Ethotype/` | A Lean file for each contract and each published rule that one of your files imports, such as `import Ethotype.Token`, and `Table_.lean`, which they need. `build` and `prove` write them again. |
| `.ethotype/` | In `blocks`, each block of the last builds in a file named by its CID, exactly as `publish` sends it, with the code of each contract that has a proof. In `build.json`, what the last build has found. After you delete it, `build` does everything again. It fetches published rules, models and libraries again too, so that needs a network. |
| `.lake/` | What Lake has fetched and compiled. |

Ethotype also keeps files of its own outside of projects. Nobody else can read them, and nothing in them is published.

| Folder | What it has |
| --- | --- |
| `~/.cache/ethotype/projects`, `builds` | Which projects you have built yourself on this computer. Compiling Lean runs code, so only `build` and `prove` do that in a project that is not among them. |
| `~/.cache/ethotype/modules`, `texts`, `author` | Compiled files and results of earlier steps. |
| `~/.cache/ethotype/library`, `notices`, `blocks` | What you have read: [domains](saving.md#find-saved-copies-and-domains), [notices](notices.md#how-old-a-list-can-be) and [blocks](ipfs.md#reading-through-https). |
| `~/.cache/ethotype/documents` | The last document that you have published for each domain. Until the domain names it, the next `publish --domain` [starts from it](catalogs.md#what-a-command-changes-and-what-it-keeps). |
| `~/.cache/ethotype/indexers` | The last document of each [indexer](ipfs.md#where-a-check-looks-for-proofs) that a check has asked. |
| `~/.cache/ethotype-lean` | The compiled checker, and [models and libraries that Lean's kernel has checked](ipfs.md#checked-once-then-kept). |
| `~/.local/share/ethotype` | The pinned Lean, if Ethotype has installed it. |

Deleting them costs time, and after that you have to run `ethotype build` in each project once more. `XDG_CACHE_HOME` and `XDG_DATA_HOME` move all of them but `~/.cache/ethotype-lean`.

## Three rules

**An entry with a `cid` is a saved rule, and one with a `file` is yours.** `show`, `id`, `check`, `outdated` and `update` treat a saved rule in a project with contracts as they do in a folder that has nothing else. Nothing has to be built for its name, and the [notices](notices.md#which-documents-are-read) of its `source` count. A rule of yours is compiled from its file, and nobody warns you about it. `list`, `check --local` and `publish` are about all entries, so they need the build of yours.

**Each module name has one source.** `Ethotype.…` is always what Ethotype writes, and it replaces no file there that you wrote. If `ethotype.toml` names a published model or library, `Model` or `Library` is that one, except in a project with Lake. `Init`, `Std` and `Lean` belong to Lean. A file of yours that has one of these names, or the name of a module of the checker, is an error and is never ignored. So is a rule and a contract with the same name. In a project with Lake, Lake decides which package a module comes from.

**If anything that a build has read changes, build again.** `publish` compares the Lean files, the runtime files, `ethotype.toml`, the files of Lake and Ethotype's own version with the last build, and sends nothing if one of them differs. `show`, `id` and `check` compile a changed rule of yours by themselves in a project that you have built before. A changed proof does not matter to them: `check` takes the proof of the last build, and Lean checks it again. Two things are not noticed:

- a file that Lean code reads by itself while it is compiled, for example with `include_str`,
- a change by hand to a package that Lake has fetched into `.lake/packages`. The revision in `lake-manifest.json` counts.

A CID never hides such a change. It covers the terms themselves, and `check` reads only those.
