#!/usr/bin/env python3
"""Turn the compiled examples into the blocks that `ethotype check` reads over IPFS.

The formats are those of Ethotype's `docs/ipfs.md`: a model in several parts, rules about plain
bytes, rules that bring types, libraries of theorems and proofs that name a library. The search
path of `ethotype lean-export` holds one file of an author and not the packages that the model
is built from, so this script calls the Lean programs of Ethotype itself. Run `python3 build.py`
first.

  python3 export.py            write everything and compare the CIDs with unpublished.json
  python3 export.py --record   write everything and replace unpublished.json
  python3 export.py --roots    also choose the names in general.roots again

What is written, from the bottom up:

  model     what `Jaune.FrameRun.Views` defines and everything that needs, without Lean's own Init
            and Std. No rule and no file of this folder is in it.
  rules     one table for each rule: the rule as one term over the model, and before it the types
            that the rule declares itself.
  general   a library on the model: what the names in general.roots need from Mathlib, Jaune,
            Blanc, `lib/` and `rules/`, with the proofs of the theorems. It names no contract and
            is written from modules that import none. See `ROOTS_PROGRAM` for which names they are.
  CONTRACT-certificate   a library on the general one for each contract: its bytes, its lifting
            certificate and the kernel's check of it. It starts from `cert_check` alone, which
            the lifter writes. The size follows from the bytecode.
  CONTRACT  a library on that: the theorems that say that the contract satisfies its rules, and
            whatever else they need. This is what somebody writes for a contract.
  proofs    one table for each rule and contract. It names the library of the contract.
  blocks    all of that as IPFS blocks, an index of the proofs and manifest.json.

A contract without a proof, `irm`, has a certificate library and no blocks: nothing would name them.

Environment, besides that of build.py:
  ETHOTYPE_SOURCE             a checkout of Ethotype with target/release/ethotype built (default:
                              the one that this folder is in)
  ETHOTYPE_FULL_MODEL_EXPORT  where everything goes, a folder that does not exist yet (default
                              ~/.cache/ethotype-full-model/export-437)
"""
from hashlib import sha256
from pathlib import Path
import argparse
import json
import os
import shutil
import subprocess
import sys
import zlib

import build

HERE = Path(__file__).resolve().parent
SOURCE = Path(os.environ.get("ETHOTYPE_SOURCE", HERE.parents[1]))
OUT = Path(os.environ.get("ETHOTYPE_FULL_MODEL_EXPORT", build.CACHE / "export-437"))
PROGRAM = SOURCE / "target/release/ethotype"
RECORD = HERE / "unpublished.json"
ROOTS = HERE / "general.roots"

MODEL = "Jaune.FrameRun.Views"
# The limits that the program gives Lean for a model in several parts and for a library:
# bytes of text, and steps of the kernel.
MODEL_LIMITS = ["100663296", "20000000"]
LIBRARY_LIMITS = ["100663296", "120000000"]
# name in a catalog -> (module, the definition that is the rule, where the checker takes each
# Nat input of the rule from, Lean options that the proof of such a rule needs)
RULES = {
    "quiet-transfer": ("rules.QuietTransfer", "QuietTransfer", [], []),
    "manager-only-entry": ("rules.ManagerOnlyEntry", "ManagerOnlyEntryMainnet", [], []),
    # This rule declares two structures, so its table begins with predicate-v3.
    "exact-transfer": ("rules.ExactTransfer", "ExactTransfer", [], []),
    # The term of this rule has a `match`. The elaborator unfolds it only without smart unfolding.
    "signer-only-payment": ("rules.SignerOnlyPayment", "SignerOnlyPayment", ["storage:0", "wallet:signer"],
                            ["smartUnfolding false"]),
}
# folder of a contract -> (rule, module, theorem) for each proof. A rule with inputs holds for some
# inputs and not for others, and its theorem says for which: `theorem x1 … xn : Rule code x1 … xn ↔
# evaluate x1 … xn = true`. Such a proof has three things more: the evaluator, written with the
# inputs as x1 … xn, some inputs that it accepts and some that it refuses.
CONTRACTS = {
    "weth9": [("quiet-transfer", "weth9.QuietTransfer", "Weth9.quiet_transfer"),
              ("exact-transfer", "weth9.ExactTransfer", "Weth9.exact_transfer")],
    "wethhook": [("manager-only-entry", "wethhook.ManagerOnlyEntry", "Wethhook.manager_only_entry")],
    "dai": [("quiet-transfer", "dai.QuietTransfer", "Dai.quiet_transfer"),
            ("exact-transfer", "dai.ExactTransfer", "Dai.exact_transfer")],
    "account": [("signer-only-payment", "account.SignerOnlyPayment", "Account.signer_only_payment",
                 "decide (x2 ≠ 0 ∧ x1 = x2)", ["7", "7"], ["7", "8"])],
    "irm": [],
}
# In the order of their imports.
CHECKER = ["Bytecode", "ExitModel", "PccCodec", "Predicate", "PccModel", "PccPack"]
# What the general library is written from. None of these modules imports a contract.
CERTIFICATES = "Blanc.Lift.CheckFast"
KIT = ["Blanc.Lift.SpinePrefixStep",
       *(f"lib.{name}" for name in ["Calls", "Certificate", "Ends", "OwnChain", "Paid", "Region", "Route", "Scratch",
                                    "Selector", "Signed", "Steps", "Stored"])]

# Chooses the names in general.roots, for `--roots`. The general library stays as it is when a
# contract is added, so it should have what the next contract needs, too. These names go in:
#   - what the check of a certificate uses from outside the folder of its contract,
#   - every theorem that a file of the kit states: Blanc's lemmas that walk one instruction, and
#     the files in `lib/` that proofs share. The test support in `lib/Start.lean` and the audit are
#     not in the kit,
#   - whatever else the proofs of at least two contracts use from outside their folders.
# A name that only one contract uses is left to the library of that contract. So are the words of
# a rule, unless a theorem of the kit or a second contract uses them. Names of the model and of
# Lean's Init and Std are left out, and so is every name that another one brings along.
ROOTS_PROGRAM = """import PccModel
open Lean

def origin (env : Environment) (n : Name) : Name :=
  ((env.getModuleIdxFor? n).bind (env.header.moduleNames[·]?)).getD .anonymous

/-- One name for a type, its constructors and its recursors: they are written together. -/
def family (env : Environment) (n : Name) : Name :=
  let type := match env.find? n with
    | some (.ctorInfo v) => v.induct
    | _ => n
  match env.find? type with
  | some (.inductInfo v) | some (.recInfo v) => v.all.headD type
  | _ => type

/-- What the declaration with this name uses, for a type also what its constructors use. -/
def uses (env : Environment) (n : Name) : List Name :=
  let ctors := fun (type : Name) => match env.find? type with
    | some (.inductInfo v) => v.ctors
    | _ => []
  let names := match env.find? n with
    | some (.inductInfo v) => v.all ++ v.all.flatMap ctors
    | _ => [n]
  let used := names.flatMap fun n => match env.find? n with
    | some info => (info.type.getUsedConstants ++ (info.value? (allowOpaque := true)).elim #[] (·.getUsedConstants)).toList
    | none => []
  (used.map (family env)).filter (· != n)

/-- Everything that these names need and the layers below lack, and the part of it where the search ends:
    the names that are not `inside`. -/
def reach (env : Environment) (below inside : Name → Bool) (roots : List Name) : NameSet × NameSet := Id.run do
  let mut (seen, edge, todo) := (({} : NameSet), ({} : NameSet), roots)
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n || below n then continue
    seen := seen.insert n
    if inside n then todo := uses env n ++ todo else edge := edge.insert n
  return (seen, edge)

/-- After the model: the module with everything, the modules of the kit, and for each contract
    `/ FOLDER CHECK THEOREM…`. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let (some source, module :: rest) ← PCC.Model.Source.take args | throw <| IO.userError "usage"
  let env ← importModules #[{module := module.toName}] {}
  let model ← source.stack env.toKernelEnv
  let below := fun n => (model.find? n).isSome
  let kit :: contracts := (rest.splitOn "/").map (·.map (·.toName)) | throw <| IO.userError "usage"
  let mut found : NameSet := {}
  for name in kit do
    let some i := env.getModuleIdx? name | throw <| IO.userError s!"missing module {name}"
    for info in env.header.moduleData[i]!.constants do
      -- Lean makes further theorems for a definition. Only those in the source have a place there.
      if info matches .thmInfo _ then
        if (declRangeExt.find? env info.name).isSome && !isPrivateName info.name then found := found.insert info.name
  let mut users : NameMap Nat := {}
  for contract in contracts do
    let folder :: check :: theorems := contract | throw <| IO.userError "usage"
    let inside := fun n => folder.isPrefixOf (origin env n)
    found := (reach env below inside [check]).2.foldl .insert found
    for n in (reach env below inside theorems).2 do users := users.insert n ((users.find? n).getD 0 + 1)
  for (n, count) in users do if count > 1 then found := found.insert n
  let brought := (reach env below (fun _ => true) (found.toList.flatMap (uses env ·))).1
  -- The command line of the exporter cannot spell every name. Such a name comes along with one that uses it.
  let left := found.toList.filter fun n => !brought.contains n && (n.toString false).toName == n
  for n in (left.map (·.toString false)).toArray.qsort (· < ·) do IO.println n
"""


def target(module, inputs):
    """The bytes and the rule of one proof, as the checker has them. A rule that brings types is stated here with
    the author's own types, so this imports the file of the rule."""
    return f"""import Predicate
import Bytecode
import {MODEL}
import {module}
namespace Target
set_option maxRecDepth 8192 in
noncomputable def runtime : ByteArray := runtimeBytes%
def property : ByteArray → {"Nat → " * inputs}Prop := predicate% {MODEL}
end Target
"""


def proof(module, theorem, inputs, options, evaluator):
    """The theorem in the form that the checker takes. The elaborator compares the bytes of the
    theorem with those of the target one by one, which takes a deep recursion."""
    options = "".join(f"set_option {option} in\n" for option in ["maxRecDepth 100000", *options])
    if not inputs:
        return (f"import Target\nimport {module}\n\n{options}"
                f"theorem certificate : Target.property Target.runtime := {theorem}\n")
    names = " ".join(f"x{at + 1}" for at in range(inputs))
    return (f"import Target\nimport {module}\n\ndef evaluate ({names} : Nat) : Bool := {evaluator}\n\n{options}"
            f"theorem certificate ({names} : Nat) :\n    Target.property Target.runtime {names} ↔ "
            f"evaluate {names} = true :=\n  {theorem} {names}\n")


def formats():
    """The formats as Ethotype's tests write them a second time, without the program."""
    sys.path.insert(0, str(SOURCE / "tests/integration"))
    import formats as found
    return found


def run(command, cwd, environment, capture=False, statuses=(0,)):
    print("$ " + " ".join(str(part) if len(str(part)) < 60 else str(part)[:57] + "…" for part in command), flush=True)
    done = subprocess.run(list(map(str, command)), cwd=cwd, env=environment, text=True,
                          stdout=subprocess.PIPE if capture else None)
    if done.returncode not in statuses:
        raise SystemExit(f"failed with status {done.returncode}")
    return done.stdout


def lean(environment, *arguments, cwd, capture=False):
    return run(["lean", "-j1", "-s", "262144", *arguments], cwd, environment, capture)


def compile_into(folder, name, text, environment):
    """Compile a small module of this export."""
    source = folder / f"{name}.lean"
    source.write_text(text)
    lean(environment, "-o", folder / f"{name}.olean", source.name, cwd=folder)


class Export:
    """The folder of one export, and what was written into it so far."""

    def __init__(self):
        if not PROGRAM.exists():
            raise SystemExit(f"{PROGRAM} is missing. Build it with cargo build --release, or name a checkout in ETHOTYPE_SOURCE")
        if OUT.exists():
            raise SystemExit(f"{OUT} is there already. Name a new folder in ETHOTYPE_FULL_MODEL_EXPORT")
        self.mods, self.own, self.work = OUT / "checker", OUT / "own", OUT / "work"
        for folder in (self.mods, self.own, self.work / "rules", self.work / "proofs", OUT / "blocks", OUT / "home"):
            folder.mkdir(parents=True)
        self.environment = surroundings(self.own)
        self.formats = formats()
        self.model = self.work / "model.ndjson"
        self.below = ["--large", self.model, *MODEL_LIMITS]
        self.blocks = {}
        # The checker's own modules, compiled alone as the program compiles them.
        alone = dict(self.environment, LEAN_PATH=str(self.mods))
        for name in CHECKER:
            run(["lean", "-j1", "-s", "65536", "-o", self.mods / f"{name}.olean", f"{name}.lean"], SOURCE / "lean", alone)
        for name in ("PccExport", "Prove"):
            shutil.copy(SOURCE / "lean" / f"{name}.lean", self.work)
        (self.work / "Roots.lean").write_text(ROOTS_PROGRAM)

    def lean(self, program, *arguments, cwd=None, environment=None, capture=False):
        return lean(environment or self.environment, "--run", self.work / f"{program}.lean", *arguments,
                    cwd=cwd or self.work, capture=capture)

    def module(self, name, modules):
        """A module that imports these."""
        compile_into(self.own, name, "".join(f"import {module}\n" for module in modules), self.environment)
        return name

    def keep(self, data, codec=None):
        """One more block. Returns its CID."""
        key = self.formats.cid(data, codec) if codec else self.formats.cid(data)
        self.blocks[key] = (data, "dag-cbor" if codec else "raw")
        return key

    def library(self, name, shelves, base, module, roots, rules=(), blocks=True):
        """A library with what these names of a module need, on the libraries in `shelves`. Returns its CID."""
        text = self.work / f"{name}.ndjson"
        self.lean("PccExport", *self.below, *shelves, *[part for rule in rules for part in ("--for", rule)],
                  "library", module, text, *roots)
        parts = self.formats.large_blocks(text.read_bytes())
        listed = self.formats.library_block(base, parts)
        if blocks:
            for part in parts:
                self.keep(part)
            self.keep(listed, self.formats.DAG)
        return self.formats.cid(listed, self.formats.DAG)

    def shelf(self, name, cid):
        """What tells the Lean programs to load a library."""
        return ["--library", cid, self.work / f"{name}.ndjson", *LIBRARY_LIMITS]

    def proof(self, label, contract, module, theorem, more, shelves, library, texts):
        """The table of one proof, read once more by the program's checker. Returns the digest and the table."""
        rule, _, inputs, options = RULES[label]
        evaluator, accepted, refused = more if inputs else (None, [], None)
        code = runtime(contract)
        digest = sha256(code).hexdigest()
        folder = self.work / "proofs" / f"{label}-{contract}"
        folder.mkdir()
        shutil.copy(self.work / "rules" / f"{label}.expr", folder / "predicate.expr")
        (folder / "runtime.hex").write_text(code.hex())
        local = dict(self.environment, LEAN_PATH=os.pathsep.join([str(folder), self.environment["LEAN_PATH"]]))
        compile_into(folder, "Target", target(rule, len(inputs)), local)
        compile_into(folder, "Proof", proof(module, theorem, len(inputs), options, evaluator), local)
        self.lean("Prove", *self.below, *shelves, "certificate", "runtime.hex", digest, "proof.pcc",
                  cwd=folder, environment=local)

        def check(values):
            # The program ends with status 1 when it says FAIL.
            return run([PROGRAM, "lean-check", "--large", self.model,
                        *[part for text in texts for part in ("--library", self.work / f"{text}.ndjson")],
                        "verify", "predicate.expr", "runtime.hex", "proof.pcc", *values],
                       folder, self.environment, capture=True, statuses=(0, 1)).strip()

        verdict = check(accepted)
        table = (folder / "proof.pcc").read_bytes()
        head = table.split(b"\n")[0].decode().split(" ")
        # The head of a proof with an evaluator ends with the row of the table where the theorem starts.
        sign, fields = ("EVAL", 6) if inputs else ("PASS", 5)
        if verdict != "PASS" or head[:5] != ["proof-v3", sign, str(len(code)), digest, library] or len(head) != fields:
            raise SystemExit(f"{label} for {contract}: the checker says {verdict} for {head}")
        if inputs and check(refused) != "FAIL":
            raise SystemExit(f"{label} for {contract}: the checker does not say FAIL for {refused}")
        return digest, table


def surroundings(*folders):
    """What Lean and the program run with."""
    environment = build.lean_environment()
    environment["LEAN_PATH"] = os.pathsep.join([*map(str, folders), str(OUT / "checker"), environment["LEAN_PATH"]])
    # The program keeps its files in a home of its own. Lean stays the installed one: without this,
    # elan would look for its toolchains in the new home and download Lean again.
    environment.setdefault("ELAN_HOME", str(Path.home() / ".elan"))
    environment["HOME"] = str(OUT / "home")
    (OUT / "home").chmod(0o700)
    return environment


def runtime(contract):
    """The bytes of a contract."""
    return bytes.fromhex((HERE / contract / f"{contract}.hex").read_text().strip().removeprefix("0x"))


def cert_check(contract):
    """The kernel's verdict on the certificate, as the lifter states it."""
    return f"Blanc.Lift.Pcc{build.LIFTS[contract]['namespace']}.cert_check"


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--record", action="store_true", help=f"replace {RECORD.name}")
    parser.add_argument("--roots", action="store_true", help=f"replace {ROOTS.name}, which changes every library")
    arguments = parser.parse_args()
    out = Export()
    f = out.formats

    # The model.
    out.lean("PccExport", MODEL, out.model)
    model_parts = f.large_blocks(out.model.read_bytes())
    model_block = f.large_model_block(model_parts)
    for part in model_parts:
        out.keep(part)
    model = out.keep(model_block, f.DAG)

    # The rules, each as a table over the model.
    out.module("Question", [module for module, *_ in RULES.values()])
    rules, tables, typed = {}, {}, []
    for label, (_, name, inputs, _) in RULES.items():
        path = out.work / "rules" / f"{label}.expr"
        out.lean("Prove", *out.below, "author", name, " ".join(["predicate-v1", *inputs]), path)
        tables[label] = path.read_bytes()
        if tables[label].startswith(b"predicate-v3"):
            typed.append(path)
        out.keep(tables[label])
        rules[label] = out.keep(f.property_block(tables[label], model_block), f.DAG)

    # The general library. It has the types that the rules bring, so the libraries on it have them, too.
    if arguments.roots:
        everything = out.module("Everything", [*KIT, *(f"{contract}.Check" for contract in CONTRACTS),
                                               *(module for proofs in CONTRACTS.values() for _, module, *_ in proofs)])
        contracts = [part for contract, proofs in CONTRACTS.items()
                     for part in ("/", contract, cert_check(contract), *(theorem for _, _, theorem, *_ in proofs))]
        ROOTS.write_text(out.lean("Roots", *out.below, everything, *KIT, *contracts, capture=True))
        print(f"wrote {ROOTS.name}")
    # The order of the names decides the order of the text, and so the CID.
    roots = ROOTS.read_text().split()
    print(f"the general library starts from {len(roots)} names")
    libraries = {"general": out.library("general", [], model, out.module("General", [CERTIFICATES, *KIT]), roots, typed)}
    on_general = out.shelf("general", libraries["general"])

    # The two libraries of each contract, and the proofs.
    proofs, index = {}, {"format": "pcc-index-v1"}
    for contract, listed in CONTRACTS.items():
        lower = f"{contract}-certificate"
        base = libraries[lower] = out.library(lower, on_general, libraries["general"], f"{contract}.Check",
                                              [cert_check(contract)], blocks=bool(listed))
        if not listed:
            continue
        shelves = [*on_general, *out.shelf(lower, base)]
        own = out.module(f"{contract.capitalize()}Theorems", [module for _, module, *_ in listed])
        top = libraries[contract] = out.library(contract, shelves, base, own, [theorem for _, _, theorem, *_ in listed])
        shelves += out.shelf(contract, top)
        for label, module, theorem, *more in listed:
            digest, table = out.proof(label, contract, module, theorem, more, shelves, top, ["general", lower, contract])
            block = out.keep(zlib.compress(table, 9))
            index[f.lookup_key(rules[label], digest)] = f.Link(block)
            proofs[f"{label}/{contract}"] = {"property": rules[label], "runtime_sha256": digest,
                                             "runtime_bytes": len(runtime(contract)), "proof": block, "library": top,
                                             "checker": "PASS"}
    index_cid = out.keep(f.dag_cbor(index), f.DAG)

    for key, (data, _) in out.blocks.items():
        (OUT / "blocks" / key).write_bytes(data)
    found = {"model": model, "libraries": libraries, "rules": rules, "proofs": proofs, "index": index_cid}
    manifest = dict(found, blocks={key: codec for key, (_, codec) in out.blocks.items()},
                    bytes=sum(len(data) for data, _ in out.blocks.values()))
    (OUT / "blocks" / "manifest.json").write_text(json.dumps(manifest, indent=1) + "\n")
    print(f"{len(out.blocks)} blocks, {manifest['bytes']} bytes, in {OUT / 'blocks'}")
    if arguments.record:
        RECORD.write_text(json.dumps(found, indent=1) + "\n")
        print(f"wrote {RECORD.name}")
    elif not RECORD.exists() or json.loads(RECORD.read_text()) != found:
        print(json.dumps(found, indent=1))
        raise SystemExit(f"DIFFERENT from {RECORD.name}")
    else:
        print(f"same as {RECORD.name}")


if __name__ == "__main__":
    main()
