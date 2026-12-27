#!/usr/bin/env python3
"""Check the blocks that `export.py` wrote as a user does, without a network, and measure what that takes.

  python3 measure.py checks   check every proof with `ethotype check` from the folder of blocks: first in a new home,
                              where the kernel goes through the model and the libraries, then once more with the layers
                              that the first check kept. Then ask about a contract with one changed byte, and give the
                              program a library with one changed byte. Both have to end with UNKNOWN.
  python3 measure.py layers   count the steps of the kernel for each layer and each proof, with the processor time and
                              the memory of the process that loads it.

`checks` puts the account of `signer-only-payment` on a local chain, because the rule reads a storage slot. It needs
`anvil` and `cast` of Foundry for that. Each run makes new folders under <export folder>/measured. Environment: as for
export.py, with the folder that it wrote.
"""
from contextlib import contextmanager
import json
import os
from pathlib import Path
import re
import socket
import subprocess
import sys
import time
import zlib

import build
import export

HERE, OUT, PROGRAM = export.HERE, export.OUT, export.PROGRAM
WORK, BLOCKS = OUT / "work", OUT / "blocks"
# The account of signer-only-payment, and the same with one changed byte.
ACCOUNT, CHANGED = "0x00000000000000000000000000000000000acc01", "0x00000000000000000000000000000000000acc02"
SIGNER, OTHER = "0x70997970C51812dc3A010C7d01b50e0d17dc79C8", "0x3C44CdDdB6a900fa2b585dd299e03d12FA4293BC"

STEPS = """import Predicate
import PccModel
open Lean PCC

/-- What the kernel has counted on this thread. It stops at a budget, so this is the least budget with which it
    still accepts a small theorem. -/
def counted (env : Kernel.Environment) : IO Nat := do
  let one := mkRawNatLit 1
  let type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) one one
  let value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) one
  let decl := Declaration.thmDecl { name := `_probe, levelParams := [], type, value }
  let mut (low, high) := (0, 4000000000)
  while high - low > 1 do
    let mid := (low + high) / 2
    if (env.addDeclCore mid.toUSize 8192 decl none).toOption.isSome then high := mid else low := mid
  return high

/-- What Linux says about this process: its processor time in hundredths of a second, and the most memory that it
    has had, in kB. -/
def spent : IO (Nat × Nat) := do
  let fields := (← IO.FS.readFile "/proc/self/stat").splitOn " "
  let some peak := (← IO.FS.lines "/proc/self/status").find? (·.startsWith "VmHWM:") | throw <| IO.userError "no peak"
  return (fields[13]!.toNat! + fields[14]!.toNat!, ((peak.splitOn " ").filterMap (·.toNat?)).headD 0)

/-- The steps that the kernel spends on a declaration. The thread has to do something else first: what it does not
    wait for is computed by the thread that starts it, and counted there. -/
def stepsOf (env : Kernel.Environment) (decl : Declaration) : IO Nat := do
  let checking ← IO.asTask (prio := .dedicated) do
    let small ← counted env
    match env.addDeclCore 4000000000 8192 decl none with
    | .ok env => return (← counted env) - small
    | .error _ => throw <| IO.userError "the kernel rejects it"
  IO.ofExcept (← IO.wait checking)

/-- The steps for the statement of a proof, as `Verify.lean` writes it, and for the proof. -/
def proofSteps (model top : Kernel.Environment) (predicate runtime proof : String) : IO String := do
  let rule ← readRule model predicate
  let subject := bytesTerm (← readRuntime runtime (empty := true))
  let (header, rows) ← readTable proof proofBytes
  let some terms := decode rows (some subject) proofRows | throw <| IO.userError "invalid proof"
  let some value := terms.back? | throw <| IO.userError "empty proof"
  let policy := mkApp rule.term subject
  let count := rule.inputs.count
  let type ← if count == 0 then pure policy else do
    let some row := (header.splitOn " ").getLast?.bind (·.toNat?) | throw <| IO.userError "no evaluator"
    pure (evaluationGoal policy terms[row]! count)
  let statement := Declaration.defnDecl {
    name := `_statement, levelParams := [], type := bindInputs count (mkSort .zero),
    value := policy, hints := .abbrev, safety := .safe }
  let theorem_ := Declaration.thmDecl { name := `_proof, levelParams := [], type, value }
  return s!"{← stepsOf rule.env statement} {← stepsOf (← meet top rule) theorem_}"

/-- args: the model and libraries from the lowest one upwards, then for each proof `/ RULE RUNTIME PROOF`.
    Prints for each layer the steps, the processor time and the most memory until then, and the steps for each
    proof. Each layer is loaded on a thread of its own, as in the checker, with a budget that none reaches. -/
def main (args : List String) : IO Unit := do
  let (model :: libraries) :: proofs := args.splitOn "/" | throw <| IO.userError "usage"
  initSearchPath (← findSysroot)
  let load := fun (below : Kernel.Environment) path added => do
    let (before, _) ← spent
    let loading ← IO.asTask (prio := .dedicated) do
      let (env, _) ← Model.load below path 4000000000 4000000000 (rests := true) (added := added)
      let (after, peak) ← spent
      return (env, s!"{← counted env} {after - before} {peak}")
    let (env, line) ← IO.ofExcept (← IO.wait loading)
    IO.println line
    return env
  let model ← load (← Model.base).toKernelEnv model false
  let mut top := model
  for path in libraries do top ← load top path true
  for proof in proofs do
    let [predicate, runtime, table] := proof | throw <| IO.userError "usage"
    IO.println (← proofSteps model top predicate runtime table)
"""


def measured(command, cwd, environment, statuses=(0,)):
    """Run a command. Returns what it printed, its seconds, its processor time and the most memory, in GB, that one
    of its processes had."""
    started = time.monotonic()
    done = subprocess.run(["/usr/bin/time", "-v", *map(str, command)], cwd=cwd, env=environment, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    seconds = time.monotonic() - started
    found = {name: float(value) for name, value in re.findall(r"\t([A-Z][^:]*): ([0-9.]+)\n", done.stderr)}
    if done.returncode not in statuses or not found:
        raise SystemExit(f"failed with status {done.returncode}\n{done.stdout}\n{done.stderr[-3000:]}")
    processor = found["User time (seconds)"] + found["System time (seconds)"]
    return done.stdout.strip(), done.stderr, seconds, processor, found["Maximum resident set size (kbytes)"] / 1e6


def new_folder(name):
    """A folder that nobody has used, with a home in it that only this user can read."""
    count = 1
    while (folder := OUT / "measured" / f"{name}-{count}").exists():
        count += 1
    folder.mkdir(parents=True)
    (folder / "home").mkdir(mode=0o700)
    return folder


def changed(contract):
    """The bytes of a contract with another last byte."""
    code = bytearray(export.runtime(contract))
    code[-1] ^= 1
    return bytes(code)


@contextmanager
def chain(folder, tools):
    """A local chain with the two accounts, whose storage slot 0 holds SIGNER. Yields its URL."""
    with socket.socket() as free:
        free.bind(("127.0.0.1", 0))
        port = free.getsockname()[1]
    url = f"http://127.0.0.1:{port}"
    with (folder / "anvil.log").open("w") as log:
        anvil = subprocess.Popen(["anvil", "--port", str(port)], env=tools, stdout=log, stderr=log)
        try:
            def cast(*arguments):
                return subprocess.run(["cast", "rpc", "--rpc-url", url, *arguments], env=tools, text=True,
                                      capture_output=True).returncode
            for _ in range(100):
                if not cast("eth_chainId"):
                    break
                time.sleep(0.1)
            word = "0x" + SIGNER[2:].lower().zfill(64)
            for call in (["anvil_setCode", ACCOUNT, "0x" + export.runtime("account").hex()],
                         ["anvil_setCode", CHANGED, "0x" + changed("account").hex()],
                         ["anvil_setStorageAt", ACCOUNT, "0x0", word], ["anvil_setStorageAt", CHANGED, "0x0", word],
                         ["anvil_mine"]):
                if cast(*call):
                    raise SystemExit(f"the local chain refuses {call[0]}")
            yield url
        finally:
            anvil.terminate()
            anvil.wait()


def wallet(folder, blocks, **more):
    """What `ethotype check` runs with: a new home, the folder of blocks, no gateway, no notices."""
    return {"PATH": os.environ["PATH"], "HOME": str(folder / "home"),
            "ELAN_HOME": os.environ.get("ELAN_HOME", str(Path.home() / ".elan")), "ETHOTYPE_BLOCKS": str(blocks),
            "ETHOTYPE_GATEWAYS": "none", "ETHOTYPE_NOTICES": "none", **more}


def ask(environment, folder, rule, subject, proof, expected, *more):
    """One `ethotype check` that has to give this answer. Returns its seconds, processor time and memory."""
    said, why, seconds, processor, peak = measured(
        [PROGRAM, "check", rule, subject, "--proof", proof, *more], folder, environment, statuses=(0, 1, 2))
    verdict = said.split()[0] if said else "?"
    if verdict != expected:
        raise SystemExit(f"{verdict} and not {expected}:\n{said}\n{why}")
    if verdict == "UNKNOWN":
        print("    " + said.split("\n")[0])
    return seconds, processor, peak


def other_library(folder, found):
    """The blocks once more, with one changed byte in the certificate library of WETH9. A changed block alone would
    not have its CID any more, and the program would not even read it. So this makes valid blocks from the changed
    text, a library of the contract on that, and a proof that names it. Returns the folder and the proof."""
    f = export.formats()
    store = folder / "blocks"
    store.mkdir()
    for block in BLOCKS.iterdir():
        if block.name != "manifest.json":
            (store / block.name).symlink_to(block)

    def library(base, text):
        parts = f.large_blocks(text)
        listed = f.library_block(base, parts)
        for data, key in [*((part, f.cid(part)) for part in parts), (listed, f.cid(listed, f.DAG))]:
            if not (store / key).exists():
                (store / key).write_bytes(data)
        return f.cid(listed, f.DAG)

    # The last digit of the first number in the text.
    text = (WORK / "weth9-certificate.ndjson").read_bytes()
    number = re.search(rb'"natVal":"([0-9]+)"', text)
    at = number.end(1) - 1
    other = text[:at] + bytes([text[at] ^ 1]) + text[at + 1:]
    print(f"    {text[number.start():number.end()].decode()} is now {other[number.start():number.end()].decode()}")
    lower = library(found["libraries"]["general"], other)
    top = library(lower, (WORK / "weth9.ndjson").read_bytes())
    proof = (WORK / "proofs/quiet-transfer-weth9/proof.pcc").read_bytes()
    packed = zlib.compress(proof.replace(found["libraries"]["weth9"].encode(), top.encode()), 9)
    (store / f.cid(packed)).write_bytes(packed)
    return store, f.cid(packed)


def checks(found):
    folder = new_folder("checks")
    rows = []
    with chain(folder, os.environ) as url:
        for name, proof in found["proofs"].items():
            rule, contract = name.split("/")
            here = folder / name.replace("/", "-")
            here.mkdir()
            (here / "home").mkdir(mode=0o700)
            signer = rule == "signer-only-payment"
            environment = wallet(here, BLOCKS, **({"ETH_RPC_URL": url} if signer else {}))
            subject = ACCOUNT if signer else HERE / contract / f"{contract}.hex"
            more = ["--input", f"signer={SIGNER}"] if signer else []
            first = ask(environment, here, proof["property"], subject, proof["proof"], "PASS", *more)
            later = ask(environment, here, proof["property"], subject, proof["proof"], "PASS", *more)
            rows.append((name, first, later))
            print(f"{name}: PASS in {first[0]:.0f} s, then in {later[0]:.1f} s", flush=True)
            if signer:
                ask(environment, here, proof["property"], subject, proof["proof"], "FAIL", "--input", f"signer={OTHER}")
                print(f"{name}: FAIL for another signer")
            # In the home that has kept every layer for the right contract.
            print(f"{name} with one changed byte of the contract")
            (here / "changed.hex").write_text(changed(contract).hex())
            subject = CHANGED if signer else here / "changed.hex"
            ask(environment, here, proof["property"], subject, proof["proof"], "UNKNOWN", *more)
    print("quiet-transfer/weth9 with one changed byte of the certificate library")
    here = folder / "changed-library"
    here.mkdir()
    (here / "home").mkdir(mode=0o700)
    store, proof = other_library(here, found)
    ask(wallet(here, store), here, found["rules"]["quiet-transfer"], HERE / "weth9/weth9.hex", proof, "UNKNOWN")
    print("\n| Check | First | Processor | Memory | Later | Processor | Memory |\n" + "| --- " * 7 + "|")
    for name, first, later in rows:
        rule, contract = name.split("/")
        print(f"| `{rule}` for {contract} | {first[0]:.0f} s | {first[1]:.0f} s | {first[2]:.1f} GB "
              f"| {later[0]:.1f} s | {later[1]:.1f} s | {later[2]:.1f} GB |")


def layers(found):
    folder = new_folder("layers")
    (folder / "Steps.lean").write_text(STEPS)
    environment = build.lean_environment()
    environment["LEAN_PATH"] = str(OUT / "checker")
    f = export.formats()

    print("| What | Text | Parts | Compressed | Steps | Processor | Memory |\n" + "| --- " * 7 + "|")
    seen = set()
    for contract, listed in export.CONTRACTS.items():
        names = ["model", "general", f"{contract}-certificate", *([contract] if listed else [])]
        proofs = [f"{rule}/{contract}" for rule, *_ in listed]
        folders = [WORK / "proofs" / proof.replace("/", "-") for proof in proofs]
        tables = [part for proof in folders
                  for part in ("/", *(proof / file for file in ("predicate.expr", "runtime.hex", "proof.pcc")))]
        said, *_ = measured(["lean", "-j1", "-s", "65536", "--run", "Steps.lean",
                             *(WORK / f"{name}.ndjson" for name in names), *tables], folder, environment)
        lines = said.split("\n")
        for name, line in zip(names, lines):
            if name in seen:
                continue
            seen.add(name)
            steps, hundredths, peak = map(int, line.split())
            text = (WORK / f"{name}.ndjson").read_bytes()
            parts = f.large_blocks(text)
            print(f"| {name} | {len(text):,} | {len(parts)} | {sum(map(len, parts)):,} | {steps:,} "
                  f"| {hundredths / 100:.1f} s | {peak / 1e6:.1f} GB |", flush=True)
        for proof, where, line in zip(proofs, folders, lines[len(names):], strict=True):
            statement, steps = map(int, line.split())
            table = (where / "proof.pcc").read_bytes()
            print(f"| proof `{proof}` | {len(table):,} | 1 | {len(zlib.compress(table, 9)):,} "
                  f"| {steps:,}, and {statement:,} for its statement | | |", flush=True)


if __name__ == "__main__":
    wanted = {"checks": checks, "layers": layers}
    if len(sys.argv) != 2 or sys.argv[1] not in wanted:
        raise SystemExit(__doc__)
    wanted[sys.argv[1]](json.loads((BLOCKS / "manifest.json").read_text()))
