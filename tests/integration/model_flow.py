"""One rule with its own Lean definitions, from its author to a wallet that has never seen them."""
import json
import os
from pathlib import Path
import shutil
import zlib

from chain import rpc
from flow import PUBLISHER, cli, expect_proof, fetch, received, runtime_digest, scenario
from formats import DAG, ROOT, cid, library_block, model_block, property_cid, text_blocks
from local import put

EXAMPLE = ROOT / "examples/own-model"
# What a proof about any contract can use: the rule follows from two things that Lean computes.
LEMMAS = """import Opcodes
namespace Lemmas

/-- What Lean computes in one go over the list of all opcodes. -/
def clean (opcodes : List Nat) : Bool :=
  opcodes.head? != some 0xef && opcodes.all fun opcode => opcode != 0xf4 && opcode != 0xf2

theorem own (code : ByteArray) (h : clean (Opcodes.instructions code) = true) :
    (Opcodes.instructions code).head? ≠ some 0xef ∧
    0xf4 ∉ Opcodes.instructions code ∧ 0xf2 ∉ Opcodes.instructions code := by
  simp only [clean, Bool.and_eq_true, bne_iff_ne, List.all_eq_true] at h
  exact ⟨h.1, fun found => (h.2 _ found).1 rfl, fun found => (h.2 _ found).2 rfl⟩

end Lemmas
"""
NAMED = """import Target
import Lemmas
theorem certificate : Target.property Target.runtime := Lemmas.own _ (by decide +kernel)
"""


def runs_foreign_code(code):
    """An independent answer to the same question."""
    at = 0
    while at < len(code):
        if code[at] in (0xf2, 0xf4):
            return True
        at += code[at] - 0x5e if 0x60 <= code[at] <= 0x7f else 1
    return code[0] == 0xef


def run_flow():
    with scenario() as lab:
        author, developer = lab.work / "author", lab.work / "developer"
        for folder, files in ((author, ("Opcodes.lean", "OwnCodeOnly.lean", "ethotype.toml")),
                              (developer, ("Opcodes.lean", "Proof.lean"))):
            folder.mkdir()
            for name in files:
                shutil.copy(EXAMPLE / name, folder)
        (developer / "ethotype.toml").write_text('model = ["Opcodes"]\n')
        lab.community["HOME"], lab.developer["HOME"] = str(author), str(developer)

        cli(lab.community, PUBLISHER, "build", quiet=True)
        prop = cli(lab.community, PUBLISHER, "id", "own-code-only")
        catalog = cli(lab.community, PUBLISHER, "publish", quiet=True)
        ref = f"{catalog}/own-code-only"
        assert json.loads(lab.wallet("list", catalog, "--json")) == {"own-code-only": prop}
        shown = lab.wallet("show", ref, "--print", "Opcodes.length")
        print(shown)
        assert "def Opcodes.length" in shown and prop in shown

        # A minimal proxy (EIP-1167) hands every call to another contract.
        lab.addresses["Proxy"] = "0x" + "11" * 20
        target = lab.addresses["Simple"][2:]
        rpc(lab.url, "anvil_setCode", lab.addresses["Proxy"], f"0x363d3d373d3d3d363d73{target}5af43d82803e903d91602b57fd5bf3")
        rpc(lab.url, "evm_mine")
        block = rpc(lab.url, "eth_blockNumber")
        proof = (EXAMPLE / "Proof.lean").read_text()
        verdicts = set()
        for name in ("Simple", "Proxy"):
            addr = lab.addresses[name]
            code = rpc(lab.url, "eth_getCode", addr, block)
            runtime = developer / f"{name}.hex"
            runtime.write_text(code[2:])
            verdict = "FAIL" if runs_foreign_code(bytes.fromhex(code[2:])) else "PASS"
            verdicts.add(verdict)
            if verdict == "FAIL":
                (developer / "Proof.lean").write_text(proof.replace(": Target", ": ¬ Target"))
            else:
                (developer / "Proof.lean").write_text(proof)
            key = cli(lab.developer, PUBLISHER, "publish", "proof", ref, runtime, "--lean", developer / "Proof.lean", quiet=True)
            before = received(lab.client)
            result = lab.wallet("check", ref, addr, status=int(verdict == "FAIL"))
            expect_proof(result, verdict, block, key, runtime_digest(runtime), url=lab.url)
            assert received(lab.client) > before
            print(name, result)
        assert verdicts == {"PASS", "FAIL"}

        # A saved copy needs neither IPFS nor the author's source.
        saved = Path(lab.client["HOME"]) / "saved"
        lab.wallet("fetch", ref, "--out", saved)
        evidence = saved / "proof.pcc"
        evidence.write_bytes(fetch(lab.client, lab.reader, key))
        (saved / "code.hex").write_text(runtime.read_text())
        offline = dict(lab.client, HOME=str(saved), IPFS_PATH=str(saved / "none"), ETHOTYPE_INDEXES="disabled",
                       ELAN_HOME=lab.client.get("ELAN_HOME", os.path.expanduser("~/.elan")))
        del offline["ETH_RPC_URL"]
        result = cli(offline, lab.reader, "check", "own-code-only", "code.hex", "--proof", "proof.pcc",
                     status=int(verdict == "FAIL"))
        expect_proof(result, verdict, None, key, runtime_digest(runtime))
        print("Offline", result)
        with_library(lab, prop, developer / "Simple.hex")


def with_library(lab, prop, runtime):
    """A proof can name a library of theorems. The developer pins its blocks beside the proof, and the wallet
    fetches them because the proof names them. No command publishes a library, so the blocks go to the node one by one.
    """
    folder = lab.work / "library"
    folder.mkdir()
    shutil.copy(EXAMPLE / "Opcodes.lean", folder)
    (folder / "Lemmas.lean").write_text(LEMMAS)
    (folder / "Named.lean").write_text(NAMED)
    author = dict(lab.developer, HOME=str(folder))
    (folder / "rule.expr").write_bytes(fetch(lab.developer, PUBLISHER, "--predicate", prop))
    model = ("lean-export", "--model", "Opcodes.lean", "definitions.ndjson")
    cli(author, PUBLISHER, "lean-export", "--define", "Opcodes.lean", "definitions.ndjson", quiet=True)
    cli(author, PUBLISHER, *model, "--define-library", "Lemmas.lean", "lemmas.ndjson", "Lemmas.own", quiet=True)
    cli(author, PUBLISHER, *model, "--library", "Lemmas.lean", "lemmas.ndjson", "rule.expr", runtime, "Named.lean",
        "named.pcc", quiet=True)
    listed = model_block(text_blocks((folder / "definitions.ndjson").read_bytes()))
    assert property_cid((folder / "rule.expr").read_bytes(), listed) == prop
    parts = text_blocks((folder / "lemmas.ndjson").read_bytes())
    library = library_block(cid(listed, DAG), parts)
    named = (folder / "named.pcc").read_bytes()
    assert named.split(b"\n")[0].split(b" ")[4].decode() == cid(library, DAG) and b"\nc Lemmas.own\n" in named
    for block in parts:
        put(lab.developer, block)
    put(lab.developer, library, "dag-cbor")
    key = put(lab.developer, zlib.compress(named, 9))
    before = received(lab.client)
    result = lab.wallet("check", prop, runtime, "--proof", key)
    expect_proof(result, "PASS", None, key, runtime_digest(runtime))
    assert received(lab.client) >= before + len(library) + sum(map(len, parts))
    print(f"With a library in {len(parts)} part: {result}")


if __name__ == "__main__":
    run_flow()
