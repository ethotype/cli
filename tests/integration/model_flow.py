"""One rule with its own Lean definitions, from its author to a wallet that has never seen them."""
import json
import os
from pathlib import Path

from chain import rpc
from flow import Project, cli, expect_proof, fetch, received, rules_of, runtime_digest, scenario, size
from formats import undag, unpack
from local import get

# What a proof about any contract can use: the rule follows from two things that Lean computes.
LEMMAS = """import Model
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
NAMED = """import Lemmas
import Ethotype.OwnCodeOnly
import Ethotype.Simple
theorem Simple.own_code_only : OwnCodeOnly Simple.code := Lemmas.own _ (by decide +kernel)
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
        author = rules_of("own-model", lab.community)
        prop, ref = author.rules()["own-code-only"], f"{author.note()['document']}/own-code-only"
        assert json.loads(lab.wallet("list", author.note()["document"], "--json")) == {"own-code-only": prop}
        shown = lab.wallet("show", ref, "--print", "Opcodes.length")
        print(shown)
        assert "def Opcodes.length" in shown and prop in shown
        # What the author calls the model stands below its CID, with whose words these are.
        model = author.note()["model"]
        named = (f"Definitions  {model}\nModel        opcodes, in the words of the document\n"
                 "             The instructions of a contract, without the data that a PUSH carries.\n"
                 "             Gaps: It runs nothing, so it says nothing about what the instructions do.\n")
        assert named in lab.wallet("show", ref) + "\n", shown

        # A minimal proxy (EIP-1167) hands every call to another contract.
        lab.addresses["Proxy"] = "0x" + "11" * 20
        target = lab.addresses["Simple"][2:]
        rpc(lab.url, "anvil_setCode", lab.addresses["Proxy"], f"0x363d3d373d3d3d363d73{target}5af43d82803e903d91602b57fd5bf3")
        rpc(lab.url, "evm_mine")
        block = rpc(lab.url, "eth_blockNumber")
        # The developer has no file of the author. Lean computes both answers, and prove finds out which one holds.
        developer = Project(lab.developer)
        developer.run("init", ref)
        codes = {name: rpc(lab.url, "eth_getCode", lab.addresses[name], block)[2:] for name in ("Simple", "Proxy")}
        for name, code in codes.items():
            (developer.folder / f"{name}.hex").write_text(code)
            assert developer.run("prove", "own-code-only", f"{name}.hex").startswith("CHECKED ")
        developer.publish()
        verdicts, start = set(), received(lab.client)
        for name, code in codes.items():
            addr, runtime = lab.addresses[name], developer.folder / f"{name}.hex"
            verdict = "FAIL" if runs_foreign_code(bytes.fromhex(code)) else "PASS"
            verdicts.add(verdict)
            key = developer.proof("own-code-only", name.lower())
            result = lab.wallet("check", ref, addr, status=int(verdict == "FAIL"))
            expect_proof(result, verdict, block, key, runtime_digest(runtime), url=lab.url)
            print(name, result)
        assert verdicts == {"PASS", "FAIL"}
        # The document of the developer brings both proofs at once.
        assert received(lab.client) - start >= sum(size(lab.developer, proof["proof"]) for proof in developer.note()["proofs"])

        # A saved copy needs neither IPFS nor the author's source.
        saved = Path(lab.client["HOME"]) / "saved"
        lab.wallet("fetch", ref, "--out", saved)
        evidence = saved / "proof.zlib"
        evidence.write_bytes(fetch(lab.client, lab.reader, key))
        (saved / "code.hex").write_text(runtime.read_text())
        offline = dict(lab.client, HOME=str(saved), IPFS_PATH=str(saved / "none"), ETHOTYPE_INDEXES="none",
                       ELAN_HOME=lab.client.get("ELAN_HOME", os.path.expanduser("~/.elan")))
        del offline["ETH_RPC_URL"]
        result = cli(offline, lab.reader, "check", "own-code-only", "code.hex", "--proof", "proof.zlib",
                     status=int(verdict == "FAIL"))
        expect_proof(result, verdict, None, key, runtime_digest(runtime))
        print("Offline", result)
        with_library(lab, ref, prop, developer.folder / "Simple.hex")


def with_library(lab, ref, prop, runtime):
    """A proof can name a library of theorems. The wallet fetches it because the proof names it."""
    project = Project(lab.developer)
    project.run("init", ref)
    config = project.folder / "ethotype.toml"
    config.write_text(config.read_text().replace("\n[properties]", 'library = ["Lemmas"]\n\n[properties]'))
    project.contract("simple", runtime.read_text(), "Named")
    project.write(Lemmas=LEMMAS, Named=NAMED)
    project.publish()
    note, key = project.note(), project.proof("own-code-only", "simple")
    # The proof names a library with its theorem, and that one rests on the library of the project.
    upper = unpack(get(lab.developer, key)).split(b"\n")[0].split(b" ")[5].decode()
    blocks = [upper, note["library"]]
    lists = [undag(get(lab.developer, name)) for name in blocks]
    assert [listed["base"] for listed in lists] == [note["library"], note["model"]], lists
    blocks += [part for listed in lists for part in listed["parts"]]
    before = received(lab.client)
    result = lab.wallet("check", prop, runtime, "--proof", key)
    expect_proof(result, "PASS", None, key, runtime_digest(runtime))
    assert received(lab.client) >= before + sum(len(get(lab.developer, name)) for name in blocks)
    print(f"With two libraries in {len(blocks)} blocks: {result}")


if __name__ == "__main__":
    run_flow()
