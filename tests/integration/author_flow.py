"""Publish a new Lean property, prove it and reject replay against another rule. Then check a contract that is known by
nothing but a published document."""
from base64 import b64decode
from hashlib import sha256
import json
from pathlib import Path
import re

from chain import rpc
from flow import PUBLISHER, Project, expect_proof, cli, received, runtime_digest, scenario, size
from formats import DAG, ROOT, cid, model_block, valid
from local import announce, discover, run, swarm


def run_flow():
    with scenario() as lab:
        addr = lab.addresses["ImmediateExit"]
        block = rpc(lab.url, "eth_blockNumber")
        runtime = lab.build / "ImmediateExit.hex"
        digest = runtime_digest(runtime)

        # The author works offline until publish.
        author = Project(lab.community)
        author.run("init", IPFS_PATH="/nonexistent")
        config = author.folder / "ethotype.toml"
        assert config.is_file()
        config.write_text('[properties]\nsmall = "Small.lean"\n')

        def publish(bound):
            author.write(Small=f"def Small (code : ByteArray) : Prop := code.size < {bound}\n")
            key = author.publish()
            assert valid(key, DAG)
            entries = json.loads(lab.wallet("list", key, "--json"))
            assert entries == json.loads(author.run("list", "--json", IPFS_PATH="/nonexistent"))
            assert set(entries) == {"small"} and valid(entries["small"], DAG)
            ref = f"{key}/small"
            shown = lab.wallet("show", ref)
            print(ref, shown, sep="\n")
            assert entries["small"] in shown
            assert cid(model_block(), DAG) in shown
            return ref, entries["small"]

        ref, prop = publish(512)
        missing = lab.wallet("check", ref, addr, status=2)
        assert missing.startswith(f"UNKNOWN block={block} No ")
        print("Before publication:", missing)

        # The developer knows nothing but the name of the rule. Lean finds this proof alone.
        developer = Project(lab.developer)
        developer.run("init", ref)
        assert developer.run("prove", "small", runtime).startswith("CHECKED ImmediateExit.small ")
        developer.publish()
        proof = developer.proof("small", "immediate-exit")
        assert valid(proof)
        before = received(lab.client)
        result = lab.wallet("check", ref, addr)
        expect_proof(result, "PASS", block, proof, digest, url=lab.url)
        assert received(lab.client) - before >= size(lab.developer, proof)
        print("Verified:", result)

        # Recheck independently acquired code without RPC or provider discovery.
        supplied = Path(lab.client["HOME"]) / "account.hex"
        supplied.write_text(rpc(lab.url, "eth_getCode", addr, block))
        direct = dict(lab.client, ETHOTYPE_INDEXES="none")
        del direct["ETH_RPC_URL"]
        explicit = ("check", prop, supplied, "--proof", proof)
        result = cli(direct, lab.reader, *explicit)
        expect_proof(result, "PASS", None, proof, digest)
        print("Supplied bytes:", result)
        supplied.write_text("0x00")
        assert cli(direct, lab.reader, *explicit, status=2).startswith("UNKNOWN source=runtime")

        # A provider advertises the same proof under a different property.
        # Check that it really was discoverable so UNKNOWN cannot be a lookup miss.
        other_ref, other = publish(1)
        assert other != prop and other_ref != ref
        announce(lab.developer, other, digest, proof)
        assert proof in discover(lab.client, other, digest)
        refused = lab.wallet("check", other_ref, addr, status=2)
        assert refused.startswith(f"UNKNOWN block={block} No ")
        print("Replayed against code.size < 1:", refused)


def documented(heading):
    """The commands below a heading of docs/ipfs.md, as a reader copies them."""
    text = (ROOT / "docs/ipfs.md").read_text().split(f"\n### {heading}\n", 1)[1]
    return "\n".join(re.findall(r"^```sh\n(.*?)^```$", re.split(r"^##", text, maxsplit=1, flags=re.M)[0], re.M | re.S))


def run_code():
    """A reader with a node of their own gets the CID of a document, and no file, address or chain. Everything else comes
    from there: the rule, the proof and the bytes of the contract."""
    with swarm() as (author, reader):
        project, code = Project(author), bytes.fromhex("6001600201ff")
        project.settings('[properties]\nsmall = "Small.lean"\n')
        project.contract("vault", code.hex(), "Vault")
        project.write(Small="def Small (code : ByteArray) : Prop := code.size < 9\n",
                      Vault="import Small\nimport Ethotype.Vault\n"
                            "theorem Vault.small : Small Vault.code := by unfold Small; decide +kernel\n")
        tools = Path(reader["HOME"]) / "bin"
        tools.mkdir()
        (tools / "ethotype").symlink_to(PUBLISHER)

        def shell(commands, **names):
            env = dict(reader, PATH=f"{tools}:{reader['PATH']}", ETHOTYPE_INDEXES="none", **names)
            return run("bash", "-euo", "pipefail", "-c", commands, env=env, cwd=reader["HOME"], timeout=120)

        def has(env, key):
            return key in run("ipfs", "refs", "local", env=env).split()

        def proved(document):
            """The one proof that a document lists, with its links and the hash of the contract."""
            row, = json.loads(shell('ipfs dag get "$document"', document=document))["proofs"]
            digest = b64decode(row["contract"]["/"]["bytes"] + "==").hex()
            return {name: value["/"] for name, value in row.items() if name in ("rule", "proof", "code")}, digest

        # Without the code, a reader finds out which rule holds for which hash, and no more.
        closed, block, digest = project.publish("--without-code"), cid(code), sha256(code).hexdigest()
        assert not has(author, block), "The code was sent"
        assert (project.folder / ".ethotype/blocks" / block).read_bytes() == code
        links, about = proved(closed)
        assert set(links) == {"rule", "proof"} and about == digest

        # With it, the documented commands lead from there to a verdict.
        document = project.publish()
        assert document != closed and has(author, block) and not has(reader, block)
        assert proved(document) == ({**links, "code": block}, digest)
        said = shell(documented("Get a contract by its hash"), document=document, property=links["rule"], code=block)
        assert links["rule"] in shell('ethotype list "$document"', document=document)
        expect_proof(said, "PASS", None, links["proof"], runtime_digest(project.folder / "vault.hex"))
        print("From a document alone:", said)

        # A mirror has the rule, its model, the proof and the code with the one document that links them.
        shell(documented("Mirror a release"), document=document)
        assert document in run("ipfs", "pin", "ls", "--type=recursive", "--quiet", env=reader).split()
        pinned = run("ipfs", "pin", "ls", "--quiet", env=reader).split()
        assert {document, *links.values(), cid(model_block(), DAG), block} <= set(pinned), pinned


if __name__ == "__main__":
    run_flow()
    run_code()
