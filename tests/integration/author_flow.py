"""Publish a new Lean property, prove it and reject replay against another rule."""
import json
from pathlib import Path

from chain import rpc
from flow import Project, expect_proof, cli, received, runtime_digest, scenario, size
from formats import DAG, cid, model_block, valid
from local import announce, discover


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
            key = author.publish("--domain", "example.org")
            assert valid(key)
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
        direct = dict(lab.client, ETHOTYPE_INDEXES="disabled")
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


if __name__ == "__main__":
    run_flow()
