"""Run three isolated Kubo nodes and a local Ethereum chain. No public publication."""
import argparse
import re
import zlib

from chain import CONTROLLERS, rpc
from flow import PUBLISHER, Project, expect_proof, fetch, cli, received, runtime_digest, scenario, size
from formats import ROOT
from local import run


def publish_rule(community, hours="48", domain=None, label="exit"):
    """The wallet's rule, on the model of the exit rules. Returns its CID and that of the document."""
    folder, author = ROOT / "examples/wallet-rules", Project(community)
    source = (folder / "RightToExit.lean").read_text(encoding="utf-8")
    if hours == "0":
        source = source.replace("172800", "0").replace("within 48 hours", "immediately")
    author.write(Exit=(folder / "Exit.lean").read_text(encoding="utf-8"), RightToExit=source)
    author.settings(f'model = ["Exit"]\n\n[properties]\n{label} = "RightToExit.lean"\n')
    snapshot = author.publish(*(["--domain", domain] if domain else []))
    return author.rules()[label], snapshot


def controllers(build, hours="48"):
    """The lemmas about the demo contracts, and for each of them the end of the theorem about a rule."""
    text = (ROOT / "tests/contracts/Controllers.lean").read_text(encoding="utf-8")
    # Embed the freshly built runtimes, so that the lemmas reduce against the same instructions that Anvil runs.
    for contract, value in CONTROLLERS.items():
        code = bytes.fromhex((build / f"{contract}.hex").read_text())
        text, count = re.subn(rf"(?m)^(def {value} : ByteArray := ).*$", rf"\g<1>⟨#{list(code)}⟩", text)
        assert count == 1, value
    deadline = f"(BitVec.ofNat 256 {int(hours) * 3600})"
    return text, {
        "ImmediateExit": ("", f"Exit.immediate_pass {deadline}"),
        "DelayedExit": ("¬ " if hours == "0" else "", f"Exit.delayed_{'fail' if hours == '0' else 'pass'} {deadline} rfl"),
        "VendorVeto": ("¬ ", f"Exit.veto_fail {deadline} rfl"),
    }


def add_controllers(project, module, build, names=tuple(CONTROLLERS), hours="48"):
    """The contracts and a theorem about each of them, for the rule in this module."""
    lemmas, ends = controllers(build, hours)
    project.write(Controllers=lemmas)
    for name in names:
        sign, proof = ends[name]
        project.write(**{f"{name}Proof": f"import Controllers\nimport {module}\nimport Ethotype.{name}\n\n"
                                         f"theorem {name}.exit : {sign}{module.rsplit('.')[-1]} {name}.code := {proof}\n"})
        project.contract(slug(name), (build / f"{name}.hex").read_text(), f"{name}Proof")


def slug(name):
    """DelayedExit is delayed-exit in ethotype.toml."""
    return re.sub(r"(?<=[a-z])(?=[A-Z])", "-", name).lower()


def prove_exits(developer, rule, build, names=tuple(CONTROLLERS), hours="48"):
    """What a developer does who knows the rule by its published name. Returns the CID of each proof."""
    project = Project(developer)
    project.run("init", rule)
    # The text of a model has no equations and no default values, which these lemmas use. The author's file has them,
    # and it gives the same model. A build with any other file ends with an error.
    config = project.folder / "ethotype.toml"
    config.write_text(re.sub(r'(?m)^model = ".*"$', 'model = ["Exit"]', config.read_text()))
    project.write(Exit=(ROOT / "examples/wallet-rules/Exit.lean").read_text(encoding="utf-8"))
    label = rule.split("/")[1]
    add_controllers(project, "Ethotype." + "".join(word.capitalize() for word in label.split("-")), build, names, hours)
    project.publish()
    return {name: project.proof(label, slug(name)) for name in names}


def exercise(hours):
    with scenario() as lab:
        nodes = (lab.community, lab.developer, lab.client)
        print("Private loopback swarm:", run("ipfs", "version", env=lab.client))
        for role, env in zip(("community", "developer", "wallet"), nodes):
            print(role, run("ipfs", "id", "--format=<id>", env=env))
        prop, snapshot = publish_rule(lab.community, hours)
        print(f"Document {snapshot}")
        print(f"Property {prop} ({size(lab.community, prop)} bytes)", flush=True)

        block = rpc(lab.url, "eth_blockNumber")
        # Check from the author node so the wallet still starts cold.
        missing = cli(dict(lab.community, ETH_RPC_URL=lab.url), PUBLISHER, "check", prop,
                      lab.addresses["ImmediateExit"], status=2)
        print(f"Before publication: {missing}", flush=True)
        if not missing.startswith(f"UNKNOWN block={block} No "):
            raise RuntimeError("expected missing evidence for the known runtime")

        published = prove_exits(lab.developer, f"{snapshot}/exit", lab.build, hours=hours)
        for name, cid in published.items():
            data = fetch(lab.developer, PUBLISHER, cid)
            print(f"{name}: {len(data)} compressed bytes, {len(zlib.decompress(data))} proof bytes", flush=True)
        if not received(lab.developer) or received(lab.client):
            raise RuntimeError("expected developer downloads and a cold verifier")
        print(f"Developer received {received(lab.developer)} bytes. Wallet starts at zero.")
        expected = {"ImmediateExit": 0, "DelayedExit": int(hours == "0"), "VendorVeto": 1, "Simple": 2}
        for name, status in expected.items():
            address = lab.addresses[name]
            before = received(lab.client)
            # Proof CIDs never enter the wallet. Compare its independent result only after it exits.
            print(f"$ ethotype check {prop} {address}", flush=True)
            result = lab.wallet("check", prop, address, status=status)
            print(result, flush=True)
            if name in published:
                digest = runtime_digest(lab.build / f"{name}.hex")
                expect_proof(result, ("PASS", "FAIL")[status], block, published[name], digest, url=lab.url)
            elif not result.startswith(f"UNKNOWN block={block} No "):
                raise RuntimeError(f"unexpected verdict for {name}: {result}")
            print(f"{name}: {received(lab.client) - before} new Bitswap bytes")
        if not received(lab.client):
            raise RuntimeError("wallet verified without receiving any Bitswap data")
        print(f"Wallet received {received(lab.client)} total Bitswap bytes. All verdicts matched.")


def main():
    parser = argparse.ArgumentParser(prog="./tools/examples ipfs", description=__doc__)
    parser.add_argument("--hours", choices=["0", "48"], default="48")
    args = parser.parse_args()
    exercise(args.hours)


if __name__ == "__main__":
    main()
