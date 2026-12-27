"""Publish an independent developer's exit proof to an unchanged wallet."""
import argparse
from pathlib import Path
import shutil
import tempfile

from chain import build_and_run, deploy, rpc
from e2e import publish_rule
from flow import Project, expect_proof, cli, received, runtime_digest, size
from formats import ROOT
from local import run, swarm, wallet


def prepare(tmp):
    project = tmp / "strict-exit"
    (project / "src").mkdir(parents=True)
    for name in ("foundry.toml", "src/StrictExit.sol"):
        shutil.copyfile(ROOT / "examples/strict-exit" / name, project / name)
    return project


def develop(developer, rule, runtime):
    """The project in examples/strict-exit, from the first command on."""
    example, project = ROOT / "examples/strict-exit", Project(developer)
    print(f"$ ethotype init {rule}")
    project.run("init", rule)
    if (example / "runtime.hex").read_text().strip().removeprefix("0x") != runtime.read_text():
        raise RuntimeError("The contract differs from the one in examples/strict-exit")
    project.contract("strict-exit", runtime.read_text(), "Proof")
    # What the example has, apart from the comment, the name of the file and the publisher.
    wanted = (example / "ethotype.toml").read_text().split("\n", 1)[1].replace("runtime.hex", "strict-exit.hex")
    wanted = wanted.replace("wallet.winterlock.app", rule.split("/")[0])
    if (project.folder / "ethotype.toml").read_text() != wanted:
        raise RuntimeError("examples/strict-exit has another ethotype.toml than init writes")
    return project


def negative_tests(developer, project):
    def state():
        pins = run("ipfs", "pin", "ls", "--type=recursive", "-q", env=developer)
        return sorted(pins.splitlines()), run("ipfs", "--offline", "name", "resolve",
                                              developer["ETHOTYPE_PUBLISH_INDEX"], env=developer)

    original = state()
    for label, declaration in [
        ("unrelated theorem", "theorem StrictExit.sole_exit_permission_48h : True := trivial"),
        ("sorry", "theorem StrictExit.sole_exit_permission_48h : SoleExitPermission_48h StrictExit.code := by sorry"),
    ]:
        project.write(Proof=f"import Ethotype.SoleExitPermission_48h\nimport Ethotype.StrictExit\n{declaration}\n")
        out = project.run("build", status=2) + project.run("publish", status=2)
        if out or state() != original:
            raise RuntimeError(f"Rejected {label} produced a CID, pin or publication")
        print(f"Rejected {label} without publication.")


def exercise(reader, project, negatives):
    with build_and_run(project) as url, swarm(publishers=2) as nodes:
        community, developer, client = nodes
        client["ETH_RPC_URL"] = url
        first = rpc(url, "eth_accounts")[1]
        address = deploy(url, project, "StrictExit", first, source="StrictExit.sol")
        runtime = project / "StrictExit.hex"
        prop, snapshot = publish_rule(community, label="sole-exit-permission-48h")
        print(f"Root {snapshot}")
        work = develop(developer, f"{snapshot}/sole-exit-permission-48h", runtime)
        if negatives:
            negative_tests(developer, work)

        print(f"$ ethotype check {prop} {address}")
        block = rpc(url, "eth_blockNumber")
        missing = cli(client, reader, "check", prop, address, status=2)
        print(missing)
        if not missing.startswith(f"UNKNOWN block={block} No "):
            raise RuntimeError("Expected no evidence for the new contract")

        print("$ ethotype build && ethotype publish")
        work.write(Proof=(ROOT / "examples/strict-exit/Proof.lean").read_text())
        work.publish()
        proof = work.proof("sole-exit-permission-48h", "strict-exit")
        before = received(client)
        print(f"$ ethotype check {prop} {address}")
        result = cli(client, reader, "check", prop, address)
        print(result)
        # Compare evidence only after the wallet discovers and verifies it.
        expect_proof(result, "PASS", block, proof, runtime_digest(runtime), url=url)
        delta = received(client) - before
        if delta < size(developer, proof):
            raise RuntimeError("Expected the wallet to retrieve the proof via Bitswap")
        print(f"PASS with {delta} new Bitswap bytes.")


def main():
    parser = argparse.ArgumentParser(prog="./tools/examples external", description=__doc__, allow_abbrev=False)
    parser.add_argument("--negative-tests", action="store_true", help="Also compile two invalid proof attempts")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="ethotype-external-") as directory:
        tmp = Path(directory)
        with wallet(tmp / "wallet") as reader:
            exercise(reader, prepare(tmp), args.negative_tests)
        print("The wallet's program is unchanged.")


if __name__ == "__main__":
    main()
