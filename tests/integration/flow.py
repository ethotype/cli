"""Shared fixtures and independent checks for private Ethotype integration runs."""
from contextlib import contextmanager
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import tempfile

from chain import chain, rpc
from formats import ROOT
from local import ETHOTYPE, run, swarm, wallet

PUBLISHER = ETHOTYPE


def cli(env, executable, *args, status=0, quiet=False, cwd=None):
    result = subprocess.run([executable, *args], env=env, cwd=cwd or env["HOME"], capture_output=True,
                            timeout=600, text=True)
    if result.stderr and (not quiet or result.returncode != status):
        print(result.stderr.rstrip(), flush=True)
    output = result.stdout.strip()
    if result.returncode != status:
        raise RuntimeError(f"ethotype {args[0]} returned {result.returncode}, expected {status}: {output}")
    return output


class Project:
    """A folder of its own for somebody who writes rules or proves them. It uses the node of this person."""

    def __init__(self, env):
        self.env, self.folder = env, Path(tempfile.mkdtemp(prefix="project-", dir=env["HOME"]))

    def run(self, *args, status=0, **settings):
        return cli(dict(self.env, **settings), PUBLISHER, *args, status=status, quiet=True, cwd=self.folder)

    def write(self, **files):
        """Lean files by the names of their modules."""
        for name, text in files.items():
            (self.folder / f"{name}.lean").write_text(text)

    def settings(self, text):
        """Add lines at the end of ethotype.toml."""
        path = self.folder / "ethotype.toml"
        path.write_text((path.read_text() if path.exists() else "") + text)

    def contract(self, name, code, *proofs):
        """The bytes of a contract in hex, and the Lean files with the theorems about it."""
        (self.folder / f"{name}.hex").write_text(code)
        self.settings(f'\n[contracts.{name}]\ncode = "{name}.hex"\nproofs = {json.dumps([f"{file}.lean" for file in proofs])}\n')

    def publish(self, *options):
        """Build without IPFS, unless a published rule has to come first, and publish what was built. Returns the CID of
        the document. For a domain that is the one with everything else that the domain publishes. Without the code of the
        contracts it has no links to it."""
        offline = {} if re.search('"bafy', (self.folder / "ethotype.toml").read_text()) else {"IPFS_PATH": "/nonexistent"}
        reviewed = self.run("build", **offline)
        document = self.run("publish", "--expect", reviewed, *options)
        if document != reviewed and not {"--domain", "--without-code"} & set(options):
            raise RuntimeError("The published document differs from the build")
        self.env.publishes(document)
        return document

    def note(self):
        return json.loads((self.folder / ".ethotype/build.json").read_text())

    def rules(self):
        return self.note()["properties"]

    def proof(self, rule, contract):
        """The CID of a proof, which the wallet never gets from us."""
        found, = [proof["proof"] for proof in self.note()["proofs"] if (proof["rule"], proof["contract"]) == (rule, contract)]
        return found


def rules_of(example, env):
    """Somebody publishes the rules of an example, without its contracts. Returns the project."""
    folder, author = ROOT / "examples" / example, Project(env)
    text = (folder / "ethotype.toml").read_text().split("\n[contracts.")[0]
    author.settings(text)
    files = [folder / f"{name}.lean" for name in re.findall(r'"(\w+)(?:\.lean)?"', text)]
    author.write(**{path.stem: path.read_text() for path in files if path.is_file()})
    author.publish()
    return author


def develop(env, example, rules, contract, code, *files):
    """Somebody else proves published rules for one contract, with theorems of an example. These import the rules by
    their CIDs here. Returns the CIDs of the proofs by rule."""
    names = {label: "".join(word.capitalize() for word in label.split("-")) for label in rules}
    own = "|".join(names.values())
    text = {file: re.sub(rf"(?m)^import ({own})$", r"import Ethotype.\1", (ROOT / "examples" / example / f"{file}.lean").read_text())
            for file in files}
    used = [label for label, name in names.items() if any(f"import Ethotype.{name}\n" in lines for lines in text.values())]
    project = Project(env)
    project.settings("[properties]\n" + "".join(f'{label} = "{rules[label]}"\n' for label in used))
    project.contract(contract, code, *files)
    project.write(**text)
    project.publish()
    return {proof["rule"]: proof["proof"] for proof in project.note()["proofs"]}


def publish_example(name, contract, runtime, community, developer, client):
    """One node publishes the rule of an example, and another one a proof about it."""
    rules = rules_of(name, community).rules()
    prop, proof = rules[name], develop(developer, name, rules, contract, runtime.read_text(), "Proof")[name]
    if not received(developer) or received(client):
        raise RuntimeError("Expected developer downloads and a cold wallet")
    print("Property", prop)
    print("Proof   ", proof, f"({size(developer, proof)} bytes)")
    return prop, proof


def fetch(env, executable, *args):
    if not args[0].startswith("--"):
        args = ("--raw", *args)
    return subprocess.check_output([executable, "fetch", *args], env=env, cwd=env["HOME"], timeout=45)


def received(env):
    stats = json.loads(run("ipfs", "stats", "bitswap", "--enc=json", env=env))
    return stats["DataReceived"]


def size(env, cid):
    return json.loads(run("ipfs", "block", "stat", "--enc=json", cid, env=env))["Size"]


def runtime_digest(path):
    return sha256(bytes.fromhex(path.read_text())).hexdigest()


def expect_proof(result, verdict, block, proof, digest, *, url=None):
    """Compare the proof, code and chain provenance after independent discovery."""
    source = "source=runtime" if block is None else f"block={block}"
    expected = [verdict, source, f"proof={proof}", f"runtime_sha256={digest}"]
    if block is not None:
        block_hash = rpc(url, "eth_getBlockByNumber", block, False)["hash"]
        expected.append(f"block_hash={block_hash}")
    if result.split() != expected:
        raise RuntimeError(f"Expected {' '.join(expected)}, got {result}")


@dataclass
class Scenario:
    work: Path
    reader: Path
    url: str
    addresses: dict
    build: Path
    community: dict
    developer: dict
    client: dict

    def wallet(self, *args, status=0):
        return cli(self.client, self.reader, *args, status=status)


@contextmanager
def scenario():
    """One local chain, two publishers and an unchanged, isolated wallet."""
    with tempfile.TemporaryDirectory(prefix="ethotype-flow-") as directory:
        work = Path(directory)
        with wallet(work / "wallet") as reader, chain() as deployment, swarm(publishers=2) as nodes:
            lab = Scenario(work, reader, *deployment, *nodes)
            lab.client["ETH_RPC_URL"] = lab.url
            yield lab
