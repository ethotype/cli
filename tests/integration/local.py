"""Private, temporary Kubo test network. No commands use the default IPFS repo."""
from contextlib import contextmanager, ExitStack
import json
import os
from pathlib import Path
import secrets
import shutil
import subprocess
import tempfile
from threading import Lock
import time
from unittest import SkipTest

from formats import DAG, ROOT, cid, document_block, proof_row, undag, unpack

HOME = Path.home()
PATH = os.pathsep.join([os.environ["PATH"], str(HOME / ".foundry/bin"), str(HOME / ".elan/bin")])
# The command under test, and the one that wallets use. A second version shows that old and new ones work together.
ETHOTYPE = os.path.abspath(os.environ.get("ETHOTYPE") or ROOT / "target/release/ethotype")
WALLET = os.path.abspath(os.environ.get("ETHOTYPE_WALLET") or ETHOTYPE)


def run(*args, env, cwd=None, timeout=30, data=None):
    p = subprocess.run(args, env=env, cwd=cwd, input=data, capture_output=True, timeout=timeout)
    if p.returncode:
        raise RuntimeError(f"{args} failed ({p.returncode}): {p.stderr.decode(errors='replace')}")
    return p.stdout.decode().strip()


class Node(dict):
    """The environment of somebody who has a node. Everybody in a network hears of each document that one of them
    publishes, and looks for proofs in all of them. Before that nobody has a place to look."""

    # Some flows publish several projects at once.
    lock = Lock()

    def __init__(self, **settings):
        super().__init__(settings, ETHOTYPE_INDEXES="none")
        self.network, self.documents = [self], []

    def says(self, *documents):
        """From now on these are the documents of this node, by their CIDs."""
        self.documents = list(dict.fromkeys(documents))
        for node in self.network:
            node["ETHOTYPE_INDEXES"] = ",".join(key for other in self.network for key in other.documents) or "none"

    def publishes(self, document):
        """One more document."""
        with self.lock:
            self.says(*self.documents, document)


@contextmanager
def daemon(command, cwd, env, marker):
    """Wait for startup, then always stop our own process before removing files."""
    log = cwd / "daemon.log"
    with log.open("wb") as f:
        proc = subprocess.Popen(command, env=env, cwd=cwd, stdout=f, stderr=subprocess.STDOUT)
        try:
            deadline = time.monotonic() + 15
            while marker not in log.read_text():
                if proc.poll() is not None or time.monotonic() >= deadline:
                    raise RuntimeError(f"{command[0]} startup failed: {log.read_text()[-1500:]}")
                time.sleep(0.05)
            yield log
        finally:
            proc.terminate()
            try:
                proc.wait(timeout=5)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait()


@contextmanager
def node(key):
    if not shutil.which("ipfs", path=PATH):
        raise SkipTest("Kubo unavailable")  # Ends a flow with an error and skips a unit test.
    with tempfile.TemporaryDirectory(prefix="ethotype-ipfs-") as home:
        repo = Path(home) / "repo"
        # Everybody uses the Lean of this machine.
        # Nobody asks a real domain for notices about models. A flow about notices names its own sources.
        env = Node(PATH=PATH, HOME=home, IPFS_PATH=str(repo), LIBP2P_FORCE_PNET="1", LIBP2P_TCP_MUX="false",
                   ELAN_HOME=os.environ.get("ELAN_HOME", str(HOME / ".elan")),
                   XDG_DATA_HOME=os.environ.get("XDG_DATA_HOME", str(HOME / ".local/share")),
                   ETHOTYPE_NOTICES="none")
        run("ipfs", "init", "--profile=test", env=env, cwd=Path(home))
        # Fail before startup if the Kubo test profile ever stops isolating its network.
        cfg = json.loads((repo / "config").read_text())
        local = "/ip4/127.0.0.1/tcp/0"
        if (cfg["Bootstrap"] != [] or cfg["AutoConf"]["Enabled"] or
                cfg["Discovery"]["MDNS"]["Enabled"] or cfg["Routing"]["DelegatedRouters"] != [] or
                cfg["Ipns"]["DelegatedPublishers"] != [] or cfg["Addresses"]["Swarm"] != [local] or
                any(cfg["Addresses"][x] != local for x in ("Gateway", "API"))):
            raise RuntimeError("expected an isolated Kubo test profile")
        (repo / "swarm.key").write_text(key)
        with daemon(["ipfs", "daemon", "--routing=dhtserver"], Path(home), env, "Daemon is ready"):
            yield env


@contextmanager
def swarm(publishers=1):
    # Independent identities and blockstores. Only the ephemeral network secret is common.
    key = "/key/swarm/psk/1.0.0/\n/base16/\n" + secrets.token_hex(32) + "\n"
    with ExitStack() as stack:
        nodes = [stack.enter_context(node(key)) for _ in range(publishers + 1)]
        peers = [json.loads(run("ipfs", "id", env=env)) for env in nodes]
        for n, env in enumerate(nodes):
            for peer in peers[:n]:
                run("ipfs", "swarm", "connect", peer["Addresses"][0], env=env)
        for env in nodes:
            env.network = nodes
        yield tuple(nodes)


@contextmanager
def wallet(folder):
    """The wallet's own copy of the program. Nothing that others publish may change it."""
    folder.mkdir(mode=0o700)
    program = Path(shutil.copy2(WALLET, folder / "ethotype"))
    before = program.read_bytes()
    yield program
    if list(folder.iterdir()) != [program] or program.read_bytes() != before:
        raise RuntimeError("The wallet's program changed")


def put(env, data, codec="raw"):
    return run("ipfs", "block", "put", "--pin", f"--cid-codec={codec}", "--mhtype=sha2-256", env=env, data=data)


def get(env, key):
    return subprocess.check_output(["ipfs", "block", "get", key], env=env, timeout=45)


def announce(env, rule, digest, proof):
    """Let the documents of this node name this proof for the question and no other one, also if it does not belong there.
    What they copy from its head is right, so that this is no reason to refuse it."""
    def about(row):
        return row["rule"] == rule and row["contract"].hex() == digest

    documents = []
    for key in env.documents:
        lists = undag(get(env, key))
        if any(map(about, lists.get("proofs", []))):
            lists["proofs"] = [row for row in lists["proofs"] if not about(row)]
            key = put_document(env, **lists)
        documents.append(key)
    head = unpack(get(env, proof)).split(b"\n")[0].decode().split(" ")
    row = proof_row(rule, digest, proof, head[1], head[5] if head[5] != "-" else None)
    env.says(*documents, put_document(env, proofs=[row]))


def put_document(env, format=None, **lists):
    """Publish a document with these lists, as somebody would who has another program."""
    block = document_block(**lists)
    key = put(env, block, "dag-cbor")
    if key != cid(block, DAG):
        raise RuntimeError("Kubo returned an unexpected CID")
    return key


def discover(env, rule, digest):
    """All proofs that this node can find for the rule and the runtime with this SHA-256."""
    documents = [undag(get(env, key)) for key in env["ETHOTYPE_INDEXES"].split(",")]
    return [row["proof"] for document in documents for row in document.get("proofs", [])
            if row["rule"] == rule and row["contract"].hex() == digest]
