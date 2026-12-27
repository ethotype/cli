"""An author's project in a folder of its own, and a node that keeps what it publishes. Several suites use this."""
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
ETHOTYPE = os.path.abspath(os.environ.get("ETHOTYPE") or ROOT / "target/release/ethotype")
# A stranger has no network. Whoever asks for a block that is not there fails at once.
NOWHERE = dict(HTTPS_PROXY="http://127.0.0.1:9", https_proxy="http://127.0.0.1:9", ALL_PROXY="http://127.0.0.1:9")

# A node that keeps every block as a file with its CID for a name. So readers can use the folder without a network.
IPFS = f"""#!{sys.executable} -IB
import base64, hashlib, os, pathlib, sys
if "swarm" in sys.argv:
    sys.exit()
assert sys.argv[2:5] == ["block", "put", "--pin"] and sys.argv[6] == "--mhtype=sha2-256", sys.argv
data = sys.stdin.buffer.read()
codec = {{"raw": 0x55, "dag-cbor": 0x71}}[sys.argv[5].removeprefix("--cid-codec=")]
key = "b" + base64.b32encode(bytes([1, codec, 0x12, 0x20]) + hashlib.sha256(data).digest()).decode().lower().rstrip("=")
folder = pathlib.Path(os.environ["IPFS_PATH"])
(folder / key).write_bytes(data)
with (folder / "order").open("a") as order:
    print(key, file=order)
print(key)
"""


class Project:
    """A folder with these files, and a home that nobody else has."""

    def __init__(self, folder, files, home, **settings):
        home.mkdir(mode=0o700, exist_ok=True)
        # The checker and what it keeps are in the home itself. Lean stays where it is installed.
        lean = {"ELAN_HOME": str(Path.home() / ".elan"), "XDG_DATA_HOME": str(Path.home() / ".local/share")}
        lean = {name: os.environ.get(name, place) for name, place in lean.items()}
        self.folder = Path(folder)
        self.env = dict(os.environ, HOME=str(home), XDG_CACHE_HOME=str(home / "cache"), ETHOTYPE_NOTICES="none", **lean, **settings)
        self.env.pop("IPFS_PATH", None)
        self.folder.mkdir()
        self.write(files)

    def write(self, files):
        for name, text in files.items():
            path = self.folder / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text.lstrip("\n"))

    def run(self, *args, status=0):
        done = subprocess.run([ETHOTYPE, *args], cwd=self.folder, env=self.env, capture_output=True, text=True, timeout=900)
        assert done.returncode == status, (args, done.returncode, done.stdout[-500:], done.stderr[-3000:])
        return done

    def publish(self, folder, *args, status=0):
        """Publish on a node that has this folder. Returns the output, and the CIDs in the order in which they came."""
        folder.mkdir(exist_ok=True)
        (folder / "order").write_text("")
        programs = self.folder.parent / "programs"
        programs.mkdir(exist_ok=True)
        if not (programs / "ipfs").exists():
            (programs / "ipfs").write_text(IPFS)
            (programs / "ipfs").chmod(0o755)
        env = dict(self.env, PATH=os.pathsep.join([str(programs), self.env["PATH"]]), IPFS_PATH=str(folder))
        done = subprocess.run([ETHOTYPE, "publish", *args], cwd=self.folder, env=env, capture_output=True, text=True, timeout=600)
        assert done.returncode == status, done
        return done, (folder / "order").read_text().split()

    def note(self):
        return json.loads((self.folder / ".ethotype/build.json").read_text())

    def refused(self, *reasons, command=("build",)):
        said = self.run(*command, status=2).stderr
        for reason in reasons:
            assert reason in said, f"expected {reason!r} in\n{said}"
        return said
