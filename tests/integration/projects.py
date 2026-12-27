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

# A node that keeps every block as a file with its CID for a name. So readers can use the folder without a network. The
# order of the blocks and the pins are in lists beside them.
IPFS = f"""#!{sys.executable} -IB
import base64, hashlib, os, pathlib, sys
if "swarm" in sys.argv:
    sys.exit()
folder = pathlib.Path(os.environ["IPFS_PATH"])

def note(name, key):
    with (folder / name).open("a") as file:
        print(key, file=file)

if sys.argv[2:4] == ["pin", "add"]:
    # The document or one of its pages, with everything that it links. If something of that is nowhere, it is pinned alone.
    assert sys.argv[4:-1] in (["--progress=false"], ["--recursive=false"]), sys.argv
    key = sys.argv[-1]
    links = (folder / key).read_bytes().split(b"\\xd8\\x2a\\x58\\x25\\x00")[1:]
    missing = [name for name in ("b" + base64.b32encode(link[:36]).decode().lower().rstrip("=") for link in links)
               if not (folder / name).exists()]
    if missing and "--recursive=false" not in sys.argv:
        sys.exit("Error: pin: block was not found locally (offline): ipld: could not find " + missing[0])
    note("pins", key)
    sys.exit()
assert sys.argv[2:4] == ["block", "put"] and sys.argv[-1] == "--mhtype=sha2-256", sys.argv
*pin, codec = sys.argv[4:-1]
assert pin in ([], ["--pin"]), sys.argv
data = sys.stdin.buffer.read()
codec = {{"raw": 0x55, "dag-cbor": 0x71}}[codec.removeprefix("--cid-codec=")]
key = "b" + base64.b32encode(bytes([1, codec, 0x12, 0x20]) + hashlib.sha256(data).digest()).decode().lower().rstrip("=")
(folder / key).write_bytes(data)
note("order", key)
if pin:
    note("pins", key)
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
        for name in ("order", "pins"):
            (folder / name).write_text("")
        programs = self.folder.parent / "programs"
        programs.mkdir(exist_ok=True)
        if not (programs / "ipfs").exists():
            (programs / "ipfs").write_text(IPFS)
            (programs / "ipfs").chmod(0o755)
        env = dict(self.env, PATH=os.pathsep.join([str(programs), self.env["PATH"]]), IPFS_PATH=str(folder))
        done = subprocess.run([ETHOTYPE, "publish", *args], cwd=self.folder, env=env, capture_output=True, text=True, timeout=600)
        assert done.returncode == status, done
        sent, pinned = ((folder / name).read_text().split() for name in ("order", "pins"))
        assert set(sent) == set(pinned), (sent, pinned)
        return done, sent

    def note(self):
        return json.loads((self.folder / ".ethotype/build.json").read_text())

    def refused(self, *reasons, command=("build",)):
        said = self.run(*command, status=2).stderr
        for reason in reasons:
            assert reason in said, f"expected {reason!r} in\n{said}"
        return said
