"""Models, libraries, rules and proofs from Lean sources, for suites that change them afterwards.

`ethotype build` writes them, like for every author. A suite gets the blocks of the project as the texts and tables
behind them.
"""
import json
import zlib

from formats import undag


class Built:
    """The blocks of a project after `ethotype build`."""

    def __init__(self, folder):
        self.folder = folder

    @property
    def note(self):
        return json.loads((self.folder / ".ethotype/build.json").read_text())

    def path(self, key):
        return self.folder / ".ethotype/blocks" / key

    def block(self, key):
        return self.path(key).read_bytes()

    def text(self, key):
        """The text of a model or a library."""
        return b"".join(zlib.decompress(self.block(part)) for part in undag(self.block(key))["parts"])

    @property
    def model(self):
        return self.text(self.note["model"])

    @property
    def library(self):
        return self.text(self.note["library"])

    def rule(self, label):
        """The table of a rule."""
        return self.block(undag(self.block(self.note["properties"][label]))["predicate"])

    def file(self, label, contract):
        """The file with the block of a proof."""
        found, = [proof["proof"] for proof in self.note["proofs"] if (proof["rule"], proof["contract"]) == (label, contract)]
        return self.path(found)

    def proof(self, label, contract):
        """The table of a proof."""
        return zlib.decompress(self.file(label, contract).read_bytes())

    def above(self, proof):
        """The text of the library that a proof names."""
        return self.text(proof.split(b"\n")[0].decode().split(" ")[4])


def build(run, folder, sources, model=None, library=None, rules=(), contracts=(), status=(0,)):
    """Build a project of these files. sources are Lean texts by the names of their modules, and model and library are
    lists of such names. A rule is the name of its file, or that name with its inputs. A contract is its bytes in hex
    and the names of the files about it. A model, a library or a rule that is there already can be its CID."""
    folder.mkdir()
    # No project is without a rule.
    sources, rules = {**sources, "Any": "def Any (code : ByteArray) : Prop := True\n"}, {**dict(rules), "any": "Any"}
    lines = [f"model = {json.dumps(model)}"] if model else []
    lines += [] if library is None else [f"library = {json.dumps(library)}"]
    lines.append("[properties]")
    for label, rule in rules.items():
        name, *inputs = [rule] if isinstance(rule, str) else rule
        lines.append(f'{label} = "{name}"' if name.startswith("bafy") else
                     f'{label} = {{ file = "{name}.lean", inputs = {json.dumps(inputs)} }}')
    for name, (code, *files) in dict(contracts).items():
        (folder / f"{name}.hex").write_text(code)
        lines += [f"[contracts.{name}]", f'code = "{name}.hex"', f"proofs = {json.dumps([f'{file}.lean' for file in files])}"]
    (folder / "ethotype.toml").write_text("\n".join(lines) + "\n")
    for name, text in sources.items():
        (folder / f"{name}.lean").write_text(text)
    done = run("build", cwd=folder, status=status)
    return Built(folder) if status == (0,) else done
