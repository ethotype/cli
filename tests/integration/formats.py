"""The published formats of Ethotype, written a second time.

The tests compare the program with this module. It must never import or start the program.
"""
from base64 import b32decode, b32encode
from hashlib import sha256
import json
from pathlib import Path
import re
import zlib

ROOT = Path(__file__).resolve().parents[2]
RAW, DAG, PB = 0x55, 0x71, 0x70
# The Lean definitions that come with the program, as compressed blocks in decompression order.
MODELS = {"Bytecode": {"model": "bytecode/model.zlib"},
          "ExitModel": {"model": "exit/model.zlib", "tail": "exit/tail.zlib"}}
# A model in several parts: the Lean whose Init and Std it leaves out, and its limits.
LEAN = "4.37.1"
MAX_BLOCK, MAX_PARTS, MAX_LARGE = 1 << 20, 16, 96 << 20


class Link(str):
    """A CID inside a DAG-CBOR block."""


def cid(data, codec=RAW):
    return "b" + b32encode(bytes([1, codec, 0x12, 32]) + sha256(data).digest()).decode().lower().rstrip("=")


def binary(key):
    return b32decode(key[1:].upper() + "=" * (-len(key[1:]) % 8))


def valid(key, codec=RAW):
    return re.fullmatch("b[a-z2-7]{58}", key) is not None and binary(key)[:4] == bytes([1, codec, 0x12, 32])


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode("ascii")


def unpack(block):
    stream = zlib.decompressobj()
    data = stream.decompress(block)
    if not stream.eof or stream.unused_data:
        raise ValueError("Expected exactly one zlib stream")
    return data


def dag_cbor(value):
    """Canonical DAG-CBOR for the four kinds of values that Ethotype publishes."""
    def head(major, n):
        size = 0 if n < 24 else 1 if n < 1 << 8 else 2
        return bytes([major << 5 | (n if not size else 23 + size)]) + n.to_bytes(2, "big")[2 - size:]

    if isinstance(value, Link):
        data = b"\0" + binary(value)
        return head(6, 42) + head(2, len(data)) + data
    if isinstance(value, str):
        return head(3, len(value.encode())) + value.encode()
    if isinstance(value, list):
        return head(4, len(value)) + b"".join(map(dag_cbor, value))
    keys = sorted(value, key=lambda key: (len(key), key))
    return head(5, len(value)) + b"".join(dag_cbor(key) + dag_cbor(value[key]) for key in keys)


def model_of(table):
    """The installed model for a predicate table."""
    return "ExitModel" if re.search(rb"^[cj] Exit\.", table, re.M) else "Bytecode"


def model_blocks(name):
    return {part: (ROOT / "lean" / file).read_bytes() for part, file in MODELS[name].items()}


def model_block(name):
    links = {part: Link(cid(block)) for part, block in model_blocks(name).items()}
    return dag_cbor({**links, "encoding": "pcc-ndjson-zlib-v0"})


def model_cid(name):
    return cid(model_block(name), DAG)


def cut(text):
    """The parts of the export of a model, before they are compressed.

    A part takes whole lines of at most 1 MiB together. If that gives more than 16 parts it is 2 MiB, and so on
    up to 6 MiB. A longer line is a part of its own.
    """
    if not text.endswith(b"\n") or len(text) > MAX_LARGE:
        raise ValueError("Expected at most 96 MiB in whole lines")
    for step in range(1 << 20, (6 << 20) + 1, 1 << 20):
        parts, start, end = [], 0, 0
        while end < len(text):
            line = text.index(b"\n", end) + 1
            if end > start and line - start > step:
                parts.append(text[start:end])
                start = end
            end = line
        parts.append(text[start:end])
        if len(parts) <= MAX_PARTS:
            return parts
    raise ValueError("More than 16 parts")


def large_blocks(text):
    """The blocks of a model in several parts."""
    blocks = [zlib.compress(part, 9) for part in cut(text)]
    if any(len(block) > MAX_BLOCK for block in blocks):
        raise ValueError("A part exceeds 1 MiB")
    return blocks


def large_model_block(blocks, lean=LEAN):
    return dag_cbor({"lean": lean, "parts": [Link(cid(block)) for block in blocks], "encoding": "pcc-ndjson-zlib-v1"})


def library_block(base, blocks, encoding="pcc-ndjson-zlib-v1"):
    """The list of links of a library: what it rests on, a model in several parts or another library, and its parts.

    A library is cut and compressed like such a model, see large_blocks. A proof-v3 names the CID of this block.
    """
    return dag_cbor({"base": Link(base), "parts": [Link(cid(block)) for block in blocks], "encoding": encoding})


def property_block(table, model=None):
    """model is the block that lists the definitions of a rule with a model of its own."""
    model = cid(model, DAG) if model else model_cid(model_of(table))
    return dag_cbor({"model": Link(model), "predicate": Link(cid(table))})


def property_cid(table, model=None):
    return cid(property_block(table, model), DAG)


def lookup_key(prop, digest):
    """Where a proof index lists the proof of this property for the runtime with this SHA-256."""
    return cid(b"pcc\0" + prop.encode() + bytes.fromhex(digest))


def guard(prop, code, proof, inputs, program):
    """What ethotype prepare writes. program is the code that Lean extracted from the proof."""
    return canonical({"format": "pcc-guard-v1", "property": prop, "runtime_sha256": sha256(code).hexdigest(),
                      "proof": cid(proof), "inputs": inputs, "program": program}) + b"\n"


def save_copy(folder, name, table, blocks=None, model=None):
    """What ethotype fetch writes, so that a test can use a published rule offline. Returns its CID.

    blocks are the parts of a model in several parts, and model is the block that lists them.
    """
    model = model or blocks and large_model_block(blocks)
    key = property_cid(table, model)
    folder.mkdir()
    parts = {f"part-{i:02}.zlib": block for i, block in enumerate(blocks or ())}
    for file, data in {
        "ethotype.toml": f'# Saved by ethotype fetch\n[properties]\n{name} = "{key}"\n'.encode(),
        "statement.txt": b"Written by a test\n",
        "property.cbor": property_block(table, model),
        "predicate.expr": table,
        "definitions.ndjson": b"".join(map(unpack, blocks or model_blocks(model_of(table)).values())),
        **parts,
        **({"model.cbor": model} if model else {}),
    }.items():
        (folder / file).write_bytes(data)
    return key


# The fields of each kind of row that are numbers of earlier rows. A row `t` is in no proof.
REFERENCES = {"a": (0, 1), "l": (0, 1), "p": (0, 1), "d": (0, 1, 2), "j": (2,), "b": (), "c": (), "n": (), "r": (), "s": ()}


class Table:
    """The rows of a proof, written by hand. Each row is known by its number."""

    def __init__(self):
        self.rows = []

    def add(self, *fields):
        self.rows.append(" ".join(map(str, fields)))
        return len(self.rows) - 1

    def paste(self, table):
        """Add all rows of a rule or a proof. Returns what to add to a row number of that table."""
        start = len(self.rows)
        for row in table.decode().split("\n")[1:-1]:
            kind, *fields = row.split(" ")
            self.add(kind, *(int(field) + start if i in REFERENCES[kind] else field for i, field in enumerate(fields)))
        return start

    def apply(self, term, *args):
        for arg in args:
            term = self.add("a", term, arg)
        return term

    def inputs(self, count, above=0):
        """The inputs as a term sees them that is below this many further binders. The last input is the nearest."""
        return [self.add("b", i + above) for i in reversed(range(count))]

    def proof(self, code, sign, last, test=None, library=None):
        """The table as a proof of this contract. Its proof is the row last, which is written once more at the end."""
        return "\n".join([proof_head(code, sign, test, library), *self.rows, self.rows[last]]).encode() + b"\n"


def proof_head(code, sign, test=None, library=None):
    """The first line of a proof. The sign is PASS or FAIL without inputs, and EVAL or IF with inputs. Then test is
    the row of the evaluator. A proof-v3 names a library after the contract."""
    return " ".join(["proof-v3" if library else "proof-v2", sign, str(len(code)), sha256(code).hexdigest(),
                     *([library] if library else []), *([] if test is None else [str(test)])])


def claim(table, sign, rule, test, count):
    """Add what a proof with an evaluator proves for all inputs, and return its row.

    EVAL: the rule holds exactly if the test is true. IF: if the test is true, the rule holds. rule is the row of the
    rule applied to the contract, and test that of the evaluator. The arrow of the second claim binds a variable
    too, so the inputs of the rule are one binder further away there.
    """
    nat = table.add("c", "Nat")
    true = table.apply(table.add("c", "Eq", 1), table.add("c", "Bool"), table.apply(test, *table.inputs(count)),
                       table.add("c", "Bool.true"))
    if sign == "EVAL":
        body = table.apply(table.add("c", "Iff"), table.apply(rule, *table.inputs(count)), true)
    else:
        body = table.add("p", true, table.apply(rule, *table.inputs(count, above=1)))
    for _ in range(count):
        body = table.add("p", nat, body)
    return body
