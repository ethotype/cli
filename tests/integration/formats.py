"""The published formats of Ethotype, written a second time from docs/format.md.

The tests compare the program with this module. It must never import or start the program.

A term is a tuple here, with the letter of its row first: ("c", "Eq", 1), ("a", function, argument, …),
("l", type, body), ("p", type, body), ("d", type, value, body), ("b", index), ("n", number), ("s", level),
("j", type name, field, structure) and in a proof ("r",).
"""
from base64 import b32decode, b32encode
from hashlib import sha256
import json
from pathlib import Path
import re
import tempfile
import zlib

ROOT = Path(__file__).resolve().parents[2]
RAW, DAG = 0x55, 0x71
# The Lean whose modules Init and Std every model rests on.
LEAN = "4.37.1"
ENCODING = "ethotype-ndjson-zlib-v1"
MAX_BLOCK, MAX_PARTS, MAX_TEXT, MAX_UPPER = 1 << 20, 16, 64 << 20, 16 << 20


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
    """Canonical DAG-CBOR for the six kinds of values that Ethotype publishes."""
    def head(major, n):
        if n < 24:
            return bytes([major << 5 | n])
        size = next(size for size in range(4) if n < 1 << (8 << size))
        return bytes([major << 5 | 24 + size]) + n.to_bytes(1 << size, "big")

    if isinstance(value, Link):
        return head(6, 42) + dag_cbor(b"\0" + binary(value))
    if isinstance(value, int):
        return head(0, value)
    if isinstance(value, bytes):
        return head(2, len(value)) + value
    if isinstance(value, str):
        return head(3, len(value.encode())) + value.encode()
    if isinstance(value, list):
        return head(4, len(value)) + b"".join(map(dag_cbor, value))
    keys = sorted(value, key=lambda key: (len(key), key))
    return head(5, len(value)) + b"".join(dag_cbor(key) + dag_cbor(value[key]) for key in keys)


def undag(data):
    """The value behind a block that `dag_cbor` wrote."""
    def item(at):
        major, size, at = data[at] >> 5, data[at] & 31, at + 1
        if size > 23:
            size, at = int.from_bytes(data[at:at + (1 << size - 24)], "big"), at + (1 << size - 24)
        if major == 0:
            return size, at
        if major == 6:
            link, at = item(at)
            return Link("b" + b32encode(link[1:]).decode().lower().rstrip("=")), at
        if major in (2, 3):
            text = data[at:at + size]
            return text if major == 2 else text.decode(), at + size
        found = []
        for _ in range(size * (major - 3)):
            value, at = item(at)
            found.append(value)
        return (found if major == 4 else dict(zip(found[::2], found[1::2]))), at

    return item(0)[0]


# Models and libraries

def cut(text):
    """The parts of the text of a model or a library, before they are compressed.

    A part takes whole lines of at most 1 MiB together. If that gives more than 16 parts it is 2 MiB, and so on
    up to 5 MiB. A longer line is a part of its own.
    """
    if not text.endswith(b"\n") or len(text) > MAX_TEXT:
        raise ValueError("Expected at most 64 MiB in whole lines")
    for step in range(1 << 20, (5 << 20) + 1, 1 << 20):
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


def text_blocks(text):
    """The blocks of the parts of a text."""
    blocks = [zlib.compress(part, 9) for part in cut(text)]
    if any(len(block) > MAX_BLOCK for block in blocks):
        raise ValueError("A part exceeds 1 MiB")
    return blocks


def model_block(blocks=(), lean=LEAN, encoding=ENCODING):
    """The list of links of a model. Without parts it is the model that is Init and Std and nothing else."""
    return dag_cbor({"lean": lean, "parts": [Link(cid(block)) for block in blocks], "encoding": encoding})


def library_block(base, blocks, encoding=ENCODING):
    """The list of links of a library: what it rests on, a model or another library, and its parts."""
    return dag_cbor({"base": Link(base), "parts": [Link(cid(block)) for block in blocks], "encoding": encoding})


class Text:
    """The text of a model or a library, in the format of lean4export, with declarations made of terms."""

    def __init__(self):
        self.rows, self.names, self.levels, self.exprs = [{"meta": {"format": {"version": "3.1.0"}}}], {"": 0}, {0: 0}, {}

    def name(self, name):
        if name not in self.names:
            before, _, last = name.rpartition(".")
            row = {"str": {"pre": self.name(before), "str": last}}
            self.names[name] = len(self.names)
            self.rows.append({"in": self.names[name], **row})
        return self.names[name]

    def level(self, level):
        if level not in self.levels:
            row = {"succ": self.level(level - 1)}
            self.levels[level] = len(self.levels)
            self.rows.append({"il": self.levels[level], **row})
        return self.levels[level]

    def expr(self, term):
        if term in self.exprs:
            return self.exprs[term]
        kind, *parts = term
        if kind == "a" and len(parts) > 2:
            return self.expr(("a", ("a", *parts[:-1]), parts[-1]))
        if kind == "a":
            row = {"app": {"fn": self.expr(parts[0]), "arg": self.expr(parts[1])}}
        elif kind in "lp":
            row = {{"l": "lam", "p": "forallE"}[kind]: {"name": self.name("x"), "type": self.expr(parts[0]),
                                                      "body": self.expr(parts[1]), "binderInfo": "default"}}
        elif kind == "d":
            row = {"letE": {"name": self.name("x"), "type": self.expr(parts[0]), "value": self.expr(parts[1]),
                            "body": self.expr(parts[2]), "nondep": False}}
        elif kind == "c":
            row = {"const": {"name": self.name(parts[0]), "us": [self.level(level) for level in parts[1:]]}}
        elif kind == "j":
            row = {"proj": {"typeName": self.name(parts[0]), "idx": parts[1], "struct": self.expr(parts[2])}}
        else:
            row = {"b": lambda i: {"bvar": i}, "n": lambda n: {"natVal": str(n)},
                   "s": lambda level: {"sort": self.level(level)}}[kind](*parts)
        self.exprs[term] = len(self.exprs)
        self.rows.append({"ie": self.exprs[term], **row})
        return self.exprs[term]

    def constant(self, name, type):
        return {"name": self.name(name), "levelParams": [], "type": self.expr(type)}

    def define(self, name, type, value):
        self.rows.append({"def": {**self.constant(name, type), "value": self.expr(value), "hints": {"regular": 1},
                                  "safety": "safe", "all": [self.name(name)]}})
        return self

    def prove(self, name, type, value):
        self.rows.append({"thm": {**self.constant(name, type), "value": self.expr(value), "all": [self.name(name)]}})
        return self

    def assume(self, name, type):
        """An axiom, which no text may have."""
        self.rows.append({"axiom": {**self.constant(name, type), "isUnsafe": False}})
        return self

    def data(self):
        return b"".join(canonical(row) + b"\n" for row in self.rows)


# Rules

def property_block(table, model=None):
    """The root of a rule. model is the block that lists the parts of its model, the one without parts by default."""
    return dag_cbor({"model": Link(cid(model or model_block(), DAG)), "predicate": Link(cid(table))})


def property_cid(table, model=None):
    return cid(property_block(table, model), DAG)


# The fields of each kind of row that are numbers of earlier rows. A row `t` is in no proof.
REFERENCES = {"a": (0, 1), "l": (0, 1), "p": (0, 1), "d": (0, 1, 2), "j": (2,), "b": (), "c": (), "n": (), "r": (), "s": ()}


class Table:
    """The rows of a table. Each row is known by its number."""
    references = REFERENCES

    def __init__(self):
        self.rows = []

    def add(self, *fields):
        self.rows.append(" ".join(map(str, fields)))
        return len(self.rows) - 1

    def term(self, term, members=()):
        """Write a term as a rule has to be written: parts before the whole, from left to right, and no row twice."""
        kind, *parts = term
        if kind == "a" and len(parts) > 2:
            return self.term(("a", ("a", *parts[:-1]), parts[-1]), members)
        if kind == "c" and parts[0] in members:
            kind, parts = "m", [members.index(parts[0])]
        fields = [self.term(part, members) if i in self.references.get(kind, ()) else part for i, part in enumerate(parts)]
        row = " ".join(map(str, [kind, *fields]))
        return self.rows.index(row) if row in self.rows else self.add(row)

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

    def proof(self, code, claim, last, test=None, library=None, premises=(), rule=None):
        """The table as a proof about this contract. The last row of a table is the proof, so another row is written again."""
        head = proof_head(code, claim, test, library, premises, rule)
        again = [] if last == len(self.rows) - 1 else [self.rows[last]]
        return "\n".join([head, *self.rows, *again]).encode() + b"\n"


def shapes(params, types):
    """The names of types that a rule brings together, each from the shape of all of them.

    Each type is (the number of its indices, its type, the types of its constructors). In these terms ("m", i) stands
    for the i-th of the types itself.
    """
    table = Table()
    lines = [" ".join(map(str, [indices, *(table.term(term) for term in (type, *ctors))])) for indices, type, ctors in types]
    text = "\n".join([f"type-v1 {params} {len(types)}", *table.rows, *lines]) + "\n"
    return ["Rule.t" + sha256(f"{text}{i}\n".encode()).hexdigest() for i in range(len(types))]


def named(term, names):
    """A term of a shape with the names of the types for ("m", i)."""
    if term[0] == "m":
        return "c", names[term[1]]
    return tuple(named(part, names) if isinstance(part, tuple) else part for part in term)


def rule_table(term, inputs=(), types=()):
    """The table of a rule. types are the rows `t` in their order: (params, [(indices, type, constructors), …]),
    written as `shapes` takes them."""
    table = Table()
    for params, group in types:
        names = shapes(params, group)
        words = [" ".join(map(str, [name.removeprefix("Rule.t"), *(table.term(named(term, names)) for term in (type, *ctors))]))
                 for name, (_, type, ctors) in zip(names, group)]
        table.add("t", params, " / ".join(words))
    table.term(term)
    return "\n".join([" ".join(["ethotype-rule-v1", *inputs]), *table.rows]).encode() + b"\n"


# Names

class NamedTable(Table):
    """The rows of a block of names. These terms have a name in front of what a variable is, or `-`. A definition is
    ("e", NAME, its term) wherever it is used."""
    references = dict(REFERENCES, l=(1, 2), p=(1, 2), d=(1, 2, 3), e=(1,))


def written_out(term):
    """The same term without names, and with each definition in its place."""
    kind, *parts = term
    if kind == "e":
        return written_out(parts[1])
    return kind, *(written_out(part) if isinstance(part, tuple) else part for part in parts[kind in "lpd":])


def nameless(types):
    """Types with names as `shapes` and `rule_table` take them."""
    return [(params, [(indices, written_out(type), [written_out(ctor) for _, ctor in ctors]) for _, indices, type, ctors in group])
            for params, group in types]


def names_block(term, types=()):
    """The names for the rule `rule_table(written_out(term), types=nameless(types))`. A type is (NAME, the number of its
    indices, its type, [(NAME, the type of the constructor), …])."""
    table = NamedTable()
    for (params, group), (_, plain) in zip(types, nameless(types)):
        shape, rows = shapes(params, plain), []
        for name, (own, _, type, ctors) in zip(shape, group):
            words = [own, name.removeprefix("Rule.t"), table.term(named(type, shape))]
            rows.append(" ".join(map(str, sum(([ctor, table.term(named(term, shape))] for ctor, term in ctors), words))))
        table.add("t", params, " / ".join(rows))
    table.term(term)
    return "\n".join(["ethotype-names-v1", *table.rows]).encode() + b"\n"


# Proofs

# In place of the rule of a proof that does not say which one it is about. A wallet refuses such a proof. The checker in
# Lean never compares the two, because the statement comes from the rule that it is given and not from this line.
NO_RULE = cid(b"no rule", DAG)


def proof_head(code, claim, test=None, library=None, premises=(), rule=None):
    """The first line of a proof. The claim is PASS or FAIL without values, and IFF or IF with values. Then test is the
    row of the evaluator. library is a CID. A premise is the contracts that it is about and the CID of its rule. rule is
    the CID of the rule that the proof is about."""
    return " ".join(["ethotype-proof-v1", claim, rule or NO_RULE, str(len(code)), sha256(code).hexdigest(), library or "-",
                     "-" if test is None else str(test),
                     *(f"{','.join(map(str, contracts))}:{key}" for contracts, key in premises)])


def proof_about(rule, data):
    """The same proof with the CID of this rule in its first line."""
    head, rows = data.split(b"\n", 1)
    words = head.split(b" ")
    return b" ".join([*words[:2], rule.encode(), *words[3:]]) + b"\n" + rows


def proof_for(folder, path, name="rule"):
    """The block in this file as a proof about the rule of a saved copy, so that a wallet does not refuse it for its
    first line alone. Returns another file."""
    try:
        data = unpack(Path(path).read_bytes())
    except (ValueError, zlib.error):
        return path
    rule = re.search(f'^{name} = "(.+)"$', (Path(folder) / "ethotype.toml").read_text(), re.M)[1]
    handle, other = tempfile.mkstemp(dir=Path(path).parent, suffix=".zlib")
    with open(handle, "wb") as file:
        file.write(zlib.compress(proof_about(rule, data), 9))
    return other


def contract_term(code):
    """What the row `r` of a proof stands for."""
    uint8, items = ("c", "UInt8"), ("a", ("c", "List.nil", 0), ("c", "UInt8"))
    for byte in reversed(code):
        item = ("a", ("c", "OfNat.ofNat", 0), uint8, ("n", byte), ("a", ("c", "UInt8.instOfNat"), ("n", byte)))
        items = ("a", ("c", "List.cons", 0), uint8, item, items)
    return "a", ("c", "ByteArray.mk"), ("a", ("c", "List.toArray", 0), uint8, items)


def statement(claim, rule, code, codes=0, values=0, test=None, premises=()):
    """What a proof proves, as a term. No other text of the tests says it.

        for all codes c1 … ck:  premise 1 → … → premise m → claim about rule(code, c1, …, ck)

    PASS is the rule and FAIL its negation. IFF and IF are about all values, with an evaluator test: the rule holds
    exactly if the test is true, or it holds if the test is true. A premise is (contracts, its rule): 0 stands for
    the contract of the proof and i for ci. All rules and the test are closed terms.
    """
    def about(rule, contracts, inside):
        """The rule for these contracts, below so many binders that are inside of those of the codes."""
        named = [contract_term(code) if i == 0 else ("b", inside + codes - i) for i in contracts]
        return "a", rule, *named

    def valued(term, inside):
        return ("a", term, *(("b", inside + values - 1 - i) for i in range(values))) if values else term

    facts = [about(term, contracts, i) for i, (contracts, term) in enumerate(premises)]
    # The arrow of IF binds a variable too, so the rule is one binder further inside there.
    below = len(facts) + values + (claim == "IF")
    body = valued(about(rule, range(codes + 1), below), int(claim == "IF"))
    true = ("a", ("c", "Eq", 1), ("c", "Bool"), valued(test, 0), ("c", "Bool.true")) if test else None
    body = {"PASS": body, "FAIL": ("a", ("c", "Not"), body), "IFF": ("a", ("c", "Iff"), body, true),
            "IF": ("p", true, body)}[claim]
    for type in reversed([("c", "ByteArray")] * codes + facts + [("c", "Nat")] * values):
        body = "p", type, body
    return body


# Documents

def proof_row(rule, contract, proof, library=None, code=None):
    """One proof in a document. contract is the SHA-256 of the code in hex. code is the CID of the block with it."""
    links = {"rule": rule, "proof": proof, "library": library, "code": code}
    return {"contract": bytes.fromhex(contract), **{name: Link(key) for name, key in links.items() if key}}


def in_order(proofs):
    return sorted(proofs, key=lambda row: (binary(row["rule"]), row["contract"], binary(row["proof"])))


def document_block(**lists):
    """The one block that a domain names. Each list has the rows as they are published. Their order comes from here, and
    an empty list is left out."""
    order = {"rules": lambda row: row["name"].encode(), "replaced": lambda row: row["old"].encode(),
             "places": lambda row: (row["chain"].encode(), row["from"], binary(row["model"]) if "model" in row else b"")}
    lists = {name: sorted(rows, key=order[name]) if name in order else rows for name, rows in lists.items() if rows}
    if "proofs" in lists:
        lists["proofs"] = in_order(lists["proofs"])
    return dag_cbor({"format": "ethotype-document-v1", **lists})


def page_block(proofs):
    """A block with older proofs, which a document links."""
    return dag_cbor({"format": "ethotype-page-v1", "proofs": in_order(proofs)})


# Roots of version 0.3 with their lists, which are still read, and files

def index_block(entries):
    """An index of proofs. entries are the CIDs of proofs by (CID of the rule, code of the contract)."""
    proofs = {}
    for (rule, code), proof in entries.items():
        proofs.setdefault(rule, {})[sha256(code).hexdigest()] = Link(proof)
    return dag_cbor({"format": "pcc-index-v1", "proofs": proofs})


def catalog_block(rules):
    """A catalog. rules are fields by the name of the rule, and one of the fields is its cid."""
    return canonical({"format": "pcc-catalog-v1", "properties": rules})


def root_block(**types):
    """The one block that a domain named in version 0.3. types are the CIDs of a catalog and of a list of notices, and a
    list of indexes of proofs, under the names rules, notices and proofs."""
    return canonical({"format": "pcc-root-v1", **types})


def save_copy(folder, name, table, blocks=(), model=None):
    """What ethotype fetch writes, so that a test can use a published rule offline. Returns its CID.

    blocks are the parts of the model of the rule, and model is another list of them than the right one.
    """
    model = model or model_block(blocks)
    key = property_cid(table, model)
    folder.mkdir()
    for file, data in {
        "ethotype.toml": f'# Saved by ethotype fetch\n[properties]\n{name} = "{key}"\n'.encode(),
        "statement.txt": b"Written by a test\n",
        "property.cbor": property_block(table, model),
        "predicate.expr": table,
        "model.cbor": model,
        "definitions.ndjson": b"".join(map(unpack, blocks)),
        **{f"part-{i:02}.zlib": block for i, block in enumerate(blocks)},
    }.items():
        (folder / file).write_bytes(data)
    return key
