"""The test vectors of docs/format.md: small blocks of every kind, and what a checker has to answer about them.

formats.py writes all of them, so nothing here comes from the program. tests/lean/test-golden keeps them in
tests/data/golden.json and asks the program every question. A second checker can do the same from that file alone:
it has the blocks by their CIDs, and the questions with the contracts, the proofs and the answers.
"""
from base64 import b64encode
from hashlib import sha256
import json
import zlib

from checker import BOOL, BYTES, NAT, PROP, c, eq, fun, headed, proof, refl, size, sized
from formats import (DAG, RAW, REFERENCES, Link, Text, binary, canonical, catalog_block, cid, dag_cbor, document_block, index_block,
                     library_block, model_block, nameless, names_block, page_block, proof_about, proof_head, proof_row,
                     property_block, property_cid, root_block, rule_table, shapes, text_blocks, undag, written_out)

# PUSH1 f4 STOP, and the same without its last byte.
THREE, TWO = bytes.fromhex("60f400"), bytes.fromhex("60f4")
CODE, R = ("b", 0), ("r",)


def b(i):
    return "b", i


def number(n):
    """A number as Lean writes one."""
    return "a", c("OfNat.ofNat", 0), NAT, ("n", n), ("a", c("instOfNatNat"), ("n", n))


def true(term):
    return eq(term, c("Bool.true"), BOOL)


def at_most(left, right):
    return "a", c("Nat.ble"), left, right


def same(left, right):
    return "a", c("Nat.beq"), left, right


def fits(left, right, equal):
    """Why `at_most(left, right)` is true for two equal numbers."""
    return "a", c("Nat.ble_eq_true_of_le"), left, right, ("a", c("Nat.le_of_eq"), left, right, equal)


class Vectors:
    def __init__(self):
        self.blocks, self.checks, self.lists = {}, {}, {}
        # What the program or its checker in Lean says about a refusal, by the name of the question. This is not in the
        # file: another checker has its own words.
        self.reasons = {}

    def block(self, data, codec=RAW):
        key = cid(data, codec)
        self.blocks[key] = data
        return key

    def listed(self, block, parts):
        """A model or a library with its parts."""
        for part in parts:
            self.block(part)
        return self.block(block, DAG)

    def rule(self, table, model=None, root=None):
        self.block(table)
        self.block(model or model_block(), DAG)
        return self.block(root or property_block(table, model), DAG)

    def ask(self, name, answers, rule, table, *premises, codes=(THREE,), places=(0,), rows=((),), because="", block=None,
            named=None):
        """One question about these contracts. The last proof is this table for this rule. A premise is a rule, a
        table and the contracts that both are about. The first line of a proof gets its rule here, or `named` in place of
        it. `block` makes a block of the last table in another way than all others."""
        assert name not in self.checks, name
        table = proof_about(named or rule, table)
        premises = [(key, proof_about(key, data), at) for key, data, at in premises]
        nodes = [(*premise, []) for premise in premises] + [(rule, table, places, list(range(len(premises))))]
        proofs = [{"rule": key, "proof": self.block(block(data) if block and data is table else zlib.compress(data, 9)),
                   "contracts": list(at), "premises": used} for key, data, at, used in nodes]
        self.checks[name] = {"contracts": [code.hex() for code in codes], "values": [list(map(str, row)) for row in rows],
                             "proofs": proofs, "answers": answers, **({"because": because} if because else {})}

    def refuse(self, name, because, reason, rule, table, *premises, **more):
        self.reasons[name] = reason
        self.ask(name, None, rule, table, *premises, because=because, **more)

    def names(self, name, rule, data, because="", reason=""):
        """Names for a rule, which show it or do not fit it."""
        self.reasons[name] = reason
        self.list("names", name, data, because)
        self.lists[name]["rule"] = rule

    def list(self, kind, name, data, because="", codec=RAW):
        self.lists[name] = {"kind": kind, "cid": self.block(data, codec), "good": not because,
                            **({"because": because} if because else {})}

    def data(self):
        return {"blocks": {key: b64encode(data).decode() for key, data in self.blocks.items()}, "checks": self.checks,
                "lists": self.lists}


def mapped(*pairs, count=None):
    """A map with these entries in this order. The values are encoded already."""
    return bytes([0xa0 + (len(pairs) if count is None else count)]) + b"".join(dag_cbor(key) + value for key, value in pairs)


def build():
    v, lean = Vectors(), model_block()

    # A rule that needs no definitions of its own, with a proof for each verdict.
    three, two = rule_table(sized(3)), rule_table(sized(2))
    rule, small = v.rule(three), v.rule(two)
    good, short = proof(refl(("n", 3)), THREE), proof(refl(("n", 2)), TWO)
    unequal = fun(eq(size(R), ("n", 3)), body=(
        "a", c("Nat.succ_ne_self"), ("n", 2), ("a", c("Eq.symm", 1), NAT, ("n", 2), ("n", 3), CODE)))
    v.ask("PASS", ["PASS"], rule, good)
    v.ask("FAIL", ["FAIL"], rule, proof(unequal, TWO, "FAIL"), codes=[TWO])
    empty = rule_table(sized(0))
    v.ask("the contract without bytes", ["PASS"], v.rule(empty), proof(refl(("n", 0)), b""), codes=[b""])

    # The same on a model with one definition.
    own = Text().define("Own.limit", NAT, ("n", 3)).data()
    model = model_block(text_blocks(own))
    v.listed(model, text_blocks(own))
    limit = rule_table(fun(BYTES, body=eq(size(CODE), c("Own.limit"))))
    v.ask("a model", ["PASS"], v.rule(limit, model), good)

    # A rule with two values, and a proof for each of the claims IFF and IF.
    names = ["wallet:reserve", "wallet:limit"]
    room = rule_table(fun(BYTES, NAT, NAT, body=true(at_most(("a", c("Nat.add"), size(b(2)), b(1)), b(0)))), names)
    valued = v.rule(room)
    total = "a", c("Nat.add"), ("n", 3), b(1)
    exact = fun(NAT, NAT, body=at_most(total, b(0)))
    whole = fun(NAT, NAT, body=("a", c("Iff.refl"), true(at_most(total, b(0)))))
    both = proof(whole, THREE, "IFF", exact)
    v.ask("IFF", ["PASS", "FAIL", "UNKNOWN"], valued, both, rows=[(5, 9), (5, 7), (5, 2**256)])
    # This one covers the values that fit exactly.
    under = "a", c("Nat.add"), ("n", 3), b(2)
    equal = "a", c("Nat.eq_of_beq_eq_true"), under, b(1), b(0)
    exactly = fun(NAT, NAT, true(same(total, b(0))), body=fits(under, b(1), equal))
    some = proof(exactly, THREE, "IF", fun(NAT, NAT, body=same(total, b(0))))
    v.ask("IF", ["PASS", "UNCOVERED", "UNCOVERED"], valued, some, rows=[(5, 8), (5, 9), (5, 7)])

    # A rule that brings a type of its own. docs/format.md shows this table.
    below = "a", c("LT.lt", 0), NAT, c("instLTNat"), b(1), number(10)
    brings = 2, [(0, fun(BYTES, NAT, body=PROP, bind="p"), [
        fun(BYTES, NAT, eq(size(b(1)), b(0)), below, body=("a", ("m", 0), b(3), b(2)), bind="p")])]
    kind, = shapes(*brings)
    typed = rule_table(fun(BYTES, body=("a", c(kind), CODE, number(3))), types=[brings])
    built = "a", c(f"{kind}.c0"), R, number(3), refl(("n", 3)), (
        "a", c("Nat.le_of_ble_eq_true"), ("n", 4), ("n", 10), refl(c("Bool.true"), BOOL))
    v.ask("a type of the rule", ["PASS"], v.rule(typed), proof(built, THREE))

    # Names for that rule: a definition, the type with its constructor and its fields, and all variables. docs/format.md
    # shows this one too.
    three_ = "e", "three", number(3)
    ctor = "p", "code", BYTES, ("p", "n", NAT, ("p", "sized", eq(size(b(1)), b(0)), (
        "p", "small", below, ("a", ("m", 0), b(3), b(2)))))
    group = 2, [("Fits", 0, ("p", "-", BYTES, ("p", "-", NAT, PROP)), [("mk", ctor)])]
    body = "a", c(kind), CODE, three_
    fits_ = lambda term=("l", "code", BYTES, body), types=(group,): names_block(term, types)  # noqa: E731
    assert rule_table(written_out(("l", "code", BYTES, body)), types=nameless([group])) == typed
    v.names("names", v.rule(typed), fits_())
    asked = "l", "code", BYTES, ("l", "reserve", NAT, ("l", "limit", NAT, (
        true(at_most(("a", c("Nat.add"), size(b(2)), b(1)), b(0))))))
    assert rule_table(written_out(asked), names) == room
    v.names("names of variables", valued, names_block(asked))

    def renamed(old, new):
        return fits_().replace(old.encode(), new.encode())

    none, there = "is no row of names", "is there already"
    for name, because, reason, data in (
            ("names for another rule", "Written out, the names give the table of the rule", "they give another rule",
             fits_(("l", "code", BYTES, ("a", c(kind), CODE, ("e", "three", number(4)))))),
            ("names without the type", "Written out, the names give the types of the rule too", "they give another rule",
             fits_(types=())),
            ("a definition that the rule does not have", "Every row is needed", "a row that nothing uses",
             fits_().replace(b"\nl code", b"\ne four 1\nl code")),
            ("a name of Init", "A name is not one of Init, Std or the model", there, renamed("e three", "e Nat.succ")),
            ("a name of a shape", "Rule.t… is the name of a shape", none, renamed("t 2 Fits", "t 2 Rule.t" + "0" * 64)),
            ("a name twice", "A name has one meaning", there, renamed("e three", "e Fits.mk")),
            ("a name that goes on after a value", "x.y is y of x, so no name is x.y if x is a value", "could be a part of three",
             names_block(("l", "code", BYTES, ("a", c(kind), CODE, ("e", "three.more", three_))), [group])),
            ("a name with another letter", "Names have letters of ASCII", none, renamed("e three", "e thr\u0435e")),
            ("a name with a character that nobody sees", "Names have letters of ASCII", none, renamed("e three", "e three\u200b")),
            ("a name that is too long", "A name has at most 128 bytes", none, renamed("e three", "e " + "x" * 129)),
            ("a variable of two parts", "A variable has a name of one part", none, renamed("l code", "l code.size")),
            ("a variable that hides a type", "No constant begins with the name of a variable", "hides another name",
             renamed("l code", "l Nat")),
            ("a variable that hides a definition", "No definition begins with the name of a variable", "hides another name",
             renamed("l code", "l three")),
            ("names of another version", "The first line is pcc-names-v1", "no block of names", renamed("names-v1", "names-v2"))):
        v.names(name, v.rule(typed), data, because, reason)

    # Two libraries for rules without definitions of their own. The lower one has the lemma for the last question.
    claim = fun(BYTES, eq(size(b(0)), ("n", 3)), bind="p", body=eq(size(b(1)), ("n", 3)))
    into = "a", c("Eq.trans", 1), NAT, size(b(3)), ("n", 2), b(2), b(1), ("a", c("Nat.eq_of_beq_eq_true"), ("n", 2), b(2), b(0))
    given = BYTES, NAT, eq(size(b(1)), ("n", 2)), true(same(("n", 2), b(1)))
    low = Text().prove("Low.sized", claim, fun(BYTES, eq(size(b(0)), ("n", 3)), body=b(0))).prove(
        "Low.fits", fun(*given, bind="p", body=true(at_most(size(b(3)), b(2)))), fun(*given, body=fits(size(b(3)), b(2), into))).data()
    top = Text().prove("Top.sized", claim, c("Low.sized")).data()
    lower = library_block(cid(lean, DAG), text_blocks(low))
    lowest = v.listed(lower, text_blocks(low))
    highest = v.listed(library_block(lowest, text_blocks(top)), text_blocks(top))
    lemma = "a", c("Top.sized"), R, refl(("n", 3))
    v.ask("two libraries", ["PASS"], rule, proof(lemma, THREE, library=highest))

    # Premises: about the same contract, and about the one that the rule reads beside it.
    pair = rule_table(fun(BYTES, body=("a", c("And"), eq(size(CODE), ("n", 3)), c("True"))))
    from_three = [((0,), rule)]
    known = fun(("a", sized(3), R), body=("a", c("And.intro"), eq(size(R), ("n", 3)), c("True"), b(0), c("True.intro")))
    joined = v.rule(pair)
    v.ask("a premise", ["PASS"], joined, proof(known, THREE, premises=from_three), (rule, good, (0,)))
    higher = proof(lemma, THREE, library=highest)
    v.ask("a premise that uses a library", ["PASS"], joined, proof(known, THREE, premises=from_three), (rule, higher, (0,)))
    beside = rule_table(fun(BYTES, BYTES, body=eq(size(b(0)), ("n", 2))), ["code:1"])
    reads = v.rule(beside)
    v.ask("a premise about a code input", ["PASS"], reads, proof(
        fun(BYTES, ("a", sized(2), b(0)), body=b(0)), THREE, premises=[((1,), small)]), (small, short, (1,)), codes=[THREE, TWO], places=(0, 1))
    # Everything at once: a code input, a value, a premise, a library and the claim IF.
    all_inputs = v.rule(rule_table(fun(BYTES, BYTES, NAT, body=true(at_most(size(b(1)), b(0)))), ["code:1", "wallet:limit"]))
    fitting = fun(BYTES, ("a", sized(2), b(0)), NAT, true(same(("n", 2), b(0))), body=("a", c("Low.fits"), b(3), b(1), b(2), b(0)))
    everything = proof(fitting, THREE, "IF", fun(NAT, body=same(("n", 2), b(0))), lowest, [((1,), small)])
    v.ask("everything at once", ["PASS", "UNCOVERED"], all_inputs, everything, (small, short, (1,)), codes=[THREE, TWO],
          places=(0, 1), rows=[(2,), (3,)])

    # From here on nothing may have an answer. First the block of a rule.
    links = {"model": Link(cid(lean, DAG)), "predicate": Link(cid(three))}
    root = property_block(three)
    model_part, table_part = (dag_cbor(key) + dag_cbor(links[key]) for key in ("model", "predicate"))
    for name, because, bad in (
            ("a root with its keys in the other order", "The keys are in the order model, predicate", b"\xa2" + table_part + model_part),
            ("a root with a byte more", "Nothing follows the block", root + b"\0"),
            ("a root with a third key", "A root has two keys", dag_cbor({**links, "note": "x"})),
            ("a root that links its table as DAG-CBOR", "The table is a raw block",
             dag_cbor({**links, "predicate": Link(cid(three, DAG))}))):
        v.refuse(name, because, "Invalid property", v.rule(three, root=bad), good)

    # The table of a rule.
    rows = three.decode().split("\n")[1:-1]

    def table(header="pcc-rule-v1", body=rows, end="\n"):
        return ("\n".join([header, *body]) + end).encode()

    assert table() == three
    # The same rows, each one place later, below a row that is not needed.
    moved = []
    for kind_, *fields in (row.split(" ") for row in rows):
        moved.append(" ".join([kind_, *(str(int(field) + 1) if i in REFERENCES[kind_] else field for i, field in enumerate(fields))]))
    no_table, one = "invalid rule table", "This is not the one table of this rule"
    header = "Invalid predicate header"
    for name, because, reason, bad in (
            ("a rule of another format", "The first word is pcc-rule-v1", header, table("pcc-rule-v2")),
            ("a space after the first line", "Words have one space between them", "", table("pcc-rule-v1 ")),
            ("a value before a code input", "Code inputs come first", "", table("pcc-rule-v1 wallet:a code:1")),
            ("an input twice", "All inputs are different", "Duplicate input", table("pcc-rule-v1 address address")),
            ("a slot with a leading zero", "A number has one spelling", "", table("pcc-rule-v1 storage:01")),
            ("an unknown source", "There are five sources", "", table("pcc-rule-v1 balance")),
            ("a table without its last line end", "Every line has an end", "", table(end="")),
            ("a table with an empty line", "Every line is a row", no_table, table(body=[*rows, ""])),
            ("a row that uses a later one", "A row uses earlier rows only", no_table, table(body=[*rows[:-1], f"l 0 {len(rows)}"])),
            ("an unknown row", "There are eleven kinds of rows", no_table, table(body=[*rows, "x 0"])),
            ("the contract in a rule", "Only a proof has the row r", no_table, table(body=[*rows, "r"])),
            ("a row twice", "A row is written once", one, table(body=[rows[0], *moved])),
            ("a row that nothing uses", "Only needed rows are written", one, table(body=["c True", *moved])),
            ("a rule with an unknown name", "A rule names what its model, Init and Std declare", "neither its model nor Init and Std",
             rule_table(fun(BYTES, body=c("Own.True")))),
            ("a rule with a name of Lean outside of Init and Std", "A rule names what its model, Init and Std declare",
             "neither its model nor Init and Std", rule_table(fun(BYTES, body=eq(c("Lean.maxRecDepth"), c("Lean.maxRecDepth"))))),
            ("a rule with a value that its first line lacks", "The type follows from the inputs", "kernel rejected rule",
             rule_table(fun(BYTES, NAT, body=c("True")))),
            ("a rule that is no statement", "A rule ends in Prop", "kernel rejected rule", rule_table(fun(BYTES, body=NAT)))):
        v.refuse(name, because, reason, v.rule(bad), good)
    row = next(row for row in typed.decode().split("\n") if row.startswith("t "))
    for name, because, reason, bad in (
            ("a type under the hash of another shape", "The name is the hash of the shape", "is not the name of its shape",
             typed.replace(kind.encode(), kind[:-1].encode() + b"0").replace(kind[6:].encode(), kind[6:-1].encode() + b"0")),
            ("a type that the rule does not bring", "The row t declares it", "it does not bring the type",
             typed.replace(row.encode() + b"\n", b"c True\n")),
            ("a type that the rule does not use", "Every type is used", "and it does not use it",
             rule_table(sized(3), types=[brings]))):
        v.refuse(name, because, reason, v.rule(bad), good)

    # Models. The rule is the one about Own.limit each time.
    def modelled(name, because, reason, block, parts=()):
        v.listed(block, parts)
        v.refuse(name, because, reason, v.rule(limit, block), good)

    whole_part = text_blocks(own)
    keys = [dag_cbor("lean") + dag_cbor("4.37.1"), dag_cbor("parts") + dag_cbor([Link(cid(part)) for part in whole_part]),
            dag_cbor("encoding") + dag_cbor("pcc-ndjson-zlib-v1")]
    assert b"\xa3" + b"".join(keys) == model
    modelled("a model with its keys in another order", "The keys are in the order lean, parts, encoding", "Unknown kind of Lean definitions",
             b"\xa3" + keys[2] + keys[0] + keys[1])
    modelled("a model for another Lean", "Another Lean has another Init and Std", "need Lean 4.36.0", model_block(whole_part, "4.36.0"))
    modelled("a model in another encoding", "There is one encoding", "Unknown kind of Lean definitions",
             model_block(whole_part, encoding="pcc-ndjson-zlib-v2"))
    first = own.index(b"\n") + 1
    pieces = [zlib.compress(own[:first], 9), zlib.compress(own[first:], 9)]
    modelled("a model that is cut elsewhere", "A text has one way to be cut", "not cut into their parts", model_block(pieces), pieces)
    for name, because, reason, part in (
            ("a part with two streams", "A part is one zlib stream", "Invalid or oversized", whole_part[0] + whole_part[0]),
            ("a part that is no stream", "A part is one zlib stream", "Invalid or oversized", own),
            ("a text without its last line end", "A text has whole lines", "whole lines", zlib.compress(own[:-1], 9))):
        modelled(name, because, reason, model_block([part]), [part])
    constant = Text().define("Own.limit", NAT, ("n", 3))
    for name, because, reason, text in (
            ("a model with an axiom", "No text has an axiom", "is a new axiom", constant.assume("Own.cheat", c("False"))),
            ("a model with a name of Init", "A layer declares only new names", "is declared below this layer already",
             Text().define("Own.limit", NAT, ("n", 3)).define("id", NAT, ("n", 3))),
            ("a model with a name twice", "A layer declares only new names", "is declared twice",
             Text().define("Own.limit", NAT, ("n", 3)).define("Own.limit", NAT, ("n", 4))),
            ("a model with a name of the checker", "No text has a name that begins with _pcc", "is a name of the checker",
             Text().define("Own.limit", NAT, ("n", 3)).define("_pcc.proof", NAT, ("n", 3))),
            ("a model with a wrong definition", "The kernel checks every declaration", "the kernel rejected Own.limit",
             Text().define("Own.limit", NAT, c("Bool.true")))):
        parts = text_blocks(text.data())
        modelled(name, because, reason, model_block(parts), parts)
    parts = text_blocks(Text().data())
    v.listed(model_block(parts), parts)
    v.refuse("a model that declares nothing", "Init and Std alone are the model without parts", "nothing is declared",
             v.rule(three, model_block(parts)), good)

    # Proofs, each one for the rule about three bytes.
    digest = sha256(THREE).hexdigest()
    head = proof_head(THREE, "PASS", rule=rule)
    assert head == f"pcc-proof-v1 PASS {rule} 3 {digest} - -"
    stream, wrong = "not valid for this contract and rule", "invalid proof header"
    for name, because, reason, line in (
            ("a proof of another format", "The first word is pcc-proof-v1", wrong, head.replace("-v1", "-v2")),
            ("a proof with an unknown claim", "There are four claims", wrong, head.replace("PASS", "LINK")),
            ("a proof about another size", "The size is the one of the contract", wrong, head.replace(" 3 ", " 2 ")),
            ("a proof about other bytes", "The digest is the one of the contract", wrong, proof_head(bytes(3), "PASS")),
            ("a proof with a space at the end", "Words have one space between them", "invalid premise reference", head + " "),
            ("a proof without its last field", "The first line has six fields", wrong, head[:-2]),
            ("a proof with an evaluator for no value", "PASS has no evaluator", "unexpected evaluator", head[:-1] + "0"),
            ("a proof with a library that is no CID", "The library is a CID of a DAG-CBOR block", "which this check does not have",
             head[:-3] + f"{cid(b'x')} -"),
            ("IF for a rule without values", "IFF and IF are for rules with values", "The claim IF is for a rule with values",
             proof_head(THREE, "IF", 0)),
            ("a proof with a premise that is not proved", "Every premise has a proof", "wrong number of premises",
             proof_head(THREE, "PASS", premises=from_three)),
            ("a proof under the other claim", "The kernel compares the proof with the statement", "kernel rejected proof",
             proof_head(THREE, "FAIL"))):
        v.refuse(name, because, reason, rule, headed(good, line))
    v.refuse("a proof that is not compressed", "A proof is one zlib stream", stream, rule, good, block=lambda data: data)
    v.refuse("a proof with something after it", "A proof is one zlib stream", stream, rule, good, block=lambda data: zlib.compress(data, 9) + b"\0")
    other = "This proof is about the rule "
    v.refuse("a proof of another rule", "The first line names the rule of the question", other, rule, good, named=small)
    # The theorem would hold for this rule too, because its own rule has the same table and more inputs.
    v.refuse("a proof with something else in place of its rule", "The first line names the rule of the question", wrong, rule, good,
             named="-")
    v.refuse("a proof by sorryAx", "The audit allows three axioms", "forbidden axiom sorryAx", rule,
             proof(("a", c("sorryAx", 0), eq(size(R), ("n", 3)), c("Bool.false")), THREE))
    v.refuse("a proof with a type", "A proof has no row t", "invalid proof table", v.rule(typed), headed(typed, head))
    line = both.split(b"\n")[0].decode()
    for name, because, reason, data in (
            ("PASS for a rule with values", "PASS and FAIL are for rules without values", "The claim PASS is for a rule without values",
             headed(both, head)),
            ("IFF without an evaluator", "IFF and IF have an evaluator", "invalid evaluator", headed(both, proof_head(THREE, "IFF"))),
            ("an evaluator with a leading zero", "A number has one spelling", "invalid evaluator",
             headed(both, " ".join([*line.split(" ")[:-1], "0" + line.split(" ")[-1]]))),
            ("an evaluator that is no row", "The evaluator is a row of the proof", "invalid evaluator", headed(both, proof_head(THREE, "IFF", 999))),
            ("a proof for some values under IFF", "The kernel compares the proof with the statement", "kernel rejected proof",
             headed(some, some.split(b"\n")[0].decode().replace(" IF ", " IFF ")))):
        v.refuse(name, because, reason, valued, data, rows=[(5, 9)])

    # Libraries.
    v.refuse("a lemma of a library that the proof does not name", "A proof uses its own library only", "The proof uses Top.sized, which is not in", rule,
             proof(lemma, THREE))
    v.refuse("a lemma of the library above", "A proof uses its own library only", "The proof uses Top.sized, which is not in", rule,
             proof(lemma, THREE, library=lowest))
    v.refuse("a library for another model", "The lowest library rests on the model of the rule", "a model that is not the model of this rule",
             v.rule(limit, model), proof(refl(("n", 3)), THREE, library=lowest))
    v.refuse("a model in place of a library", "A proof names a library", "names the model of its rule where it should name a library", rule,
             proof(refl(("n", 3)), THREE, library=cid(lean, DAG)))
    stated = "a", c("Bad.sized"), R
    for name, because, reason, text in (
            ("a library with an unproved lemma", "The audit allows three axioms", "forbidden axiom sorryAx",
             Text().prove("Bad.sized", fun(BYTES, bind="p", body=eq(size(b(0)), ("n", 3))),
                          fun(BYTES, body=("a", c("sorryAx", 0), eq(size(b(0)), ("n", 3)), c("Bool.false"))))),
            ("a library with an axiom", "No text has an axiom", "is a new axiom",
             Text().assume("Bad.sized", fun(BYTES, bind="p", body=eq(size(b(0)), ("n", 3))))),
            ("a library with a name of Init", "A layer declares only new names", "is declared below this layer already",
             Text().prove("Bad.sized", eq(("n", 3), ("n", 3)), refl(("n", 3))).define("id", NAT, ("n", 3)))):
        parts = text_blocks(text.data())
        key = v.listed(library_block(cid(lean, DAG), parts), parts)
        v.refuse(name, because, reason, rule, proof(stated, THREE, library=key))

    # Premises. Here the proofs are there, and they do not fit together.
    linked = proof(known, THREE, premises=from_three)
    no_fact = "a premise needs a proof with the claim PASS"
    v.refuse("a premise that is refuted", "The proof of a premise has the claim PASS", no_fact, joined,
             proof(known, TWO, premises=from_three), (rule, proof(unequal, TWO, "FAIL"), (0,)), codes=[TWO])
    v.refuse("a premise with values", "A premise is a rule without values", no_fact, joined,
             proof(c("True.intro"), THREE, premises=[((0,), valued)]), (valued, both, (0,)))
    other = proof(fun(BYTES, ("a", sized(2), b(0)), body=b(0)), THREE, premises=[((0,), small)])
    v.refuse("a premise about another contract", "A premise is proved for the contract that the proof names",
             "premise subject mismatch", reads, other, (small, short, (1,)), codes=[THREE, TWO], places=(0, 1))
    v.refuse("a proof that nothing uses", "Every proof but the last one is a premise", "unreachable graph node", rule, good,
             (small, short, (1,)), codes=[THREE, TWO], places=(0, 1))
    v.checks["a proof that nothing uses"]["proofs"][-1]["premises"] = []

    parts = text_blocks(Text().prove("Side.sized", claim, fun(BYTES, eq(size(b(0)), ("n", 3)), body=b(0))).data())
    side = v.listed(library_block(cid(lean, DAG), parts), parts)
    v.refuse("two libraries side by side", "All libraries of a check are on one chain", "neither rests on the other", joined,
             proof(known, THREE, library=side, premises=from_three), (rule, higher, (0,)))

    # Lists of links. Only an index in its one spelling leads to a proof.
    found = {(proof["rule"], THREE): proof["proof"] for proof in v.checks["a premise"]["proofs"]}
    found[rule, TWO] = v.checks["FAIL"]["proofs"][-1]["proof"]
    index = index_block(found)
    v.list("index", "an index", index, codec=DAG)

    def indexed(*rules, format="pcc-index-v1", more=()):
        return mapped(("format", dag_cbor(format)), ("proofs", mapped(*rules)), *more)

    digests, (low, high) = sorted(sha256(code).hexdigest() for code in (THREE, TWO)), sorted((rule, joined))
    entries = undag(index)["proofs"]
    link = {key: [(digest, dag_cbor(target)) for digest, target in sorted(proofs.items())] for key, proofs in entries.items()}
    good_rules = [(key, mapped(*link[key])) for key in (low, high)]
    assert index == indexed(*good_rules) and [digest for digest, _ in link[rule]] == digests
    (digest_, first), = link[joined]
    v.list("index", "an index without a proof", index_block({}), "No rule and no contract is in it", DAG)
    for name, because, data in (
            ("an index in another order", "The rules are sorted", indexed(*reversed(good_rules))),
            ("an index with contracts in another order", "The contracts of a rule are sorted",
             indexed(*((key, mapped(*reversed(link[key]))) for key in (low, high)))),
            ("an index with a rule twice", "A rule is there once", indexed(*good_rules, good_rules[1])),
            ("an index with a rule without a proof", "A rule in an index has a proof",
             indexed(*((key, value if key == joined else mapped()) for key, value in good_rules))),
            ("an index of another format", "The format is pcc-index-v1", indexed(*good_rules, format="pcc-index-v2")),
            ("an index with a third key", "An index has two keys", indexed(*good_rules, more=[("proofs2", dag_cbor("x"))])),
            ("an index with a wrong count", "The head has the number of keys", index.replace(mapped(*good_rules), mapped(*good_rules, count=3))),
            ("an index with a digest in capitals", "A digest has small letters",
             indexed(*((key, mapped((digest_.upper(), first))) for key in (low, high)))),
            ("an index with a rule that is a raw block", "The CID of a rule is one of DAG-CBOR",
             indexed((cid(three), mapped((digest_, first))), *good_rules)),
            ("an index that links DAG-CBOR", "An index links raw blocks",
             indexed(*((key, mapped(*((digest, dag_cbor(Link(rule))) for digest, _ in link[key]))) for key in (low, high)))),
            ("an index with a byte more", "Nothing follows the block", index + b"\0")):
        v.list("index", name, data, because, DAG)

    entry = {"three-bytes": {"cid": rule, "summary": "Has the contract three bytes?"},
             "room": {"cid": valued, "names": v.lists["names of variables"]["cid"]}}
    v.list("catalog", "a catalog", catalog_block(entry))
    plain = {"format": "pcc-catalog-v1", "properties": entry}
    for name, because, data in (
            ("a catalog with spaces", "There is one spelling", json.dumps(plain, sort_keys=True).encode()),
            ("a catalog in another order", "Keys are sorted", json.dumps(dict(reversed(plain.items())), separators=(",", ":")).encode()),
            ("a catalog without a rule", "A catalog has a rule", catalog_block({})),
            ("a catalog that is only names", "The first key is format", canonical({"three-bytes": rule})),
            ("a catalog with an unknown field", "A rule has at most five fields", catalog_block({"three-bytes": {"cid": rule, "note": "x"}})),
            ("a catalog with names that are no raw block", "The CID of names is one of a raw block",
             catalog_block({"three-bytes": {"cid": rule, "names": rule}})),
            ("a catalog with indexes of proofs", "A root names the indexes, and a catalog has two keys",
             canonical({**plain, "indexes": [cid(index, DAG)]})),
            ("a catalog with a capital in a name", "Names have small letters, digits and hyphens", catalog_block({"Three": {"cid": rule}})),
            ("a catalog with a rule that is a raw block", "The CID of a rule is one of DAG-CBOR", catalog_block({"three-bytes": {"cid": cid(three)}}))):
        v.list("catalog", name, data, because)

    said = {cid(lean, DAG): [{"kind": "wrong", "reason": "A test."}]}
    v.list("notices", "a list of notices", canonical({"format": "pcc-notices-v1", "models": said}))
    v.list("notices", "a list of notices without its models", canonical({"format": "pcc-notices-v1"}), "models is there, also if it is empty")
    v.list("notices", "a list of notices with spaces", json.dumps({"format": "pcc-notices-v1", "models": said}).encode(), "There is one spelling")

    rules, notices, proofs = (v.lists[name]["cid"] for name in ("a catalog", "a list of notices", "an index"))
    # A publisher can have several indexes.
    second = v.block(index_block({(rule, TWO): found[rule, TWO]}), DAG)
    whole = {"rules": rules, "notices": notices, "proofs": [proofs, second]}
    v.list("root", "a root", root_block(**whole))
    for name, types in {
            "a root with rules alone": {"rules": rules}, "a root with notices alone": {"notices": notices},
            "a root with proofs alone": {"proofs": [proofs]},
            "a root with a type of a later version": {"rules": rules, "attestations": {"chain": 1, "schemas": ["x"]}}}.items():
        v.list("root", name, root_block(**types))
    plain = {"format": "pcc-root-v1", **whole}
    room = 4097 - len(root_block(rules=rules, later=""))
    for name, because, data in (
            ("a root with spaces", "There is one spelling", json.dumps(plain, sort_keys=True).encode()),
            ("a root in another order", "Keys are sorted", json.dumps(plain, separators=(",", ":")).encode()),
            ("a root of another format", "The format is pcc-root-v1", canonical({**plain, "format": "pcc-root-v2"})),
            ("a root without a format", "The first question is what a block is", canonical(whole)),
            ("a root with nothing", "A root has rules, notices or proofs", root_block()),
            ("a root with a later type alone", "A root has rules, notices or proofs", root_block(attestations="x")),
            ("a root with rules that are a rule", "The CID of a catalog is one of a raw block", root_block(rules=rule)),
            ("a root with notices that are null", "A type that is not there has no key", root_block(rules=rules, notices=None)),
            ("a root with an empty list of proofs", "A type that is not there has no key", root_block(rules=rules, proofs=[])),
            ("a root with five indexes", "A root names at most four indexes", root_block(proofs=[proofs] * 5)),
            ("a root with a domain as an index", "An index has a CID", root_block(proofs=["example.org"])),
            ("a root with an IPNS name as an index", "An index has a CID",
             root_block(**{**whole, "proofs": [proofs, f"k51{'a' * 59}"]})),
            ("a root with a capital in a type", "Types have small letters, digits and hyphens", root_block(rules=rules, Later=1)),
            ("a root with a fraction", "Numbers have one spelling, so they are whole", root_block(rules=rules, later=1.5)),
            ("a root with 4,097 bytes", "A root has at most 4,096 bytes", root_block(rules=rules, later="x" * room)),
            ("a root that is a catalog", "A domain names a root and no catalog", catalog_block(entry))):
        v.list("root", name, data, because)
    assert v.lists["a root that is a catalog"]["cid"] == rules
    documents(v, found, {"three-bytes": rule, "room": valued}, v.lists["names of variables"]["cid"])
    return v


def documents(v, found, rules, names):
    """The one block of a publisher, and the pages with its older proofs. found are proofs by rule and contract."""
    lean, three = Link(cid(model_block(), DAG)), Link(rules["three-bytes"])

    def example(question, old):
        """A document with the one rule and the one proof of a question."""
        proof, = v.checks[question]["proofs"]
        return document_block(
            rules=[{"name": "three-bytes", "rule": Link(proof["rule"]), "model": lean, "summary": "Has the contract three bytes?"}],
            replaced=[{"old": old, "by": Link(proof["rule"]), "kind": "outdated", "reason": "An example."}],
            places=[{"chain": "eip155:1", "from": 1767747671, "fork": "0x07c9462e", "model": lean},
                    {"chain": "eip155:1", "from": 1800974423, "fork": "0xb58019c7"}],
            proofs=[proof_row(proof["rule"], sha256(THREE).hexdigest(), proof["proof"], code=v.block(THREE))])

    # docs/format.md shows this one.
    v.list("document", "a document", example("PASS", rules["room"]), codec=DAG)
    # Whoever reads a list does not check the rules in it, so there can be one that Lean refuses.
    v.list("document", "a document with a rule that Lean refuses", example("the contract in a rule", rules["three-bytes"]), codec=DAG)

    # This one has every key, and leads to a verdict.
    proofs = [proof_row(rule, sha256(code).hexdigest(), proof, "FAIL" if code == TWO else "PASS", code=v.block(code))
              for (rule, code), proof in found.items()]
    older = page_block(proofs)
    v.list("page", "a page", older, codec=DAG)
    whole = {
        "rules": [{"name": "room", "rule": Link(rules["room"]), "model": lean, "names": Link(names), "details": "The sum counts.",
                   "fail": "The limit is too low."},
                  {"name": "three-bytes", "rule": three, "model": lean, "summary": "Has the contract three bytes?"}],
        "replaced": [{"old": rules["room"], "kind": "outdated", "reason": "An example."},
                     {"old": "lean:4.0.0", "kind": "wrong", "reason": "Another example."}],
        "places": [{"chain": "eip155:1", "from": 0, "model": lean}, {"chain": "eip155:1", "from": 1800974423, "reason": "A new fork."}],
        "proofs": proofs, "older": [Link(v.block(page_block(proofs[:1]), DAG))], "indexers": ["https://index.example.org:8443"],
        "blocks": [v.blocks[three]]}
    v.list("document", "a document with every key", document_block(**whole), codec=DAG)
    for name, lists in {
            "a document with nothing": {}, "a document with rules alone": {"rules": whole["rules"]},
            "a document with its proofs on a page": {"older": [Link(cid(older, DAG))]},
            "a document with keys of a later version": {**whole, "later": [1, three, {"a": b"b"}],
                                                        "proofs": [{**proof, "later": "x"} for proof in proofs]}}.items():
        v.list("document", name, document_block(**lists), codec=DAG)

    # Each of these has one mistake. The writer of the tests puts rows in order, so here they are written as they are.
    ordered = undag(document_block(**whole))

    def changed(**lists):
        return dag_cbor({**ordered, **lists})

    def first(rows, /, **fields):
        """The first row of a list with other fields, or without those that are None."""
        row, *rest = ordered[rows]
        return {rows: [{key: value for key, value in {**row, **fields}.items() if value is not None}, *rest]}

    good, (rule_row, *_), (proof, *_) = dag_cbor(ordered), ordered["rules"], ordered["proofs"]
    others = [{**proof, "proof": Link(key)} for key in sorted(map(cid, map(bytes, range(1, 6))), key=binary)]
    pairs = [(key, dag_cbor(ordered[key])) for key in sorted(ordered, key=lambda key: (len(key), key))]
    assert good == document_block(**whole) == mapped(*pairs) == changed()
    for name, because, data in (
            ("a document of another format", "The format is pcc-root-v2", changed(format="pcc-root-v3")),
            ("a document without a format", "The first question is what a block is", dag_cbor(whole)),
            ("a document with its keys in another order", "Shorter keys come first", mapped(*reversed(pairs))),
            ("a document with a key twice", "A key is there once", mapped(*pairs, pairs[-1])),
            ("a document with a long number", "A number takes as few bytes as possible",
             good.replace(b"dfrom\0", b"dfrom\x18\0")),
            ("a document with a byte more", "Nothing follows the block", good + b"\0"),
            ("a document with an empty list", "An empty list is left out", changed(indexers=[])),
            ("a document with rules in another order", "The rules are sorted by name", changed(rules=ordered["rules"][::-1])),
            ("a document with a rule twice", "A name is there once", changed(rules=[rule_row, *ordered["rules"]])),
            ("a document with a rule without its model", "A row has the model of its rule", changed(**first("rules", model=None))),
            ("a document with a rule that is a raw block", "The CID of a rule is one of DAG-CBOR",
             changed(**first("rules", rule=Link(names)))),
            ("a document with a rule as text", "What is needed is linked", changed(**first("rules", rule=str(rule_row["rule"])))),
            ("a document with a capital in a name", "Names have small letters, digits and hyphens", changed(**first("rules", name="Room"))),
            ("a document with two lines in a summary", "A text is one line", changed(**first("rules", summary="A\nB"))),
            ("a document with a replaced rule without a reason", "Every replacement has a reason", changed(**first("replaced", reason=None))),
            ("a document that replaces no ID", "What is replaced is a CID, or a program and its version", changed(**first("replaced", old="room"))),
            ("a document with a place without a time", "A place has a time from which it counts", changed(**first("places", **{"from": None}))),
            ("a document with a chain in its own words", "A chain is named as in CAIP-2", changed(**first("places", chain="mainnet"))),
            ("a document with proofs in another order", "The proofs are sorted by rule, contract and proof",
             changed(proofs=ordered["proofs"][::-1])),
            ("a document with five proofs for one question", "One question has at most four proofs in a block",
             document_block(**{**whole, "proofs": [*others, *ordered["proofs"][1:]]})),
            ("a document with an unknown claim", "A claim is PASS, FAIL, IFF or IF", changed(**first("proofs", claim="MAYBE"))),
            ("a document with a short digest", "A SHA-256 has 32 bytes", changed(**first("proofs", contract=proof["contract"][:31]))),
            ("a document with the code of another contract", "The CID of the code has the hash of the contract",
             changed(**first("proofs", code=Link(cid(b"\0"))))),
            ("a document with an indexer without HTTPS", "An indexer has an HTTPS address", changed(indexers=["http://index.example.org"])),
            ("a document with an indexer with a path", "An address has no path", changed(indexers=["https://index.example.org/"])),
            ("a document with 17 pages", "A document links at most 16 pages",
             changed(older=[Link(cid(bytes([i]), DAG)) for i in range(17)])),
            ("a document with an empty block", "None of the blocks is empty", changed(blocks=[b""]))):
        assert data != good, name
        v.list("document", name, data, because, DAG)
    page = undag(older)
    for name, because, data in (
            ("a page of another format", "The format is pcc-page-v1", dag_cbor({**page, "format": "pcc-page-v2"})),
            ("a page with proofs in another order", "The proofs are sorted by rule, contract and proof",
             dag_cbor({**page, "proofs": page["proofs"][::-1]})),
            ("a page with a byte more", "Nothing follows the block", older + b"\0")):
        v.list("page", name, data, because, DAG)
