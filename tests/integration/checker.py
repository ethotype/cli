"""Ask the checker about rules and proofs that formats.py writes. Several suites in tests/lean use this."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from itertools import count
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from formats import ROOT, Table
from sources import build

ETHOTYPE = os.path.abspath(os.environ.get("ETHOTYPE") or ROOT / "target/release/ethotype")
VERDICTS = ("PASS", "FAIL")


def c(name, *levels):
    return "c", name, *levels


BYTES, NAT, BOOL, PROP = c("ByteArray"), c("Nat"), c("Bool"), ("s", 0)


def eq(left, right, type=NAT):
    return "a", c("Eq", 1), type, left, right


def refl(term, type=NAT):
    return "a", c("Eq.refl", 1), type, term


def size(code):
    return "a", c("ByteArray.size"), code


def fun(*types, body, bind="l"):
    """A function of these types, or with bind="p" what holds for all of them."""
    for type in reversed(types):
        body = bind, type, body
    return body


def sized(n):
    """The rule that the contract has n bytes."""
    return fun(BYTES, body=eq(size(("b", 0)), ("n", n)))


def proof(term, code, claim="PASS", test=None, library=None, premises=(), last=None, rule=None):
    """A proof that is this term, with an evaluator if test is one. last is a row number in place of the term. rule is
    the CID of its rule, which only a wallet compares."""
    table = Table()
    row = None if test is None else table.term(test)
    return table.proof(code, claim, table.term(term) if last is None else last, row, library, premises, rule)


def headed(data, line):
    """A table with another first line."""
    return line.encode() + data[data.index(b"\n"):]


class Desk:
    """A folder with everything that one suite writes."""

    def __init__(self, work, workers=3):
        self.work, self.number, self.workers = Path(work), count(), workers
        self.env = dict(os.environ, XDG_CACHE_HOME=str(self.work / "cache"), ETHOTYPE_NOTICES="none")

    def file(self, data):
        path = self.work / f"{next(self.number)}.data"
        path.write_bytes(data.encode() if isinstance(data, str) else data)
        return path

    def run(self, *args, cwd=None, status=None):
        done = subprocess.run([ETHOTYPE, *args], cwd=cwd or self.work, env=self.env, capture_output=True, text=True,
                              timeout=600)
        assert status is None or done.returncode == status, (args, done.returncode, done.stdout[-500:], done.stderr[-1500:])
        return done

    def build(self, name, *project, status=0, **parts):
        """What ethotype build makes of a project in a new folder with this name, see sources.py."""
        def run(*args, cwd, status):
            return self.run(*args, cwd=cwd, status=status[0])
        return build(run, self.work / name, *project, status=(status,), **parts)

    def tool(self, words, model=None, libraries=()):
        layers = [] if model is None else ["--model", self.file(model)]
        for library in libraries:
            layers += ["--library", self.file(library)]
        return self.run("lean-check", *layers, *words)

    def verify(self, rule, code, proof, *values, model=None, libraries=()):
        """The verdict about one proof, or why there is none."""
        words = ["verify", self.file(rule), self.file(code.hex()), self.file(proof), *map(str, values)]
        done = self.tool(words, model, libraries)
        assert (done.returncode, done.stdout) in ((0, "PASS\n"), (1, "FAIL\n"), (2, "")), done
        return done.stdout.strip() or done.stderr

    def inspect(self, rule, *name, model=None):
        """How the checker shows a rule, or why it does not."""
        done = self.tool(["inspect", self.file(rule), *name], model)
        assert (done.returncode == 0) != (done.stdout == ""), done
        return done.stdout or done.stderr

    def graph(self, codes, nodes, rows=((),), model=None, libraries=(), graph=None, values=None):
        """The answers for all rows, or why there are none. A node is a rule, a proof, its contracts by their places
        in codes, and the earlier nodes that are its premises."""
        folder = self.work / f"{next(self.number)}.check"
        folder.mkdir()
        for i, code in enumerate(codes):
            (folder / f"c{i}.hex").write_text(code.hex())
            (folder / f"c{i}.digest").write_text(sha256(code).hexdigest())
        lines = []
        for i, (rule, data, contracts, premises) in enumerate(nodes):
            (folder / f"n{i}.expr").write_bytes(rule)
            (folder / f"n{i}.proof").write_bytes(data)
            lines.append(f"{','.join(map(str, contracts))} {','.join(map(str, premises)) or '-'}\n")
        (folder / "graph").write_text("".join(lines) if graph is None else graph)
        (folder / "values").write_text("".join(" ".join(map(str, row)) + "\n" for row in rows) if values is None else values)
        done = self.tool(["check", folder], model, libraries)
        if not done.stdout:
            assert done.returncode == 2, done
            return done.stderr
        answers = done.stdout.split()
        status = 1 if "FAIL" in answers else 0 if set(answers) == {"PASS"} else 2
        assert (done.returncode, len(answers)) == (status, len(rows)), done
        return answers

    def expect(self, cases):
        """Ask everything at once. A case is what it shows, its answer and the question. The answer is a verdict, the
        answers of a graph or a part of the reason why there is none. An empty text stands for any reason."""
        with ThreadPoolExecutor(self.workers) as pool:
            jobs = [(name, wanted, pool.submit(question)) for name, wanted, question in cases]
            wrong = []
            for name, wanted, job in jobs:
                found = job.result()
                exact = wanted in VERDICTS or not isinstance(wanted, str) or not isinstance(found, str) or found in VERDICTS
                if found != wanted if exact else wanted not in found:
                    wrong.append((name, wanted, found if not isinstance(found, str) else found[-400:]))
        for name, wanted, found in wrong:
            print(f"{name}\n  expected {wanted}\n  got      {found}", file=sys.stderr)
        assert not wrong, f"{len(wrong)} of {len(jobs)} answers are wrong"
        return len(jobs)


def main(suite):
    """Run a suite in a folder of its own."""
    with tempfile.TemporaryDirectory(prefix="ethotype-suite-") as directory:
        print(suite(Desk(Path(directory).resolve())))
