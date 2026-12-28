"""Private test of notices about rules and models. The answers of DNS and ENS are fixtures. IPFS, EVM and Lean are real.

A domain publishes a rule, and later says in the same document which chain its model describes and until when. A wallet
that checks a contract by that rule reads the document of the domain and the one of ethotype.eth, which here is a fixture
like every other name. The model of the rule says what Ethereum does, so one of them has to say that it describes the
chain of the contract. A notice turns a verdict into UNKNOWN from the time that it names, the wallet keeps a copy of each
document for a day, and nobody who answers without a signature can add a notice or take one away. Whoever publishes rules
for the domain after that keeps its notices, and publishes nothing if he cannot read them.
"""
import json
from pathlib import Path
import shutil
import subprocess
import time

from chain import rpc
from e2e import prove_exits, publish_rule
from flow import PUBLISHER, cli, expect_proof, runtime_digest, scenario
from formats import undag
from local import get
from names import Names, record
from services import DOWN, SILENT, answer, ethereum, named

DOMAIN, DEFAULT = "example.org", "ethotype.eth"
DAY = 86400
# 2100-01-01T00:00:00Z
FAR = 4102444800


def place(chain, start, model=None, reason=None):
    """One row of a file that says which model describes a chain from this time on. Without a model nobody knows one."""
    rows = {"model": model, "reason": reason}
    return (f'[[places]]\nchain = "eip155:{chain}"\nfrom = {start}\n'
            + "".join(f'{name} = "{value}"\n' for name, value in rows.items() if value))


def replaced(old, kind, reason=None):
    return f'[[replaced]]\nold = "{old}"\nkind = "{kind}"\n' + (f'reason = "{reason}"\n' if reason else "")


class Lab:
    def __init__(self, lab, records, heard, url):
        """records and heard are those of the Ethereum service at this URL, which knows the default."""
        self.lab, self.names = lab, Names(lab.work, lab.community, lab.developer, lab.client)
        self.records, self.heard = records, heard
        for env in (lab.community, lab.developer, lab.client):
            env["ENS_RPC_URL"] = url
        # The wallet reads notices the way every user does: from the domain of the rule and the default.
        del lab.client["ETHOTYPE_NOTICES"]
        self.copies = Path(lab.client["HOME"]) / ".cache/ethotype/notices"

    def answer(self, name, text=None):
        """Let a name say this, or be unreachable. The words are those of the resolver. ENS has no signatures."""
        if name != DEFAULT:
            return self.names.answer(name, text)
        words = {None: DOWN, "silent": SILENT, "": answer(b"")}
        self.records[name] = words[text] if text in words else named(text.split()[1])

    def asked(self):
        """The records that DNS and ENS were asked for since the last call."""
        names = self.names.asked() + [name for name in self.heard if name != "eth_chainId"]
        self.heard.clear()
        return names

    def wallet(self, *args, status=0, cwd=None, **settings):
        """Run the wallet. Returns stdout and stderr."""
        env = dict(self.lab.client, **settings)
        done = subprocess.run([self.lab.reader, *args], env=env, cwd=cwd or env["HOME"], capture_output=True, text=True,
                              timeout=180)
        if done.returncode != status:
            raise RuntimeError(f"ethotype {args} returned {done.returncode}, expected {status}: {done.stdout}{done.stderr}")
        return done.stdout.strip(), done.stderr

    def later(self, seconds):
        """Let the copies of the lists on the wallet's machine be as old as if this time had passed."""
        for path in self.copies.glob("*.json"):
            copy = json.loads(path.read_text())
            for field in ("asked", "read"):
                if copy.get(field) is not None:
                    copy[field] -= seconds
            path.write_text(json.dumps(copy))

    def publish(self, text, domain=DOMAIN, *options, status=0):
        """Publish what a file says, for a domain or for None. Returns the CID of the new document and stderr."""
        file = Path(self.lab.community["HOME"]) / "notices.toml"
        file.write_text(text)
        done = subprocess.run([PUBLISHER, "publish", "catalog", file.name, *(["--domain", domain] if domain else []), *options],
                              env=self.lab.community, cwd=file.parent, capture_output=True, text=True, timeout=60)
        if done.returncode != status:
            raise RuntimeError(f"publish catalog returned {done.returncode}: {done.stderr}")
        return done.stdout.strip(), done.stderr

    def document(self, key):
        return undag(get(self.lab.community, key))


def unread(err):
    return [line for line in err.splitlines() if "could not be read" in line]


def run_flow():
    records, heard = {}, []
    with scenario() as flow, ethereum(records, note=heard.append) as url:
        if "--accept-model" not in cli(flow.client, flow.reader, "help", "check"):
            print("SKIPPED The wallet of this run is a version without notices.")
            return
        lab = Lab(flow, records, heard, url)
        addr, runtime = flow.addresses["DelayedExit"], flow.build / "DelayedExit.hex"
        lab.answer(DOMAIN, "")
        prop, first = publish_rule(flow.community, "48", domain=DOMAIN)
        lab.answer(DOMAIN, f"signed {first}")
        ref = f"{DOMAIN}/exit"
        proof = prove_exits(flow.developer, ref, flow.build, ["DelayedExit"])["DelayedExit"]
        digest = runtime_digest(runtime)

        shown, _ = lab.wallet("show", ref, ETHOTYPE_NOTICES="none")
        model = next(line.split()[1] for line in shown.splitlines() if line.startswith("Definitions"))
        chain = int(rpc(flow.url, "eth_chainId"), 16)

        def passes(out):
            expect_proof(out, "PASS", rpc(flow.url, "eth_blockNumber"), proof, digest, url=flow.url)

        def alone():
            """A check for which nobody says that the model describes this chain. Returns stderr."""
            out, _ = lab.wallet("check", ref, addr, status=2)
            assert "because nobody says that the model of this rule describes this chain now. " in out, out
            assert f"No list says that the model describes eip155:{chain}. To let the verdict count anyway, add" in out, out
            out, err = lab.wallet("check", ref, addr, "--accept-model", model)
            verdict, accepted = out.rsplit(" ", 1)
            passes(verdict)
            assert accepted == f"accepted_model={model}" and "so the verdict stands" in err, (out, err)
            return err

        # The document of the domain says nothing about chains. Nobody answers for the other one. The check says in one
        # line that a document is missing, and withholds its verdict, because nobody knows the chain.
        lab.asked()
        started = time.monotonic()
        out, err = lab.wallet("check", ref, addr, status=2)
        assert "because nobody says that the model of this rule describes this chain now. " in out, out
        assert len(unread(err)) == 1 and "There is no earlier copy" in err, err
        assert f"The document of {DEFAULT} could not be read." in err, err
        # One lookup is for the rule, and its document has the notices too. Where nobody answers, the wallet may ask again.
        asked = lab.asked()
        assert set(asked) == {record(DOMAIN), DEFAULT} and asked.count(record(DOMAIN)) == 1, asked
        print(f"A check without any place took {time.monotonic() - started:.1f}s and said so.")
        # A lookup that failed is not tried again for an hour, so the next check does not wait for it.
        err = alone()
        assert len(unread(err)) == 1 and "is tried again after an hour" in err, err
        assert set(lab.asked()) == {record(DOMAIN)}
        # A file is of no chain, so nobody has to know one.
        assert lab.wallet("check", ref, str(runtime))[0].startswith("PASS source=runtime ")

        # The default always has a document with places. Nothing else is an answer there.
        for said, why in (("", "always has one"), (f"signed {first}", "always has some")):
            lab.answer(DEFAULT, said)
            lab.later(3600)
            _, err = lab.wallet("check", ref, addr, status=2)
            assert len(unread(err)) == 1 and f"but {DEFAULT} {why}. There is no earlier copy" in err, err
        # One that knows another chain is an answer, but it does not know this one.
        lab.answer(DEFAULT, "")
        none, err = lab.publish(place(chain + 2, 0, model), DEFAULT)
        assert "\nA new document:\n" in err and set(lab.document(none)) == {"format", "places"}, err
        assert f"\nValue:  ipfs://{none}\n" in err, err
        lab.answer(DEFAULT, f"signed {none}")
        lab.asked()
        lab.later(3600)
        _, err = lab.wallet("check", ref, addr, status=2)
        assert not unread(err), err
        asked = sorted(lab.asked())
        assert asked == [record(DOMAIN), DEFAULT], asked
        assert not unread(alone())
        # From here on the default says that the model describes this chain, and that does for every publisher.
        base, err = lab.publish(place(chain, 0, model, "A test.") + place(chain, FAR), DEFAULT)
        assert f"Compared with {none}:\n" in err and f"  eip155:{chain + 2} from 1970-01-01T00:00:00Z on: no longer said\n" in err, err
        lab.answer(DEFAULT, f"signed {base}")
        lab.later(DAY)
        out, err = lab.wallet("check", ref, addr)
        passes(out)
        known = f"{DEFAULT}: The model describes eip155:{chain} only before 2100-01-01T00:00:00Z. A test."
        assert [line for line in err.splitlines() if "otice" in line] == [
            f"Notice from {known} It does not speak against this check."], err

        # The domain says that its model describes this chain only before a time that is still to come.
        head = int(rpc(flow.url, "eth_getBlockByNumber", "latest", False)["timestamp"], 16)
        until = head + 100_000
        covers = place(chain, 0, model) + place(chain, until, reason="The next fork changes the EVM.")
        # What it says about another chain with a time long ago has nothing to do with this one.
        elsewhere = place(chain + 1, 0, model) + place(chain + 1, 1, reason="Another chain.")
        # Nothing goes out if the present document cannot be read, whatever the publisher says about it.
        for said, reason in ((None, "No validated DNS response"), (f"unsigned {first}", "is not signed and may be forged")):
            lab.answer(DOMAIN, said)
            for options in ((), ("--first",)):
                out, err = lab.publish(covers, DOMAIN, *options, status=2)
                assert not out and "Nothing was published" in err and reason in err and "dnslink=" not in err, err
        # A record that names a rule has no warnings to lose. The publisher still has to say that this is meant.
        lab.answer(DOMAIN, f"signed {prop}")
        out, err = lab.publish(covers, DOMAIN, status=2)
        assert not out and "names no document that this version can read. Begin with --first" in err and "dnslink=" not in err, err
        out, err = lab.publish(covers, DOMAIN, "--first")
        assert "A new document:\n" in err and "rules" not in lab.document(out), err
        lab.answer(DOMAIN, f"signed {first}")
        assert f"has a document already, {first}" in lab.publish(covers, DOMAIN, "--first", status=2)[1]
        key, err = lab.publish(covers + elsewhere)
        date = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(until))
        assert f'{record(DOMAIN)} IN TXT "dnslink=/ipfs/{key}"' in err.splitlines(), err
        assert f"Compared with {first}:\n" in err and f"  From {date} on, the list does not name {model} for eip155:{chain}.\n" in err, err
        before, after = lab.document(first), lab.document(key)
        assert after.pop("places") and after == before, (before, after)
        lab.answer(DOMAIN, f"signed {key}")
        about = f"{DOMAIN}: The model describes eip155:{chain} only before {date}. The next fork changes the EVM."
        ended = f"{DOMAIN}: The model does not describe eip155:{chain} as it is since {date}. The next fork changes the EVM."
        # A saved rule needs no document. The wallet asked less than a day ago, so it does not ask again for one, and does
        # not know the notice yet. Whoever names the domain reads the document, and it counts at once and from then on.
        choice = Path(lab.lab.client["HOME"]) / "choice"
        choice.mkdir()
        (choice / "ethotype.toml").write_text(f'[properties]\nexit = {{ cid = "{prop}", source = "{DOMAIN}" }}\n')
        lab.asked()
        for name, known_now, wanted in (("exit", False, []), (ref, True, [record(DOMAIN)]), ("exit", True, [])):
            out, err = lab.wallet("check", name, addr, cwd=choice)
            passes(out)
            assert (f"Notice from {about} It does not speak against this check." in err.splitlines()) == known_now, (name, err)
            assert known_now or f"Notice from {DOMAIN}" not in err, err
            asked = lab.asked()
            assert asked == wanted, (name, asked)
        # After a day the wallet asks both again.
        for name in ("exit", ref):
            lab.later(DAY)
            passes(lab.wallet("check", name, addr, cwd=choice)[0])
            asked = sorted(lab.asked())
            assert asked == [record(DOMAIN), DEFAULT], asked
        shown, _ = lab.wallet("show", ref)
        assert f"Definitions  {model}\nNotice       {about}\nNotice       {DOMAIN}: " in shown, shown

        # One second before that time the verdict stands. At that time it is withheld.
        rpc(flow.url, "evm_setNextBlockTimestamp", hex(until - 1))
        rpc(flow.url, "evm_mine")
        passes(lab.wallet("check", ref, addr)[0])
        rpc(flow.url, "evm_setNextBlockTimestamp", hex(until))
        rpc(flow.url, "evm_mine")
        out, err = lab.wallet("check", ref, addr, status=2)
        block = rpc(flow.url, "eth_blockNumber")
        reason = (f"Lean accepted a proof, but its verdict does not count, because a notice speaks against the model "
                  f"of this rule. {ended} This block has the time {date}. To let the verdict count anyway, add "
                  f"--accept-model {model}")
        assert out == f"UNKNOWN block={block} {reason}", out
        # The default still knows the chain, and does not overrule the domain. A notice about another chain is not shown.
        assert f"Notice from {known} It does not speak against this check." in err and "Another chain." not in err, err
        answer = json.loads(lab.wallet("check", ref, addr, "--json", status=2)[0])
        assert answer["verdict"] == "UNKNOWN" and answer["reason"] == reason and answer["model"] == model, answer
        assert [(notice["source"], notice["chain"], notice["applies"]) for notice in answer["notices"]] == [
            (DOMAIN, f"eip155:{chain}", True), (DEFAULT, f"eip155:{chain}", False)], answer
        assert "proof" not in answer and answer["block"] == block, answer
        out, _ = lab.wallet("check", DOMAIN, addr, status=2)
        assert out == f"exit UNKNOWN block={block} {reason} property={prop}", out

        # Who accepts the model by its exact CID has the verdict back, and the line says so.
        out, err = lab.wallet("check", ref, addr, "--accept-model", model)
        verdict, accepted = out.rsplit(" ", 1)
        passes(verdict)
        assert accepted == f"accepted_model={model}" and "so the verdict stands" in err, out
        lab.wallet("check", ref, addr, "--accept-model", prop, status=2)
        lab.wallet("check", ref, addr, "--accept-model", "all", status=64)
        # The notice is the domain's. A rule that is named by its CID has only what the default says. A fixed document
        # has what it says itself, and never hears of a later notice.
        passes(lab.wallet("check", prop, addr)[0])
        passes(lab.wallet("check", first, addr)[0].removeprefix("exit ").removesuffix(f" property={prop}"))
        out, _ = lab.wallet("check", f"{key}/exit", addr, status=2)
        assert out == f"UNKNOWN block={block} {reason.replace(DOMAIN, key)}", out
        # A document that names only another chain does not know this one, whatever the time is.
        other, _ = lab.publish(elsewhere, None)
        out, _ = lab.wallet("check", prop, addr, status=2, ETHOTYPE_NOTICES=other)
        assert f" No list says that the model describes eip155:{chain}. To let" in out, out
        passes(lab.wallet("check", prop, addr, "--accept-model", model, ETHOTYPE_NOTICES=other)[0].rsplit(" ", 1)[0])
        # The user can say it for a chain of his own, in the file of the directory from which he checks.
        own = Path(lab.lab.client["HOME"]) / "own"
        own.mkdir()
        (own / "ethotype.toml").write_text(place(chain, 0, model))
        for setting in (other, "none"):
            out, err = lab.wallet("check", prop, addr, cwd=own, ETHOTYPE_NOTICES=setting)
            passes(out)
            assert f"Notice from ethotype.toml: The model describes eip155:{chain}. " in err, err
        # Whoever publishes other rules for the domain keeps its notices.
        new, changed = publish_rule(flow.community, "0", domain=DOMAIN)
        now, before = lab.document(changed), lab.document(key)
        assert new != prop and now["places"] == before["places"] and now["rules"] != before["rules"]
        # Its name leads to another rule now, so the document leads from the old rule to the new one.
        row, = now["replaced"]
        assert (row["old"], row["by"], row["kind"]) == (prop, new, "outdated"), row
        shown, _ = lab.wallet("show", f"{changed}/exit")
        assert f"Notice       {changed}: The model describes eip155:{chain} only before {date}." in shown, shown
        # A project keeps the notices of the domain for the rule that it took from there, also with a contract and a
        # rule of its own.
        project = Path(lab.lab.client["HOME"]) / "project"
        project.mkdir()
        lab.wallet("init", ref, cwd=project)
        (project / "Mine.lean").write_text("def Mine (code : ByteArray) : Prop := code.size < 512\n")
        shutil.copy(runtime, project / "token.hex")
        saved = (project / "ethotype.toml").read_text()
        assert f'source = "{DOMAIN}"' in saved, saved
        (project / "ethotype.toml").write_text(f'{saved}mine = "Mine.lean"\n[contracts.token]\ncode = "token.hex"\n')
        lab.wallet("build", cwd=project)
        out, _ = lab.wallet("check", "exit", addr, status=2, cwd=project)
        assert out == f"UNKNOWN block={block} {reason}", out
        out, _ = lab.wallet("check", "--local", addr, status=2, cwd=project)
        assert f"exit UNKNOWN block={block} {reason} property={prop}" in out.splitlines(), out
        assert f"Notice       {about}" in lab.wallet("show", "exit", cwd=project)[0]
        # The setting replaces both sources: nobody, or a document by its CID from IPFS without any name.
        lab.asked()
        out, err = lab.wallet("check", ref, addr, ETHOTYPE_NOTICES="none")
        passes(out)
        assert "ETHOTYPE_NOTICES is none, so nobody was asked whether the model of this rule describes this chain now." in err, err
        out, _ = lab.wallet("check", prop, addr, status=2, ETHOTYPE_NOTICES=key)
        assert out.startswith(f"UNKNOWN block={block} ") and f" {key}: The model does not describe eip155:{chain} " in out, out
        assert lab.asked() == [record(DOMAIN)]

        # The default source finds the model wrong. That counts for every way to name the rule, and for a file.
        found, err = lab.publish(replaced(model, "wrong", "A storage write is missing."), DEFAULT)
        assert f"Compared with {base}:\n  {model} is wrong. A storage write is missing.\n" in err, err
        assert lab.document(found)["places"] == lab.document(base)["places"]
        lab.answer(DEFAULT, f"signed {found}")
        lab.later(DAY)
        for args in ((prop, addr), (ref, addr), (prop, str(runtime))):
            out, _ = lab.wallet("check", *args, status=2)
            assert f"{DEFAULT}: The model is known to be wrong. A storage write is missing." in out, out
        out, _ = lab.wallet("check", prop, addr, "--accept-model", model)
        passes(out.rsplit(" ", 1)[0])

        # Now nobody can be reached, or nobody ever answers, or somebody names a document without places: for the domain
        # without a signature, and for the default. The copies of the wallet keep counting for the rule that it has saved.
        empty, _ = lab.publish("places = []\n", DOMAIN, "--on", key)
        assert "places" not in lab.document(empty) and lab.document(empty)["rules"] == lab.document(key)["rules"]

        def saved(*options, status):
            return lab.wallet("check", "exit", addr, *options, status=status, cwd=project)

        for said in (None, "silent", f"unsigned {first}"):
            lab.answer(DOMAIN, said)
            lab.answer(DEFAULT, said)
            lab.later(2 * DAY)
            out, err = saved(status=2)
            assert f"{DEFAULT}: The model is known to be wrong." in out and f"{ended} This block" in out, out
            assert not unread(err), err
        # The check did not wait for the silent resolver, and no lookup outlives the command.
        assert lab.names.waiting() == 0
        # After a week without an answer the wallet says how old its copies are.
        lab.later(2 * DAY)
        out, err = saved(status=2)
        assert len(unread(err)) == 2 and all("The copy in use is 8 days old" in line for line in unread(err)), err
        assert "is not signed and may be forged" in err and f"but {DEFAULT} always has some" in err, err
        answer = json.loads(saved("--json", status=2)[0])
        assert {entry["source"] for entry in answer["unread_notice_lists"]} == {DOMAIN, DEFAULT}, answer
        assert all(entry["copy_age"] >= 8 * DAY for entry in answer["unread_notice_lists"]), answer
        # The clock was ahead when the documents were read, and somebody has set it right. The copies keep counting, and
        # the wallet asks at once, because it does not know how old they are.
        lab.later(-30 * DAY)
        lab.asked()
        out, err = saved(status=2)
        assert f"{DEFAULT}: The model is known to be wrong." in out and f"{ended} This block" in out, out
        assert len(unread(err)) == 2 and all("of unknown age" in line for line in unread(err)), err
        assert {record(DOMAIN), DEFAULT} <= set(lab.asked())

        # Both publishers withdraw their notices. A day later at most, the verdict is back.
        back, err = lab.publish(replaced(model, "withdrawn"), DEFAULT, "--on", found)
        assert f"  {model} is no longer replaced\n" in err and back == base, err
        lab.answer(DOMAIN, f"signed {empty}")
        lab.answer(DEFAULT, f"signed {base}")
        lab.later(3600)
        out, err = lab.wallet("check", ref, addr)
        passes(out)
        assert not unread(err) and err.count("Notice from ") == 1 and f"Notice from {known} " in err, err
        shown, _ = lab.wallet("show", ref)
        assert shown.count("Notice ") == 1 and shown.endswith(f"Notice       {known}"), shown

        # The domain finds a mistake in its rule. That counts for whoever took the rule from there, and accepting the model
        # changes nothing. Nobody else can say it: a rule that is named by its CID has no author here.
        mistaken, _ = lab.publish(replaced(prop, "wrong", "It ignores a fee."), DOMAIN, "--on", empty)
        lab.answer(DOMAIN, f"signed {mistaken}")
        lab.later(DAY)
        for options in ((), ("--accept-model", model)):
            out, _ = lab.wallet("check", ref, addr, *options, status=2)
            assert "because a notice speaks against this rule. " in out and "No option lets a verdict about this rule count." in out, out
            assert f"{DOMAIN}: The rule is known to be wrong. It ignores a fee." in out, out
        passes(lab.wallet("check", prop, addr)[0])
        found, _ = lab.publish(replaced(prop, "wrong", "The default is not its author."), DEFAULT)
        lab.answer(DEFAULT, f"signed {found}")
        lab.later(DAY)
        passes(lab.wallet("check", prop, addr)[0])
        print("Notices came from the domain and the default, counted from their time, and went with a signature.")


if __name__ == "__main__":
    run_flow()
