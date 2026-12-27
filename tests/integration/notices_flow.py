"""Private test of notices about models. The answers of DNS and ENS are fixtures. IPFS, EVM and Lean are real.

A domain publishes a rule, and later a list of notices in the same root. A wallet that checks a contract by that rule
reads the list of the domain and the list of ethotype.eth, which here is a fixture like every other name. The model of
the rule says what Ethereum does, so one of them has to say that it describes the chain of the contract. A notice turns a verdict into UNKNOWN from the time that it names, the wallet keeps a copy of each list for a day, and nobody who
answers without a signature can add a notice or take one away. Whoever publishes rules for the domain after that keeps
its notices, and publishes nothing if he cannot read them.
"""
import json
from pathlib import Path
import shutil
import subprocess
import time

from chain import rpc
from e2e import prove_exits, publish_rule
from flow import PUBLISHER, cli, expect_proof, fetch, runtime_digest, scenario
from names import Names, record
from services import DOWN, SILENT, answer, ethereum, named

DOMAIN, DEFAULT = "example.org", "ethotype.eth"
DAY = 86400
# 2100-01-01T00:00:00Z
FAR = 4102444800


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
        """Publish a list of notices from a file for a domain. Returns the CID of its new root and stderr."""
        file = Path(self.lab.community["HOME"]) / "notices.toml"
        file.write_text(text)
        done = subprocess.run([PUBLISHER, "publish", "notices", file.name, "--domain", domain, *options],
                              env=self.lab.community, cwd=file.parent, capture_output=True, text=True, timeout=60)
        if done.returncode != status:
            raise RuntimeError(f"publish notices returned {done.returncode}: {done.stderr}")
        return done.stdout.strip(), done.stderr

    def root(self, key):
        return json.loads(fetch(self.lab.client, self.lab.reader, key))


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

        # The root of the domain names no list, so there is nothing to say about it. Nobody answers for the other one. The
        # check says in one line that a list is missing, and withholds its verdict, because nobody knows the chain.
        lab.asked()
        started = time.monotonic()
        out, err = lab.wallet("check", ref, addr, status=2)
        assert "because nobody says that the model of this rule describes this chain now. " in out, out
        assert len(unread(err)) == 1 and "There is no earlier copy" in err, err
        assert f"The list of notices of {DEFAULT} could not be read." in err, err
        # One lookup is for the rule and one for the notices. Where nobody answers, the wallet may ask again.
        asked = lab.asked()
        assert set(asked) == {record(DOMAIN), DEFAULT} and asked.count(record(DOMAIN)) == 2, asked
        print(f"A check without any list took {time.monotonic() - started:.1f}s and said so.")
        # A lookup that failed is not tried again for an hour, so the next check does not wait for it.
        err = alone()
        assert len(unread(err)) == 1 and "is tried again after an hour" in err, err
        assert set(lab.asked()) == {record(DOMAIN)}
        # A file is of no chain, so nobody has to know one.
        assert lab.wallet("check", ref, str(runtime))[0].startswith("PASS source=runtime ")

        # The default always has a list. An empty record is no answer there, and neither is a root without notices.
        for said in ("", f"signed {first}"):
            lab.answer(DEFAULT, said)
            lab.later(3600)
            _, err = lab.wallet("check", ref, addr, status=2)
            assert len(unread(err)) == 1 and f"but {DEFAULT} always has one. There is no earlier copy" in err, err
        # A list without notices is an answer, but it does not know the chain. What the first domain has said counts for a
        # day, so one lookup is only for the rule.
        lab.answer(DEFAULT, "")
        none, err = lab.publish("notices = []\n", DEFAULT)
        assert f"The first root of {DEFAULT}: notices new." in err and set(lab.root(none)) == {"format", "notices"}, err
        lab.answer(DEFAULT, f"signed {none}")
        lab.asked()
        lab.later(3600)
        _, err = lab.wallet("check", ref, addr, status=2)
        assert not unread(err), err
        asked = sorted(lab.asked())
        assert asked == [record(DOMAIN), DEFAULT], asked
        assert not unread(alone())
        # From here on the default says that the model describes this chain, and that does for every publisher.
        begins = (f'[[notices]]\nmodel = "{model}"\nkind = "covers"\nchain = {chain}\nuntil = {FAR}\n'
                  'reason = "A test."\n')
        base, err = lab.publish(begins, DEFAULT)
        assert f"Compared with {none}, the present root of {DEFAULT}: notices replaced." in err, err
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
        covers = (f'[[notices]]\nmodel = "{model}"\nkind = "covers"\nchain = {chain}\nuntil = {until}\n'
                  'reason = "The next fork changes the EVM."\n')
        # A notice for another chain with a time long ago says nothing about this one.
        elsewhere = (f'[[notices]]\nmodel = "{model}"\nkind = "covers"\nchain = {chain + 1}\nuntil = 1\n'
                     'reason = "Another chain."\n')
        # Nothing goes out if the present root cannot be read, whatever the publisher says about it. A record can name a
        # document, so only the block of the last one shows that it is a rule.
        for said, reason in ((None, "No validated DNS response"), (f"unsigned {first}", "is not signed and may be forged"),
                             (f"signed {prop}", "Nothing was published")):
            lab.answer(DOMAIN, said)
            for options in ((), ("--first",)):
                out, err = lab.publish(covers, DOMAIN, *options, status=2)
                assert not out and "Nothing was published" in err and reason in err and "dnslink=" not in err, err
        lab.answer(DOMAIN, f"signed {first}")
        assert "has a record already" in lab.publish(covers, DOMAIN, "--first", status=2)[1]
        key, err = lab.publish(covers + elsewhere)
        assert err.splitlines()[-1] == f'{record(DOMAIN)} IN TXT "dnslink=/ipfs/{key}"', err
        assert f"Compared with {first}, the present root of {DOMAIN}: rules kept, notices new." in err, err
        assert lab.root(key) == {**lab.root(first), "notices": lab.root(key)["notices"]}
        lab.answer(DOMAIN, f"signed {key}")
        # The wallet asked less than a day ago, so it does not ask again and does not know the notice yet.
        lab.asked()
        out, err = lab.wallet("check", ref, addr)
        passes(out)
        assert f"Notice from {DOMAIN}" not in err and lab.asked() == [record(DOMAIN)], err
        lab.later(DAY)
        out, err = lab.wallet("check", ref, addr)
        passes(out)
        date = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(until))
        about = f"{DOMAIN}: The model describes eip155:{chain} only before {date}. The next fork changes the EVM."
        ended = f"{DOMAIN}: The model does not describe eip155:{chain} as it is since {date}. The next fork changes the EVM."
        assert f"Notice from {about} It does not speak against this check." in err.splitlines(), err
        asked = sorted(lab.asked())
        assert asked == [record(DOMAIN), record(DOMAIN), DEFAULT], asked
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
        # The notice is the domain's. A rule that is named by its CID has only the list of the default. A fixed root has
        # what it says itself, and never hears of a later notice.
        passes(lab.wallet("check", prop, addr)[0])
        passes(lab.wallet("check", first, addr)[0].removeprefix("exit ").removesuffix(f" property={prop}"))
        out, _ = lab.wallet("check", f"{key}/exit", addr, status=2)
        assert out == f"UNKNOWN block={block} {reason.replace(DOMAIN, key)}", out
        # A list that names only another chain does not know this one, whatever the time is.
        other, _ = lab.publish(elsewhere)
        out, _ = lab.wallet("check", prop, addr, status=2, ETHOTYPE_NOTICES=other)
        assert f" No list says that the model describes eip155:{chain}. To let" in out, out
        passes(lab.wallet("check", prop, addr, "--accept-model", model, ETHOTYPE_NOTICES=other)[0].rsplit(" ", 1)[0])
        # The user can say it for a chain of his own, in the file of the directory from which he checks.
        own = Path(lab.lab.client["HOME"]) / "own"
        own.mkdir()
        place = f'[[places]]\nchain = "eip155:{chain}"\nfrom = 0\nmodel = "{model}"\n'
        (own / "ethotype.toml").write_text(place)
        for setting in (other, "none"):
            out, err = lab.wallet("check", prop, addr, cwd=own, ETHOTYPE_NOTICES=setting)
            passes(out)
            assert f"Notice from ethotype.toml: The model describes eip155:{chain}. " in err, err
        # Whoever publishes other rules for the domain keeps its notices.
        new, changed = publish_rule(flow.community, "0", domain=DOMAIN)
        assert new != prop and lab.root(changed)["notices"] == lab.root(key)["notices"]
        assert lab.root(changed)["rules"] != lab.root(key)["rules"]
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
        # The setting replaces both sources: no list, or the one of a root by its CID from IPFS without any name.
        lab.asked()
        out, err = lab.wallet("check", ref, addr, ETHOTYPE_NOTICES="none")
        passes(out)
        assert "ETHOTYPE_NOTICES is none, so nobody was asked whether the model of this rule describes this chain now." in err, err
        out, _ = lab.wallet("check", prop, addr, status=2, ETHOTYPE_NOTICES=key)
        assert out.startswith(f"UNKNOWN block={block} ") and f" {key}: The model does not describe eip155:{chain} " in out, out
        assert lab.asked() == [record(DOMAIN)]

        # The default source finds the model wrong. That counts for every way to name the rule, and for a file.
        wrong = f'[[notices]]\nmodel = "{model}"\nkind = "wrong"\nreason = "A storage write is missing."\n'
        found, err = lab.publish(wrong, DEFAULT)
        assert f"Compared with {base}, the present root of {DEFAULT}: notices replaced." in err, err
        lab.answer(DEFAULT, f"signed {found}")
        lab.later(DAY)
        for args in ((prop, addr), (ref, addr), (prop, str(runtime))):
            out, _ = lab.wallet("check", *args, status=2)
            assert f"{DEFAULT}: The model is known to be wrong. A storage write is missing." in out, out
        out, _ = lab.wallet("check", prop, addr, "--accept-model", model)
        passes(out.rsplit(" ", 1)[0])

        # Now nobody can be reached, or nobody ever answers, or somebody names a root without notices: for the domain
        # without a signature, and for the default. The copies of the wallet keep counting for the rule that it has saved.
        empty, _ = lab.publish("notices = []\n")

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
        assert "is not signed and may be forged" in err and f"but {DEFAULT} always has one" in err, err
        answer = json.loads(saved("--json", status=2)[0])
        assert {entry["source"] for entry in answer["unread_notice_lists"]} == {DOMAIN, DEFAULT}, answer
        assert all(entry["copy_age"] >= 8 * DAY for entry in answer["unread_notice_lists"]), answer
        # The clock was ahead when the lists were read, and somebody has set it right. The copies keep counting, and
        # the wallet asks at once, because it does not know how old they are.
        lab.later(-30 * DAY)
        lab.asked()
        out, err = saved(status=2)
        assert f"{DEFAULT}: The model is known to be wrong." in out and f"{ended} This block" in out, out
        assert len(unread(err)) == 2 and all("of unknown age" in line for line in unread(err)), err
        assert {record(DOMAIN), DEFAULT} <= set(lab.asked())

        # Both publishers withdraw their notices. A day later at most, the verdict is back.
        lab.answer(DOMAIN, f"signed {empty}")
        lab.answer(DEFAULT, f"signed {base}")
        lab.later(3600)
        out, err = lab.wallet("check", ref, addr)
        passes(out)
        assert not unread(err) and err.count("Notice from ") == 1 and f"Notice from {known} " in err, err
        shown, _ = lab.wallet("show", ref)
        assert shown.count("Notice ") == 1 and shown.endswith(f"Notice       {known}"), shown
        print("Notices came from the domain and the default, counted from their time, and went with a signature.")


if __name__ == "__main__":
    run_flow()
