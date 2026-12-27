"""Private test of notices about models. DNS responses are fixtures. IPFS, EVM and Lean are real.

A domain publishes a rule in a catalog, and later a list of notices beside it. A wallet that checks a contract by
that rule reads the list of the domain and the list of winterlock.app, which here is a fixture like every other
name. A notice turns a verdict into UNKNOWN from the time that it names, the wallet keeps a copy of each list for
a day, and nobody who answers without a signature can add a notice or take one away.
"""
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

from chain import rpc
from e2e import prove_exits, publish_rule
from flow import PUBLISHER, cli, expect_proof, runtime_digest, scenario

DOMAIN, DEFAULT = "example.org", "winterlock.app"
DAY = 86400
# A resolver whose answers are files. A file holds "signed CID" or "unsigned CID" for the DNSLink of a name, or
# nothing for a signed answer that the name has no such record. With "silent" it never answers and writes down its
# process ID. Without a file the resolver cannot be reached.
DELV = """#!/bin/sh
set -eu
name=
while [ $# -gt 0 ]; do
    if [ "$1" = -q ]; then name=$2; fi
    shift
done
echo "$name" >> "$TEST_DNS/asked"
file="$TEST_DNS/$name"
[ -e "$file" ] || exit 1
read -r kind key < "$file" || true
case "$kind" in
    signed) echo '; fully validated' ;;
    unsigned) echo '; unsigned answer' ;;
    silent) echo $$ >> "$TEST_DNS/waiting"; exec sleep 600 ;;
    *) echo '; negative response, fully validated'; exit 0 ;;
esac
echo "$name TXT \\"dnslink=/ipfs/$key\\""
"""


def record(domain):
    return f"_dnslink.notices.pcc.{domain}."


class Lab:
    def __init__(self, lab):
        self.lab, self.dns = lab, lab.work / "dns"
        self.dns.mkdir()
        delv = lab.work / "bin/delv"
        delv.parent.mkdir()
        delv.write_text(DELV)
        delv.chmod(0o700)
        for env in (lab.community, lab.developer, lab.client):
            env["PATH"] = str(delv.parent) + os.pathsep + env["PATH"]
            env["TEST_DNS"] = str(self.dns)
            # No real resolver is ever asked, also not by the validator that the program has for machines without delv.
            env["ETHOTYPE_DNS_SERVER"] = "127.0.0.2"
        # The wallet reads notices the way every user does: from the domain of the catalog and the default.
        del lab.client["ETHOTYPE_NOTICES"]
        self.copies = Path(lab.client["HOME"]) / ".cache/ethotype/notices"

    def answer(self, name, text=None):
        """Let the resolver say this about a name, or be unreachable for it."""
        path = self.dns / name
        if text is None:
            path.unlink(missing_ok=True)
        else:
            path.write_text(text)

    def asked(self):
        """The names that the resolver was asked for since the last call."""
        log = self.dns / "asked"
        names = log.read_text().split() if log.exists() else []
        log.unlink(missing_ok=True)
        return names

    def waiting(self):
        """How many of the lookups that never answer still run."""
        for _ in range(50):
            left = [pid for pid in (self.dns / "waiting").read_text().split()
                    if subprocess.run(["ps", "-o", "stat=", "-p", pid], capture_output=True, text=True).stdout.strip("Z+\n ")]
            if not left:
                break
            time.sleep(0.1)
        return len(left)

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

    def publish(self, text):
        """Publish a list of notices from a file for the domain. Returns its CID and the record for the domain."""
        file = Path(self.lab.community["HOME"]) / "notices.toml"
        file.write_text(text)
        done = subprocess.run([PUBLISHER, "publish", "notices", file.name, "--domain", DOMAIN], env=self.lab.community,
                              cwd=file.parent, capture_output=True, text=True, timeout=60)
        if done.returncode:
            raise RuntimeError(f"publish notices failed: {done.stderr}")
        return done.stdout.strip(), done.stderr.splitlines()[-1]


def unread(err):
    return [line for line in err.splitlines() if "could not be read" in line]


def run_flow():
    with scenario() as flow:
        if "--accept-model" not in cli(flow.client, flow.reader, "help", "check"):
            print("SKIPPED The wallet of this run is a version without notices.")
            return
        lab = Lab(flow)
        addr, runtime = flow.addresses["DelayedExit"], flow.build / "DelayedExit.hex"
        prop, catalog = publish_rule(flow.community, "48", domain=DOMAIN)
        lab.answer(f"_dnslink.pcc.{DOMAIN}.", f"signed {catalog}")
        ref = f"{DOMAIN}/exit"
        proof = prove_exits(flow.developer, ref, flow.build, ["DelayedExit"])["DelayedExit"]
        digest = runtime_digest(runtime)

        def passes(out):
            expect_proof(out, "PASS", rpc(flow.url, "eth_blockNumber"), proof, digest, url=flow.url)

        # Nobody answers for the lists. The check gives its verdict and says in one line each that a list is missing.
        started = time.monotonic()
        out, err = lab.wallet("check", ref, addr)
        passes(out)
        assert len(unread(err)) == 2 and all("There is no earlier copy" in line for line in unread(err)), err
        assert f"The list of notices of {DOMAIN} could not be read." in err and f"of {DEFAULT} could not be read." in err
        assert set(lab.asked()) == {f"_dnslink.pcc.{DOMAIN}.", record(DOMAIN), record(DEFAULT)}
        print(f"A check without any list took {time.monotonic() - started:.1f}s and said so.")
        # A lookup that failed is not tried again for an hour, so the next check does not wait for it.
        out, err = lab.wallet("check", ref, addr)
        passes(out)
        assert len(unread(err)) == 2 and "is tried again after an hour" in err, err
        assert record(DEFAULT) not in lab.asked()

        # Both names answer with a signature that they have no list. Then there is nothing to say.
        lab.answer(record(DOMAIN), "")
        lab.answer(record(DEFAULT), "")
        lab.later(3600)
        out, err = lab.wallet("check", ref, addr)
        passes(out)
        assert not unread(err) and "otice" not in err, err
        assert sorted(lab.asked())[:2] == [record(DOMAIN), record(DEFAULT)]

        # The domain says that its model describes this chain only before a time that is still to come.
        shown, _ = lab.wallet("show", ref)
        model = next(line.split()[1] for line in shown.splitlines() if line.startswith("Definitions"))
        chain = int(rpc(flow.url, "eth_chainId"), 16)
        head = int(rpc(flow.url, "eth_getBlockByNumber", "latest", False)["timestamp"], 16)
        until = head + 100_000
        covers = (f'[[notices]]\nmodel = "{model}"\nkind = "covers"\nchain = {chain}\nuntil = {until}\n'
                  'reason = "The next fork changes the EVM."\n')
        # A notice for another chain with a time long ago says nothing about this one.
        elsewhere = (f'[[notices]]\nmodel = "{model}"\nkind = "covers"\nchain = {chain + 1}\nuntil = 1\n'
                     'reason = "Another chain."\n')
        key, line = lab.publish(covers + elsewhere)
        assert line == f'{record(DOMAIN)} IN TXT "dnslink=/ipfs/{key}"', line
        lab.answer(record(DOMAIN), f"signed {key}")
        # The wallet asked less than a day ago, so it does not ask again and does not know the notice yet.
        lab.asked()
        out, err = lab.wallet("check", ref, addr)
        passes(out)
        assert "otice" not in err and record(DOMAIN) not in lab.asked(), err
        lab.later(DAY)
        out, err = lab.wallet("check", ref, addr)
        passes(out)
        date = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(until))
        about = f"{DOMAIN}: The model describes chain {chain} only before {date}. The next fork changes the EVM."
        assert f"Notice from {about} It does not speak against this check." in err.splitlines(), err
        assert sorted(lab.asked())[:2] == [record(DOMAIN), record(DEFAULT)]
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
                  f"of this rule. {about} This block has the time {date}. To let the verdict count anyway, add "
                  f"--accept-model {model}")
        assert out == f"UNKNOWN block={block} {reason}", out
        assert "Another chain. It does not speak against this check." in err, err
        answer = json.loads(lab.wallet("check", ref, addr, "--json", status=2)[0])
        assert answer["verdict"] == "UNKNOWN" and answer["reason"] == reason and answer["model"] == model, answer
        assert [(notice["source"], notice["chain"], notice["applies"]) for notice in answer["notices"]] == [
            (DOMAIN, chain, True), (DOMAIN, chain + 1, False)], answer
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
        # The notice is the domain's. A rule that is named by its CID has only the list of the default.
        passes(lab.wallet("check", prop, addr)[0])
        passes(lab.wallet("check", "--catalog", catalog, addr)[0].removeprefix("exit ").removesuffix(f" property={prop}"))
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
        # The setting replaces both sources: no list, or the list by its CID from IPFS without any name.
        lab.asked()
        passes(lab.wallet("check", ref, addr, ETHOTYPE_NOTICES="none")[0])
        out, _ = lab.wallet("check", prop, addr, status=2, ETHOTYPE_NOTICES=key)
        assert out.startswith(f"UNKNOWN block={block} ") and f" {key}: The model describes chain" in out, out
        assert not [name for name in lab.asked() if "notices" in name]

        # The default source finds the model wrong. That counts for every way to name the rule, and for a file.
        wrong = f'[[notices]]\nmodel = "{model}"\nkind = "wrong"\nreason = "A storage write is missing."\n'
        found, _ = lab.publish(wrong)
        lab.answer(record(DEFAULT), f"signed {found}")
        lab.later(DAY)
        for args in ((prop, addr), (ref, addr), (prop, str(runtime))):
            out, _ = lab.wallet("check", *args, status=2)
            assert f"{DEFAULT}: The model is known to be wrong. A storage write is missing." in out, out
        out, _ = lab.wallet("check", prop, addr, "--accept-model", model)
        passes(out.rsplit(" ", 1)[0])

        # Now nobody can be reached, or the resolver never answers, or somebody names an empty list without a
        # signature. The copies of the wallet keep counting.
        empty, _ = lab.publish("notices = []\n")
        for said in (None, "silent", f"unsigned {empty}"):
            lab.answer(record(DOMAIN), said)
            lab.answer(record(DEFAULT), said)
            lab.later(2 * DAY)
            out, err = lab.wallet("check", ref, addr, status=2)
            assert f"{DEFAULT}: The model is known to be wrong." in out and f"{about} This block" in out, out
            assert not unread(err), err
        # The check did not wait for the silent resolver, and no lookup outlives the command.
        assert lab.waiting() == 0
        # After a week without an answer the wallet says how old its copies are.
        lab.later(2 * DAY)
        out, err = lab.wallet("check", ref, addr, status=2)
        assert len(unread(err)) == 2 and all("The copy in use is 8 days old" in line for line in unread(err)), err
        assert "is not signed and may be forged" in err, err
        answer = json.loads(lab.wallet("check", ref, addr, "--json", status=2)[0])
        assert sorted(entry["source"] for entry in answer["unread_notice_lists"]) == [DOMAIN, DEFAULT], answer
        assert all(entry["copy_age"] >= 8 * DAY for entry in answer["unread_notice_lists"]), answer
        # The clock was ahead when the lists were read, and somebody has set it right. The copies keep counting, and
        # the wallet asks at once, because it does not know how old they are.
        lab.later(-30 * DAY)
        lab.asked()
        out, err = lab.wallet("check", ref, addr, status=2)
        assert f"{DEFAULT}: The model is known to be wrong." in out and f"{about} This block" in out, out
        assert len(unread(err)) == 2 and all("of unknown age" in line for line in unread(err)), err
        assert {record(DOMAIN), record(DEFAULT)} <= set(lab.asked())

        # Both publishers withdraw their notices with a signature. A day later at most, the verdict is back.
        lab.answer(record(DOMAIN), f"signed {empty}")
        lab.answer(record(DEFAULT), "")
        lab.later(3600)
        out, err = lab.wallet("check", ref, addr)
        passes(out)
        assert "otice" not in err, err
        shown, _ = lab.wallet("show", ref)
        assert "Notice" not in shown, shown
        print("Notices came from the domain and the default, counted from their time, and went with a signature.")


if __name__ == "__main__":
    run_flow()
