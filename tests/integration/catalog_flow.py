"""Private test of the rules that a domain publishes. DNS responses are fixtures. IPFS, EVM and Lean are real."""
from chain import rpc
from e2e import prove_exits, publish_rule
from flow import cli, expect_proof, fetch, runtime_digest, scenario
from formats import ROOT, undag, unpack
from local import get
from names import Names


def run_flow():
    with scenario() as lab:
        addr = lab.addresses["DelayedExit"]
        dns = Names(lab.work, lab.community, lab.developer, lab.client)
        # The domain begins with a proof that it has no record. Each publication reads what is there before.
        dns.answer("example.org", "")

        def publish(hours):
            prop, key = publish_rule(lab.community, hours, domain="example.org")
            dns.answer("example.org", f"signed {key}")
            return prop, key

        original, snapshot = publish("48")
        ref = "example.org/exit"
        assert lab.wallet("list", "example.org") == f"{ref}  {original}"
        assert lab.wallet("list", snapshot) == f"{snapshot}/exit  {original}"
        shown = lab.wallet("show", ref)
        assert original in shown and "Exit.Policy code 172800#256" in shown
        for clause in ("Exit.ExitWithin", "Exit.NoOutsiderWrites", "Exit.PreservesTime"):
            assert clause in shown
        assert fetch(lab.client, lab.reader, ref) == fetch(lab.client, lab.reader, original)
        assert fetch(lab.client, lab.reader, "--definitions", ref) == unpack((ROOT / "examples/quickstart/Exit.zlib").read_bytes())
        assert original in lab.wallet("add", ref)
        assert fetch(lab.client, lab.reader, "exit") == fetch(lab.client, lab.reader, ref)
        assert not lab.wallet("outdated")
        assert original in lab.wallet("list")
        runtime = lab.build / "DelayedExit.hex"
        proof = prove_exits(lab.developer, ref, lab.build, ["DelayedExit"])["DelayedExit"]
        block = rpc(lab.url, "eth_blockNumber")

        def check_all(*args):
            result = lab.wallet("check", *args, addr)
            label, details = result.split(" ", 1)
            verdict, prop = details.rsplit(" ", 1)
            assert label == "exit" and prop == f"property={original}"
            expect_proof(verdict, "PASS", block, proof, runtime_digest(runtime), url=lab.url)
            return result

        print("Whole-domain check:", check_all("example.org"))
        # The domain of the rule lists no proof. That of the developer does, and a wallet can name it.
        dns.answer("prover.example", f"signed {lab.developer.documents[-1]}")
        for place, status in (("none", 2), ("prover.example", 0)):
            result = cli(dict(lab.client, ETHOTYPE_INDEXES=place), lab.reader, "check", ref, addr, status=status)
            assert result.startswith("UNKNOWN " if status else f"PASS block={block} proof={proof} "), result
        new, changed = publish("0")
        assert changed != snapshot
        # The next document of the domain leads from the old rule to the new one.
        row, = undag(get(lab.client, changed))["replaced"]
        assert (row["old"], row["by"], row["kind"]) == (original, new, "outdated"), row
        assert lab.wallet("outdated") == f"{ref} {original} -> {new}"
        assert new in lab.wallet("show", ref)
        assert original in lab.wallet("show", snapshot + "/exit")
        assert original in lab.wallet("show", "exit")
        assert "UNKNOWN" in lab.wallet("check", ref, addr, status=2)
        check_all("--local")
        check_all(snapshot)
        lab.wallet("update", ref, "--expect", original, status=2)
        assert original in lab.wallet("list")
        assert new in lab.wallet("update", ref, "--expect", new)
        assert new in lab.wallet("show", "exit")
        assert not lab.wallet("outdated")
        assert "UNKNOWN" in lab.wallet("check", "exit", addr, status=2)
        print("Pinned choice survived domain rotation until explicit update.")


if __name__ == "__main__":
    run_flow()
