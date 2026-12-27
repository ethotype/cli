"""One proxy proof and independent implementation proofs across 100 funded accounts."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import tempfile
import zlib

from chain import anvil, receipt_of, rpc
from flow import cli, develop, expect_proof, received, rules_of
from formats import unpack
from local import announce, discover, get, put, run, swarm, wallet

# Proxy delegates to slot 1. Both guards compare CALLER with slot 0, in opposite
# operand orders. The last implementation pays the entire balance to anyone.
PROXY = "5f5f5f5f6001545af400"
A = "335f5414600857005b5f5f5f5f47335af100"
B = "5f543314600857005b5f5f5f5f47335af100"
OPEN = "5f5f5f5f47335af100"
PAYMENT = 10**15


def digest(code):
    return sha256(bytes.fromhex(code)).hexdigest()


def transact(url, sender, **kwargs):
    tx = {"from": sender, "gas": "0x50000", **kwargs}
    return receipt_of(url, rpc(url, "eth_sendTransaction", tx))


def deploy(url, sender, code, init="", value=0):
    # The nine bytes following the constructor copy and return the runtime.
    data = init + f"60{len(code)//2:02x}8060{len(init)//2+9:02x}5f395ff3" + code
    receipt = transact(url, sender, data="0x" + data, value=hex(value))
    address = receipt["contractAddress"]
    if rpc(url, "eth_getCode", address, receipt["blockNumber"]) != "0x" + code:
        raise RuntimeError("Deployment did not reproduce the expected runtime")
    return address


def proxy(url, sender, owner, implementation, alternate=None):
    # PUSH20 owner PUSH0 SSTORE, PUSH20 implementation PUSH1 1 SSTORE
    init = f"73{owner[2:]}5f5573{implementation[2:]}600155"
    if alternate:
        init += f"73{alternate[2:]}600255"
    return deploy(url, sender, PROXY, init, PAYMENT)


def payment(url, address, caller, expected):
    def balance(account):
        return int(rpc(url, "eth_getBalance", account, "latest"), 16)

    before = balance(caller)
    receipt = transact(url, caller, to=address)
    fee = int(receipt["gasUsed"], 16) * int(receipt["effectiveGasPrice"], 16)
    if balance(caller) + fee - before != expected or balance(address) != PAYMENT - expected:
        raise RuntimeError(f"Incorrect payout from {address} to {caller}")


def deploy_accounts(url):
    sender, owner, outsider = rpc(url, "eth_accounts")[:3]
    implementations = {}
    for name, code in (("A", A), ("B", B), ("Open", OPEN)):
        impl = deploy(url, sender, code)
        implementations[name] = impl
        # Exercise real calls on disposable proxies before checking untouched accounts.
        test = proxy(url, sender, owner, impl)
        if code == OPEN:
            payment(url, test, outsider, PAYMENT)
        else:
            payment(url, test, outsider, 0)
            payment(url, test, owner, PAYMENT)
    print("Payouts on Anvil: A and B paid only the owner. Open paid the outsider.")
    accounts = [proxy(url, sender, owner, implementations["A"]) for _ in range(100)]
    if len(set(accounts)) != 100:
        raise RuntimeError("Expected 100 distinct proxy addresses")
    return accounts, implementations, owner, outsider


def set_implementation(url, address, implementation, slot=1):
    # Test-only storage mutation. This minimal proxy has no upgrade entry point.
    rpc(url, "anvil_setStorageAt", address, hex(slot), "0x" + implementation[2:].zfill(64))
    rpc(url, "evm_mine")
    if int(rpc(url, "eth_getStorageAt", address, hex(slot), "latest"), 16) != int(implementation, 16):
        raise RuntimeError("Implementation pointer did not change")


def expect_graph(line, verdict, block, link, url, codes, components):
    suffix = f" codes={','.join(codes)} components={','.join(components)}"
    if not line.endswith(suffix):
        raise RuntimeError(f"Unexpected component evidence: {line}")
    expect_proof(line.removesuffix(suffix), verdict, block, link, digest(PROXY), url=url)


def run_flow():
    with tempfile.TemporaryDirectory(prefix="ethotype-composition-") as tmp, wallet(Path(tmp) / "wallet") as reader, \
            anvil(Path(tmp)) as url, swarm(publishers=4) as nodes:
        community, router, developer, architect, client = nodes
        client["ETH_RPC_URL"] = url
        with ThreadPoolExecutor(max_workers=1) as pool:
            rules_job = pool.submit(rules_of, "composition", community)
            accounts, implementations, owner, other = deploy_accounts(url)
            rules = rules_job.result().rules()
        target = accounts[0]
        print("Owner-only property", rules["owner-only"])

        def prove(node, contract, code, file):
            (label, proof), = develop(node, "composition", rules, contract, code, file).items()
            print(f"{file:<6} {label:<10} {proof}")
            return proof

        with ThreadPoolExecutor(max_workers=2) as pool:
            proxy_job = pool.submit(prove, router, "proxy", PROXY, "Proxy")
            link = prove(architect, "proxy", PROXY, "Link")
            delegation = proxy_job.result()
        if not received(router) or not received(architect) or received(client):
            raise RuntimeError("Expected developer downloads and a cold wallet")

        def check(label, addresses, signer, expected, impl=None, child=None):
            # The wallet receives no component CIDs. Check its discoveries after it exits.
            verdicts = expected.split() if " " in expected else [expected] * len(addresses)
            more = [arg for addr in addresses[1:] for arg in ("--also", addr)]
            block = rpc(url, "eth_blockNumber")
            args = ("check", rules["owner-only"], addresses[0], "--input", f"owner={signer}", *more)
            if more and expected == "PASS":
                output = run(reader, *args, env=client, cwd=client["HOME"], timeout=600)
            else:
                status = 1 if "FAIL" in verdicts else 2 if "UNKNOWN" in verdicts else 0
                output = cli(client, reader, *args, status=status)
            lines = output.splitlines()
            for address, line, verdict in zip(addresses, lines, verdicts, strict=True):
                if more:
                    if not line.startswith(address + " "):
                        raise RuntimeError(f"Missing wallet result for {address}")
                    line = line[len(address) + 1:]
                if verdict == "UNKNOWN":
                    if not line.startswith("UNKNOWN "):
                        raise RuntimeError(f"Expected UNKNOWN, got {line}")
                else:
                    expect_graph(line, verdict, block, link, url,
                                 [implementations[impl]], [delegation, child])
            print(f"{label:<46} {expected}")

        check("A before implementation proof", [target], owner, "UNKNOWN")
        with ThreadPoolExecutor(max_workers=2) as pool:
            a = pool.submit(prove, developer, "a", A, "A")
            proof_b = prove(developer, "b", B, "B")
            proof_a = a.result()
        before = received(client)
        check("100 distinct proxies using implementation A", accounts, owner, "PASS", "A", proof_a)
        print(f"100-account batch received {received(client) - before} new Bitswap bytes")
        check("Wrong expected owner", [target], other, "FAIL", "A", proof_a)
        sender = rpc(url, "eth_accounts")[0]
        alternate = proxy(url, sender, other, implementations["A"])
        check("Same code pair, different owners", [target, alternate], owner, "PASS FAIL", "A", proof_a)

        set_implementation(url, target, implementations["B"])
        check("Same proxy after slot 1 changes to B", [target], owner, "PASS", "B", proof_b)
        mixed = cli(client, reader, "check", rules["owner-only"], target,
                    "--input", f"owner={owner}", "--also", accounts[1], status=2)
        if not mixed.startswith("UNKNOWN ") or len(mixed.splitlines()) != 1:
            raise RuntimeError(f"Expected rejection of mixed A/B batch, got {mixed}")
        print(f"{'Different implementations in one batch':<46} UNKNOWN")

        set_implementation(url, target, implementations["Open"])
        check("Unrestricted implementation without proof", [target], owner, "UNKNOWN")
        # Confirm the outsider can now withdraw and advertise a valid
        # certificate for the wrong bytes. Confirm discovery independently.
        payment(url, target, other, PAYMENT)
        announce(developer, rules["guarded"], digest(OPEN), proof_a)
        if proof_a not in discover(client, rules["guarded"], digest(OPEN)):
            raise RuntimeError("Mislabelled proof was not discoverable")
        check("A's proof advertised for unrestricted code", [target], owner, "UNKNOWN")
        # A provider can also rewrite the digest and size in the header. The
        # certificate body must still prove the claim for the observed bytes.
        header, body = unpack(get(developer, proof_a)).split(b"\n", 1)
        words = header.decode().split(" ")
        words[3:5] = [str(len(bytes.fromhex(OPEN))), digest(OPEN)]
        forged = put(developer, zlib.compress(" ".join(words).encode() + b"\n" + body))
        announce(developer, rules["guarded"], digest(OPEN), forged)
        if forged not in discover(client, rules["guarded"], digest(OPEN)):
            raise RuntimeError("Rewritten proof was not discoverable")
        check("Rewritten header, unrelated proof body", [target], owner, "UNKNOWN")


if __name__ == "__main__":
    argparse.ArgumentParser(prog="./tools/examples composition", description=__doc__).parse_args()
    run_flow()
