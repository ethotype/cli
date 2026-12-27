"""Ask ethotype check about code and storage that the wallet has authenticated itself.

ethotype check reads an account from the endpoint in ETH_RPC_URL. Here the wallet is that endpoint, for one question
and on this machine alone. So the check sees the values that the wallet has verified, also for an account that is not
deployed yet, and no server chooses any of them.

Nobody else is asked. So the check reads no notices about models, unless ETHOTYPE_NOTICES says where to get them.
"""
from contextlib import contextmanager
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
import os
import subprocess
from threading import Thread

PROGRAM = os.environ.get("ETHOTYPE", "ethotype")
# The verdict is about the evidence and not about a block, so any block will do.
BLOCK = {"number": "0x1", "hash": "0x" + "00" * 32, "timestamp": "0x1"}


@contextmanager
def endpoint(runtime, slots):
    """Every account of this chain has this code and these slots. Yields its URL."""
    answers = {"eth_chainId": lambda *_: "0x1", "eth_getBlockByNumber": lambda *_: BLOCK,
               "eth_getCode": lambda *_: "0x" + runtime.hex(),
               "eth_getStorageAt": lambda _, slot, *__: "0x" + slots[int(slot, 16)].to_bytes(32, "big").hex()}

    class Server(BaseHTTPRequestHandler):
        def do_POST(self):
            asked = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
            answer = answers[asked["method"]](*asked.get("params", []))
            data = json.dumps({"jsonrpc": "2.0", "id": asked["id"], "result": answer}).encode()
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)

        def log_message(self, *_):
            pass

    server = ThreadingHTTPServer(("127.0.0.1", 0), Server)
    Thread(target=server.serve_forever, daemon=True).start()
    try:
        yield f"http://127.0.0.1:{server.server_port}"
    finally:
        server.shutdown()
        server.server_close()


def ask(prop, address, runtime, slots, signer, proof=None, settings=None):
    """prop comes from the wallet itself. A proof can come from anywhere, because Lean checks it."""
    more = ["--proof", proof] if proof else []
    with endpoint(runtime, slots) as url:
        try:
            done = subprocess.run([PROGRAM, "check", prop, "0x" + address.hex(), "--input", f"signer={signer}", "--json", *more],
                                  env={"ETHOTYPE_NOTICES": "none", **(os.environ if settings is None else settings),
                                       "ETH_RPC_URL": url},
                                  capture_output=True, text=True, timeout=300)
            answer = json.loads(done.stdout)
        except (OSError, ValueError, subprocess.SubprocessError) as err:
            return {"verdict": "UNKNOWN", "reason": str(err)}
    # Accept an answer only if the status, the word and the rule agree.
    verdict = {0: "PASS", 1: "FAIL"}.get(done.returncode)
    if verdict is None or (answer["verdict"], answer["property"]) != (verdict, prop):
        return {"verdict": "UNKNOWN", "reason": answer.get("reason", "Unexpected answer")}
    return {"verdict": verdict, "property": prop, "proof": answer["proof"]}
