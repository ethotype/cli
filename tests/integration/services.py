"""The Ethereum services of a test, which know the text records of ENS names. No real service is ever asked.

A service has a dictionary from names to records. A record is what the Universal Resolver returns, or one of the words
below.
"""
from contextlib import contextmanager
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
import ssl
import subprocess
import threading

# The service is down, never answers, or says that the call reverts.
DOWN, SILENT, REVERTED = object(), object(), object()
# The public services that come with the program, in the order in which it asks them.
PUBLIC = ("ethereum-rpc.publicnode.com", "mainnet.gateway.tenderly.co", "ethereum.public.blockpi.network",
          "eth-mainnet.public.blastapi.io")


def words(*values):
    return b"".join(value.to_bytes(32, "big") for value in values)


def packed(data):
    return words(len(data)) + data + bytes(-len(data) % 32)


def answer(text):
    """What the Universal Resolver returns for this text, and the address of a resolver."""
    inner = words(32) + packed(text)
    return "0x" + (words(64, 123) + packed(inner)).hex()


def named(key):
    """The record that names the block with this CID."""
    return answer(f"ipfs://{key}".encode())


def asked(data):
    """The name in a call of resolve(bytes,bytes) for text(bytes32,string) with the one key."""
    data = bytes.fromhex(data.removeprefix("0x"))
    assert data[:4].hex() == "9061b923", data[:4].hex()

    def dynamic(body, position):
        start = int.from_bytes(body[position:position + 32], "big")
        size = int.from_bytes(body[start:start + 32], "big")
        return body[start + 32:start + 32 + size]

    wire, call = dynamic(data[4:], 0), dynamic(data[4:], 32)
    assert call[:4].hex() == "59d1d43c" and dynamic(call[4:], 32) == b"eth.ethotype", call.hex()
    labels = []
    while wire[0]:
        labels.append(wire[1:1 + wire[0]].decode())
        wire = wire[1 + wire[0]:]
    return ".".join(labels)


class Handler(BaseHTTPRequestHandler):
    def reply(self, records, note, chain="0x1"):
        """Answer one call from these records. note receives the name that it is about, or the method."""
        call = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
        said = {"jsonrpc": "2.0", "id": call["id"]}
        if call["method"] == "eth_chainId":
            note(call["method"])
            said["result"] = chain
        else:
            about = asked(call["params"][0]["data"])
            note(about)
            record = records.get(about, DOWN)
            if record is SILENT:
                return self.connection.recv(1)  # until the program ends
            if record is DOWN:
                return self.send_error(503)
            if record is REVERTED:
                said["error"] = {"code": 3, "message": "execution reverted", "data": "0x77209fe8"}
            else:
                said["result"] = record
        data = json.dumps(said).encode()
        self.send_response(200)
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)

    def log_message(self, *_):
        pass


@contextmanager
def serving(handler):
    server = ThreadingHTTPServer(("127.0.0.1", 0), handler)
    threading.Thread(target=server.serve_forever, daemon=True).start()
    try:
        yield f"http://127.0.0.1:{server.server_port}"
    finally:
        server.shutdown()
        server.server_close()


@contextmanager
def ethereum(records, chain="0x1", note=lambda about: None):
    """One service with these records, for ENS_RPC_URL, or for ETH_RPC_URL where nobody may ask it. Yields its URL."""
    class Node(Handler):
        def do_POST(self):
            self.reply(records, note, chain)

    with serving(Node) as url:
        yield url


class Public:
    """The public services. `records` has the records of each one by its host, and `settings` lets a program reach them
    and nobody else over HTTPS."""

    def __init__(self, url, authority):
        self.settings = dict(HTTPS_PROXY=url, https_proxy=url, ALL_PROXY=url, NO_PROXY="127.0.0.1", no_proxy="127.0.0.1",
                             SSL_CERT_FILE=str(authority),
                             ETH_RPC_URL="", ENS_RPC_URL="")
        self.records, self.log = {host: {} for host in PUBLIC}, []

    def say(self, name, *records):
        """What each of the four says about a name."""
        assert len(records) == len(PUBLIC)
        for host, record in zip(PUBLIC, records):
            self.records[host][name] = record

    def asked(self):
        """The hosts and names since the last call. Another host is in it without a name."""
        log, self.log = self.log, []
        return log


@contextmanager
def public(folder):
    """Play the public services with a proxy that ends each connection itself. Its certificates are made in this
    folder. The program trusts them for this test and has its usual addresses."""
    folder.mkdir()
    names = ",".join(f"DNS:{host}" for host in PUBLIC)
    (folder / "ext").write_text(f"subjectAltName={names}\nbasicConstraints=CA:FALSE\n")
    for command in ("req -x509 -newkey rsa:2048 -nodes -keyout ca.key -out ca.pem -days 2 -subj /CN=test",
                    "req -new -newkey rsa:2048 -nodes -keyout key.pem -out request.pem -subj /CN=services",
                    "x509 -req -in request.pem -CA ca.pem -CAkey ca.key -CAcreateserial -days 2 -extfile ext -out cert.pem"):
        subprocess.run(["openssl", *command.split()], cwd=folder, check=True, capture_output=True)
    context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
    context.load_cert_chain(folder / "cert.pem", folder / "key.pem")

    class Proxy(Handler):
        def do_CONNECT(self):
            self.host = self.path.removesuffix(":443")
            if self.host not in PUBLIC:
                services.log.append((self.host, None))
                return self.send_error(403)
            self.send_response(200)
            self.end_headers()
            self.connection = context.wrap_socket(self.connection, server_side=True)
            self.rfile, self.wfile = self.connection.makefile("rb"), self.connection.makefile("wb")
            self.close_connection = False

        def do_POST(self):
            self.reply(services.records[self.host], lambda about: services.log.append((self.host, about)))

    with serving(Proxy) as url:
        services = Public(url, folder / "ca.pem")
        yield services
