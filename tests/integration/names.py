"""The DNS of a test. Its answers are files, and no real resolver is ever asked."""
import os
import subprocess
import time

# A file holds "signed CID" or "unsigned CID" for the DNSLink of a name, or nothing for a signed answer that the name has
# no such record. With "silent" the resolver never answers and writes down its process ID. Without a file it cannot be
# reached.
SERVER = "127.0.0.2"
DELV = f"""#!/bin/sh
set -eu
name=$7
test "$*" = "@{SERVER} +nottl +noclass +nodnssec +trust -q $name -t TXT"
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
    """The one record of a domain."""
    return f"_dnslink.etho.{domain}."


class Names:
    def __init__(self, work, *envs):
        """A resolver in a new folder there, for programs with these environments."""
        self.folder, delv = work / "dns", work / "resolver/delv"
        self.folder.mkdir()
        delv.parent.mkdir()
        delv.write_text(DELV)
        delv.chmod(0o700)
        for env in envs:
            env["PATH"] = str(delv.parent) + os.pathsep + env["PATH"]
            # The validator that the program has for machines without delv asks this address too, where nobody is.
            env.update(TEST_DNS=str(self.folder), ETHOTYPE_DNS_SERVER=SERVER)

    def answer(self, domain, text=None):
        """Let the resolver say this about a domain, or be unreachable for it."""
        path = self.folder / record(domain)
        if text is None:
            path.unlink(missing_ok=True)
        else:
            path.write_text(text)

    def asked(self):
        """The names that the resolver was asked for since the last call."""
        log = self.folder / "asked"
        names = log.read_text().split() if log.exists() else []
        log.unlink(missing_ok=True)
        return names

    def waiting(self):
        """How many of the lookups that never answer still run."""
        for _ in range(50):
            left = [pid for pid in (self.folder / "waiting").read_text().split()
                    if subprocess.run(["ps", "-o", "stat=", "-p", pid], capture_output=True, text=True).stdout.strip("Z+\n ")]
            if not left:
                break
            time.sleep(0.1)
        return len(left)
