"""Wallet decision. The installed policy selects the rule independently of the proof.

The verifier of this experiment extracts a small program from the proof that it has checked, and Lean's kernel accepts
that this program decides the rule. The wallet keeps it in a file and pins the CID of that file. Both are of this
experiment alone: Ethotype checks a proof again for every answer.
"""
from hashlib import sha256
import json

from formats import canonical, cid

PROPERTY = "bafyreift4fcqmmqzqse44ajfz3c7tzvxnnysfure6c3bjbyzmhnpnigzpm"


def package(prop, code, proof, inputs, program):
    """The file for the wallet."""
    return canonical({"format": "pcc-guard-v1", "property": prop, "runtime_sha256": sha256(code).hexdigest(),
                      "proof": cid(proof), "inputs": inputs, "program": program}) + b"\n"


def run(program, words):
    """A digit is an input and z is zero. = and ! compare two numbers, & and | combine two answers."""
    stack = []
    for op in program:
        if op in "=!&|":
            right, left = stack.pop(), stack.pop()
            if any(isinstance(value, bool) != (op in "&|") for value in (left, right)):
                raise ValueError("Invalid operand types")
            stack.append({"=": left == right, "!": left != right, "&": left and right, "|": left or right}[op])
        else:
            stack.append(0 if op == "z" else words[int(op)])
    result, = stack
    if not isinstance(result, bool):
        raise ValueError("Expected one Boolean")
    return result


def decide(packet, pin, runtime, observations, *, prop):
    """pin and prop come from the wallet's own build, never from the supplier of the packet."""
    try:
        if cid(packet) != pin:
            raise ValueError("Not the pinned file")
        saved = json.loads(packet)
        if saved["property"] != prop:
            raise ValueError("Wrong property")
        if saved["runtime_sha256"] != sha256(runtime).hexdigest():
            raise ValueError("Another runtime")
        if sorted(saved["inputs"]) != sorted(observations) or not all(0 <= value < 2**256 for value in observations.values()):
            raise ValueError("Expected exactly the named observations")
        holds = run(saved["program"], [observations[name] for name in saved["inputs"]])
    except (ValueError, KeyError, IndexError) as err:
        return {"verdict": "UNKNOWN", "reason": str(err)}
    return {"verdict": "PASS" if holds else "FAIL", "property": prop, "prepared": pin}


def evaluate(packet, pin, runtime, observations):
    return decide(packet, pin, runtime, observations, prop=PROPERTY)
