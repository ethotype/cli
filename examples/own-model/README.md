# Can this contract ever run foreign code as its own?

A proxy hands its calls to another contract. Whoever controls the pointer controls the
proxy's storage and balance. [This rule](OwnCodeOnly.lean) passes only for contracts
without the instructions for that, DELEGATECALL and CALLCODE. It also refuses accounts
that delegate with EIP-7702. It covers all bytecode, not a list of known contracts.

The rule needs a list of all instructions, which Lean's own library doesn't offer.
So it brings [its own](Opcodes.lean), and [ethotype.toml](ethotype.toml) names that file as
the `model`. The definitions are published with the rule and are part of its CID. A wallet
needs no update to check it. The table `[[models]]` says what the author calls the model and
what it leaves out, and `ethotype show` prints that for whoever reads the published rule.

```sh
cd examples/own-model
ethotype build
ethotype show own-code-only --print Opcodes.length

cat data.hex                                   # PUSH1 f4, STOP. Here f4 is data.
ethotype check own-code-only data.hex          # PASS

cat proxy.hex                                  # Here f4 is DELEGATECALL.
ethotype check own-code-only proxy.hex         # FAIL

echo 5b00 > other.hex                          # Try your own.
ethotype prove own-code-only other.hex
```

The rule is strict. Compilers append data to the code, and the rule reads that data as
instructions too, because a jump could lead there. So FAIL does not prove that a foreign
call can happen. The first proof that `prove` writes lets Lean compute the answer. That works for
contracts of every size up to the limit of 24,576 bytes, because the list is made in one pass
over the bytes.
