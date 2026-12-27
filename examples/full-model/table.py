#!/usr/bin/env python3
"""Write one rule as a table over the model, and let the checker read it back.

A published rule is one Lean term over the model. Its own definitions are written out in it. If it
declares a `structure` or an `inductive`, the table brings that type, under a name made from its
shape. It can name only what the model or Lean's Init and Std declare, or definitions that unfold
to that. This script says early whether a rule fits, long before there is a proof.

  python3 table.py rules.QuietTransfer QuietTransfer
  python3 table.py rules.Some SomeRule storage:0 wallet:owner    a rule with two Nat inputs

It needs the folder that `export.py` wrote: the checker's modules and the text of the model.
The table goes to <export folder>/tables/<Name>.expr, and the rule as the checker prints it beside
it, as <Name>.txt. Nothing else there is changed.

Environment: as for export.py.
"""
import json
import sys

import export


def main():
    if len(sys.argv) < 3:
        raise SystemExit(__doc__)
    module, name, inputs = sys.argv[1], sys.argv[2], sys.argv[3:]
    model = export.OUT / "work" / "model.ndjson"
    if not model.exists() or not (export.OUT / "checker" / "Predicate.olean").exists():
        raise SystemExit(f"{export.OUT} has no export. Run export.py first, or name one in ETHOTYPE_FULL_MODEL_EXPORT")
    folder = export.OUT / "tables" / name
    folder.mkdir(parents=True, exist_ok=True)
    table = folder.parent / f"{name}.expr"
    names = folder.parent / f"{name}.expr.names"
    for old in (table, names):
        old.unlink(missing_ok=True)
    environment = export.surroundings(folder)
    export.compile_into(folder, "Question", f"import {module}\n", environment)
    export.lean(environment, "--run", export.SOURCE / "lean" / "Prove.lean", "--large", model, *export.MODEL_LIMITS,
                "author", name, " ".join(["predicate-v1", *inputs]), table, cwd=folder)
    rows = table.read_bytes().split(b"\n")
    used = sorted({row[2:].split(b" ")[0].decode() for row in rows if row.startswith(b"c ")})
    print(f"{table}: {table.stat().st_size} bytes, {len(rows) - 2} rows, first line {rows[0].decode()!r}")
    print("names: " + " ".join(used))
    if names.exists():
        for brought in json.loads(names.read_text()):
            print(f"it brings {brought['type']} as {brought['name']}")
    shown = export.run([export.PROGRAM, "lean-check", "--large", model, "inspect", table], folder, environment,
                       capture=True)
    (folder.parent / f"{name}.txt").write_text(shown)
    print(f"the checker reads it. As it prints the rule: {folder.parent / (name + '.txt')}")


if __name__ == "__main__":
    main()
