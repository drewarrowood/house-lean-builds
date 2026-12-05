#!/bin/sh
# Write AXIOMS.md to stdout: the `#print axioms` lines, wrapped lines joined.
set -eu
cd "$(dirname "$0")/.."
lake env lean HeideggerLeanFreedom/Axioms.lean | python3 -c '
import sys
header = """# Axioms

Toolchain `leanprover/lean4:v4.34.0`. This is `#print axioms` (`Lean.collectAxioms`) on the main theorems, from `lake env lean HeideggerLeanFreedom/Axioms.lean`. A wrapped line is joined onto the theorem it continues.

```
"""
lines = []
for raw in sys.stdin:
    line = raw.rstrip("\n")
    if line.startswith(" ") and lines:
        lines[-1] += " " + line.strip()
    elif line.startswith("\x27"):
        lines.append(line)
    elif line.strip() == "":
        continue
    else:
        sys.stderr.write(line + "\n")
        sys.exit(1)
if not lines:
    sys.stderr.write("no axiom lines\n")
    sys.exit(1)
sys.stdout.write(header)
sys.stdout.write("\n".join(lines))
sys.stdout.write("\n```\n")
'
