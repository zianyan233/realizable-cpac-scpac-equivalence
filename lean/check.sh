#!/usr/bin/env bash
# A fresh checkout needs Mathlib's cache first. Serialize this entire build.
set -euo pipefail
cd "$(dirname "$0")"
if [[ ${1:-} != --locked ]]; then
    exec flock -x /tmp/math-sprint-lean-build.lock bash ./check.sh --locked
fi
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
lean --version
printf 'Mathlib %s\n' "$(git -C .lake/packages/mathlib rev-parse HEAD)"
if grep -Enw 'sorry|admit|axiom|native_decide' Realizable.lean Realizable/*.lean; then
    echo 'Unexpected declaration or placeholder in proof source' >&2
    exit 1
fi
lake build Realizable
lake env lean Realizable.lean | python3 -c '
import re, sys
expected = [line.split()[-1] for line in open("Realizable.lean") if line.startswith("#print axioms ")]
reports = []
for line in sys.stdin:
    print(line, end="")
    m = re.fullmatch(r".([^ ]+). depends on axioms: \[([^]]*)\]", line.rstrip())
    if m:
        reports.append(m[1])
        names = set(m[2].split(", "))
        if not names <= {"propext","Classical.choice","Quot.sound"}:
            sys.exit("Unexpected axiom dependency")
if not expected or reports != expected:
    sys.exit("Axiom report mismatch")
print(f"Checked {len(reports)} axiom reports. Only standard axioms occurred.")
'
