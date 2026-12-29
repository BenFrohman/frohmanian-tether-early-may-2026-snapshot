#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 scripts/truth_gate.py
lake build
out="$(mktemp)"
trap 'rm -f "$out"' EXIT
lake env lean scripts/SemanticsCheck.lean > "$out" 2>&1 || { cat "$out"; exit 1; }
cat "$out"
python3 - "$out" <<'PY'
import re, sys
from pathlib import Path
text = Path(sys.argv[1]).read_text()
if "Semantics dependency check passed" not in text:
    sys.exit("TRUTH GATE FAIL: dependency check did not pass")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name in [
    "intended_correspondence", "formal_claim_proved", "paper_claim_proved",
    "step5_assumes_multiple", "comparison_from_arbitrary_bounded_field"]:
    m = re.search(r"'Semantics\." + name + r"' depends on axioms:\s*\[([^\]]*)\]", text)
    none = re.search(r"'Semantics\." + name + r"' does not depend on any axioms", text)
    if not m and not none:
        sys.exit(f"TRUTH GATE FAIL: no axiom report for {name}")
    if m:
        extra = {a.strip() for a in m.group(1).split(",") if a.strip()} - allowed
        if extra:
            sys.exit(f"TRUTH GATE FAIL: nonstandard axioms for {name}: {sorted(extra)}")
PY
grep -q "Project axiom audit passed" "$out" || { echo "TRUTH GATE FAIL: project axiom audit missing"; exit 1; }
echo "TRUTH GATE: technical verification completed."
