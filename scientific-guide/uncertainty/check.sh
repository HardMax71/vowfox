#!/usr/bin/env bash
# From the repository root, after lake build vowfox.
set -euo pipefail
d=scientific-guide/uncertainty
for proof in Budget Joint Retention ClosureTests ArithmeticTests; do
  lake env lean -DwarningAsError=true "$d/$proof.lean"
done
python3 "$d/study.py"
python3 "$d/frontiers.py"
python3 "$d/history.py"
bash "$d/editions/check.sh"
