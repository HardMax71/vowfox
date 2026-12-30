#!/usr/bin/env bash
# From the repository root, after lake build vowfox.
set -euo pipefail
d=scientific-guide/uncertainty
for proof in "$d"/*.lean; do
  lake env lean -DwarningAsError=true "$proof"
done
for study in "$d"/*.py; do
  python3 "$study"
done
bash "$d/editions/check.sh"
