#!/usr/bin/env bash
# Run from the repository root with lake build vowfox complete.
set -euo pipefail
d=scientific-guide/uncertainty/editions
t=$(mktemp -d)
trap 'rm -rf -- "$t"' EXIT
cp "$d/pass.fox" "$d/Original.fox" "$t"
sed 's/Seats 3/Seats 2/' "$d/Original.fox" > "$t/Smaller.fox"
sed -e 's/Seats 3 when Pass.Inside/Seats 2 when Pass.Inside | Pass.Issued/' \
    -e 's/ and Pass.Issued\[3\]//' "$d/Original.fox" > "$t/Reserved.fox"

for model in Original Smaller Reserved; do
  .lake/build/bin/vowfox check --strict "$t/$model.fox" > /dev/null
done
lake env lean -DwarningAsError=true --run "$d/Explore.lean" "$t" > "$t/table" || { head "$t/table"; exit 1; }
python3 "$d/audit.py" "$t/table"
python3 "$d/windows.py"
