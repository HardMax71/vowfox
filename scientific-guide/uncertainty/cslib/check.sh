#!/usr/bin/env bash
# From the Vowfox root, pass a separate checkout of CSLib v4.37.1.
set -euo pipefail
lib=${1:?Pass the path to the CSLib checkout}
here=$(cd "$(dirname "$0")" && pwd)
rev=96d264a41f1584f752bfc3f1542e13349eed8526
if [[ $(git -C "$lib" rev-parse HEAD) != "$rev" ]]; then
  echo "This experiment uses CSLib v4.37.1 ($rev)." >&2
  exit 1
fi
cmp lean-toolchain "$lib/lean-toolchain"
lake build Fox.Migration.Reissue
(cd "$lib" && lake build Cslib.Foundations.Semantics.LTS.Simulation)
deps=$(cd "$lib" && lake env printenv LEAN_PATH)
for proof in "$here"/*.lean; do
  LEAN_PATH="$PWD/.lake/build/lib/lean:$deps" lean -DwarningAsError=true "$proof"
done
