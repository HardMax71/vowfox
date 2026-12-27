#!/usr/bin/env bash
set -euo pipefail

bin=.lake/build/bin/vow
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

reject() {
  local text=$1
  shift
  if "$bin" "$@" > "$tmp/log" 2>&1; then
    echo "Expected failure from $*" >&2
    exit 1
  else
    test "$?" = 1
  fi
  grep -F "$text" "$tmp/log"
}

lake env "$bin" generate --target all --out "$tmp/handoff" docs/examples/handoff.vow
test -s "$tmp/handoff/test_App_Help_Handoff.rs"
test -s "$tmp/handoff/Test_App_Help_Handoff.scala"
python3 -B -Werror -m unittest discover -s "$tmp/handoff"
for ext in py rs scala; do
  "$bin" extract --against docs/examples/handoff.vow "$tmp/handoff/App_Help_Handoff.$ext" > "$tmp/$ext.vow"
done
"$bin" extract --against docs/examples/handoff.vow "$tmp/handoff/App_Help_Handoff.lean" > "$tmp/recovered.vow"
for ext in py rs scala; do cmp "$tmp/recovered.vow" "$tmp/$ext.vow"; done

# A missing or edited native file cannot be verified via its Lean pair.
app="$tmp/handoff/App_Help_Handoff"
lake env "$bin" verify --json docs/examples/handoff.vow "$app.py" |
  jq -e '.artifacts == ["App_Help_Handoff.py", "types_App_Help_Handoff.py",
      "rules_App_Help_Handoff.py", "test_App_Help_Handoff.py"]
    and .leanCertified == true and .certified == false and .nativeCheck == "regeneration"'
lake env "$bin" extract --original "$app.proof.lean" | cmp - docs/examples/handoff.vow
LEAN_PATH=$(lake env printenv LEAN_PATH)
export LEAN_PATH
reject 'missing Fox descriptor' extract "$tmp/handoff/types_App_Help_Handoff.py"
suite="$tmp/handoff/test_App_Help_Handoff.py"
cp "$suite" "$tmp/original.py"
echo '# drift' >> "$suite"
reject 'stale or changed artifact' verify docs/examples/handoff.vow "$app.py"
mv "$tmp/original.py" "$suite"
sed -i 's/300000, t.Commit/300001, t.Commit/' "$tmp/handoff/rules_App_Help_Handoff.py"
# The generated test must detect the one-millisecond regression on its own.
if python3 -B -Werror -m unittest discover -s "$tmp/handoff" >"$tmp/timer" 2>&1; then
  echo 'generated test missed the changed deadline' >&2
  exit 1
fi
grep -F 'FAIL: test_0_deadline_waiting' "$tmp/timer"
reject 'differs from its Fox descriptor' extract "$app.py"
reject 'stale or changed artifact' verify docs/examples/handoff.vow "$app.py"
reject 'native targets require a single process' generate --target rust --out "$tmp/blocked" docs/examples/shared.vow
reject 'native targets require scalar fields' generate --target scala --out "$tmp/blocked" docs/examples/approvals.vow
reject 'do not support journals' generate --target python --out "$tmp/blocked" docs/examples/printing.vow

# Restore the input directory from a proof alone, including imported types.
"$bin" generate --target rust --out "$tmp/shipping" docs/examples/dispatch/sale.vow
proof="$tmp/shipping/App_Shipping_Sale.proof.lean"
"$bin" extract --original --out "$tmp/restored" "$proof"
cmp docs/examples/dispatch/sale.vow "$tmp/restored/Shipping.Sale.vow"
cmp docs/examples/dispatch/types.vow "$tmp/restored/Shipping.Types.vow"
"$bin" verify "$tmp/restored/Shipping.Sale.vow" "$tmp/shipping/App_Shipping_Sale.rs"
echo '-- extra line' >> "$proof"
reject 'certificate differs' extract --original --out "$tmp/edited" "$proof"
test ! -e "$tmp/edited"
