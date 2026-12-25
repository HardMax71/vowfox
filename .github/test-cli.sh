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

"$bin" check --strict examples/{limit,handoff,approvals,billing}.vow
"$bin" check examples/credit.vow | grep -F 'partial  '
reject 'error[coverage]' check --strict examples/credit.vow
reject 'error[coverage]' prove --out "$tmp/proof" examples/credit.vow
test ! -e "$tmp/proof/Billing_Credits.lean"
sed '/^  check /d' examples/shared.vow > "$tmp/empty.vow"
cp examples/retry.vow "$tmp"
reject 'no flow assertions' prove "$tmp/empty.vow"
sed '/^  check /d; /^}/i\  check 2 cases always(not deadlock)' examples/shared.vow > "$tmp/deadlock.vow"
reject '+300001 ms' check "$tmp/deadlock.vow"

sed '/^contracts complete/,$d' examples/limit.vow > "$tmp/no-contracts.vow"
lake env "$bin" prove --allow-partial "$tmp/no-contracts.vow" | grep -F 'partial proof  '
sed 's/"error"/"exclude"/' examples/replay/orders.json > "$tmp/map.json"
sed '2s/paid/unknown/g' examples/replay/orders.jsonl > "$tmp/log.jsonl"
replay=(examples/replay/orders.vow "$tmp/map.json" "$tmp/log.jsonl")
"$bin" replay "${replay[@]}" | grep -F '1 matched, 0 disagreed, 1 excluded'
reject 'replay excluded 1 case under --strict' replay --strict --out "$tmp/exports" "${replay[@]}"
test ! -e "$tmp/exports"

# Compile the generated module unchanged, then link the user callbacks.
lake env "$bin" generate --out target/handoff examples/handoff.vow
"$bin" extract --against examples/handoff.vow target/handoff/App_Help_Handoff.lean > "$tmp/recovered.vow"
"$bin" check --strict "$tmp/recovered.vow"
lake env lean -o target/handoff/App_Help_Handoff.olean target/handoff/App_Help_Handoff.lean
lake env bash -c 'LEAN_PATH="$PWD/target/handoff:$LEAN_PATH" lean --run examples/HandoffHost.lean'
