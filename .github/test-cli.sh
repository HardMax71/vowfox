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

# The bank transfer tutorial deliberately leaves some outcomes unspecified.
shopt -s globstar
for file in examples/**/*.vow; do
  case "$file" in
    examples/credit.vow|examples/dispatch/types.vow|examples/upgrade/map.vow|examples/rates/upgrade.vow) continue ;;
  esac
  "$bin" check --strict "$file"
done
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
reject 'error[coverage]' generate --out "$tmp/app" "$tmp/no-contracts.vow"
test ! -e "$tmp/app/App_Shop_Limit.lean"
lake env "$bin" prove --allow-partial --out "$tmp/proof" "$tmp/no-contracts.vow" | grep -F 'partial proof  '
lake env "$bin" generate --allow-partial --out "$tmp/app" "$tmp/no-contracts.vow" | grep -F '0/3 routes'
reject 'error[coverage]' verify "$tmp/no-contracts.vow" "$tmp/proof/Shop_Limit.lean"
reject 'error[coverage]' verify --strict "$tmp/no-contracts.vow" "$tmp/app/App_Shop_Limit.proof.lean"

cp -r examples/dispatch "$tmp/dispatch"
sed -i '/^contracts complete/,$d' "$tmp/dispatch/sale.vow"
for action in prove generate; do
  reject 'Shipping.Sale: incomplete step contracts' "$action" --out "$tmp/partial" "$tmp/dispatch/flow.vow"
done
cp examples/dispatch/sale.vow "$tmp/dispatch"
lake env "$bin" prove --out "$tmp/flow" "$tmp/dispatch/flow.vow"
lake env "$bin" generate --strict --out "$tmp/flow-app" "$tmp/dispatch/flow.vow"

# Rebuild only from typed evidence and the current inputs. A failure must
# never trigger a fallback to Z3 or run Lean on a supplied file.
(
  export LEAN_PATH="$(lake env printenv LEAN_PATH)"
  mkdir "$tmp/trap"
  printf '#!/bin/sh\ntouch "%s/called"\nexit 1\n' "$tmp" > "$tmp/trap/z3"
  chmod +x "$tmp/trap/z3"
  export PATH="$tmp/trap:$PATH"
  "$bin" verify --allow-partial "$tmp/no-contracts.vow" "$tmp/proof/Shop_Limit.lean" | grep -F '0/3 routes'
  "$bin" verify --allow-partial "$tmp/no-contracts.vow" "$tmp/app/App_Shop_Limit.proof.lean" | grep -F 'partial proof'
  "$bin" verify "$tmp/dispatch/flow.vow" "$tmp/flow/Dispatch-Flow.lean"
  "$bin" verify --strict "$tmp/dispatch/flow.vow" "$tmp/flow-app/App_Dispatch_Flow.proof.lean"
  echo '// changed library' >> "$tmp/dispatch/types.vow"
  reject 'stale or changed artifact' verify "$tmp/dispatch/flow.vow" "$tmp/flow/Dispatch-Flow.lean"
  printf '\n#eval IO.FS.writeFile "%s/ran" "unexpected"\n' "$tmp" >> "$tmp/app/App_Shop_Limit.lean"
  reject 'stale or changed artifact' verify --allow-partial "$tmp/no-contracts.vow" "$tmp/app/App_Shop_Limit.proof.lean"
  proof="$tmp/proof/Shop_Limit.lean"
  printf '\n#eval IO.FS.writeFile "%s/ran" "unexpected"\n' "$tmp" >> "$proof"
  reject 'stale or changed artifact' verify --allow-partial "$tmp/no-contracts.vow" "$proof"
  sed -i '1s/\[\[\]/[[123]/' "$proof"
  reject 'invalid witness' verify --allow-partial "$tmp/no-contracts.vow" "$proof"
  sed -i '1c-- vow evidence []' "$proof"
  reject 'incomplete evidence' verify --allow-partial "$tmp/no-contracts.vow" "$proof"
  test ! -e "$tmp/ran"
  test ! -e "$tmp/called"
)

# A payment may still commit after the shipment request is deleted.
head -1 examples/replay/orders.jsonl > "$tmp/paid.jsonl"
sed 's/ emit Warehouse.Ship(order)//' examples/replay/orders.vow > "$tmp/unshipped.vow"
reject 'ShipOnPayment' check "$tmp/unshipped.vow"
sed -i '/^contracts complete/,$d' "$tmp/unshipped.vow"
reject 'observed []' replay --strict "$tmp/unshipped.vow" examples/replay/orders.json "$tmp/paid.jsonl"
sed 's/"error"/"exclude"/' examples/replay/orders.json > "$tmp/map.json"
sed '2s/paid/unknown/g' examples/replay/orders.jsonl > "$tmp/log.jsonl"
replay=(examples/replay/orders.vow "$tmp/map.json" "$tmp/log.jsonl")
"$bin" replay "${replay[@]}" | grep -F '1 matched, 0 disagreed, 1 excluded'
reject 'replay excluded 1 case under --strict' replay --strict --out "$tmp/exports" "${replay[@]}"
test ! -e "$tmp/exports"

# The loan log records decisions but has no ledger observations.
reject '2932 matched, 843 disagreed, 0 excluded' replay examples/replay/loans.{vow,json,jsonl}
grep -F 'no request list recorded for 11728 events in matching cases' "$tmp/log"

# Filtering tied cases can hide a disagreement earlier in the case.
reject '0 matched, 100 disagreed, 0 excluded' replay examples/replay/invitations.{vow,json,jsonl}
grep -F '100 × Started / Editor.Invite' "$tmp/log"
sed 's/"ordered"/"exclude"/' examples/replay/invitations.json > "$tmp/exclude.json"
reject '0 matched, 2 disagreed, 98 excluded' replay --strict \
  examples/replay/invitations.vow "$tmp/exclude.json" examples/replay/invitations.jsonl
grep -F '98 × excluded tied timestamps' "$tmp/log"

# Recheck the exported decisions, including the timer before a late stop.
fulfillment=(examples/replay/fulfillment.vow examples/replay/fulfillment.json)
"$bin" replay --strict --out "$tmp/fulfillment" "${fulfillment[@]}" examples/replay/fulfillment.jsonl |
  grep -F '8 matched, 0 disagreed, 0 excluded, 2 duplicate'
exported="$tmp/fulfillment/Orders_Fulfillment.replay.vow"
"$bin" check --strict "$exported" | grep -F '8 examples passed'
grep -F 'emit Desk.Investigate(order = "D", attempt = 1) then Refunding' "$exported"

# A refund with the wrong amount must fail even when the outcome matches.
sed 's/"Payments.Refund","fields":{"order":"B","amount":19.99/"Payments.Refund","fields":{"order":"B","amount":10.00/' \
  examples/replay/fulfillment.jsonl > "$tmp/short.jsonl"
reject 'amount = 10.00)], observed [Payments.Refund(order = "B", amount = 19.99)]' \
  replay --strict "${fulfillment[@]}" "$tmp/short.jsonl"
sed 's/"outcome":"reject WrongAttempt"/"outcome":"Refunding"/' \
  examples/replay/fulfillment.jsonl > "$tmp/stale.jsonl"
reject 'Depot.Stopped, expected Refunding, observed reject WrongAttempt' \
  replay --strict "${fulfillment[@]}" "$tmp/stale.jsonl"
sed 's/"outcome":"reject WrongAmount",//' examples/replay/fulfillment.jsonl > "$tmp/missing.jsonl"
reject 'missing outcome for refunded' replay --strict "${fulfillment[@]}" "$tmp/missing.jsonl"
sed 's/"missing": "error"/"missing": "exclude"/' examples/replay/fulfillment.json > "$tmp/skip.json"
reject 'replay excluded 1 case under --strict' replay --strict \
  examples/replay/fulfillment.vow "$tmp/skip.json" "$tmp/missing.jsonl"

# Compile the generated module unchanged, then link the user callbacks.
lake env "$bin" generate --out target/handoff examples/handoff.vow
"$bin" extract --against examples/handoff.vow target/handoff/App_Help_Handoff.lean > "$tmp/recovered.vow"
"$bin" check --strict "$tmp/recovered.vow"
lake env lean -o target/handoff/App_Help_Handoff.olean target/handoff/App_Help_Handoff.lean
lake env bash -c 'LEAN_PATH="$PWD/target/handoff:$LEAN_PATH" lean --run examples/HandoffHost.lean'
