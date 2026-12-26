#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd target
sha256sum --check vow-linux-x86_64{,.tar.gz,-full}.sha256
test "$(stat -c %s vow-linux-x86_64.tar.gz)" -lt 100000000
tar xzf vow-linux-x86_64.tar.gz -C "$tmp"
cmp vow-linux-x86_64 "$tmp/vow-linux-x86_64/vow"
cp vow-linux-x86_64-full "$tmp/full"
cd "$tmp/vow-linux-x86_64"
isolated() { env -i HOME="$tmp" PATH=/nonexistent "$@"; }
test "$(isolated ./vow --version)" = "$VOW_VERSION"
test "$(isolated "$tmp/full" --version)" = "$VOW_VERSION"
isolated ./vow check --strict examples/{limit,handoff,refund}.vow
isolated ./vow check examples/shared.vow
if isolated ./vow prove examples/limit.vow > "$tmp/missing" 2>&1; then
  exit 1
else
  test "$?" = 3
fi
grep -F "Install $(cat lean-toolchain) with Elan" "$tmp/missing"
# Keep the client out of the source checkout. Only the compact proof needs Lean.
XDG_DATA_HOME="$tmp/.local/share" ./vow prove --out compact examples/limit.vow
test -s compact/Shop_Limit.lean
isolated "$tmp/full" prove --out proof examples/refund.vow
test -s proof/Shop_Returns.lean
# The full build can verify a compact certificate without any host tools.
isolated "$tmp/full" verify examples/limit.vow compact/Shop_Limit.lean
test -s .agents/skills/vowfox/SKILL.md
test -s integrations/vow_mcp.py
isolated ./vow check --strict --json - < examples/limit.vow | grep -F '"status":"ok"'
isolated ./vow replay --exact examples/replay/fulfillment.{vow,json,jsonl}
isolated ./vow replay --exact examples/dispatch/flow.vow examples/replay/dispatch.{json,jsonl}
