#!/bin/sh
# Native archive for hosts with Z3 on PATH. Proofs also use the host's Lean.
set -eu
name=$1
case "$(uname -s)-$(uname -m):$name" in
  Darwin-arm64:vow-macos-arm64|Linux-aarch64:vow-linux-arm64|Linux-x86_64:vow-native-test) ;;
  *) echo "Unexpected architecture for $name" >&2; exit 1 ;;
esac
stage=$(mktemp -d)
trap 'rm -rf "$stage"' EXIT
app="$stage/$name"
mkdir -p target "$app/bin" "$app/licenses"
cp .lake/build/bin/vow "$app/bin/"
cp "$(lean --print-prefix)"/LICENSE* "$app/licenses/"
cp -R LICENSE lean-toolchain examples "$app/"
.github/bundle-agents.sh "$app"
find Fox -type f -name '*.lean' ! -path 'Fox/CLI/Playground.lean' | while IFS= read -r source; do
  module=${source%.lean}.olean
  mkdir -p "$app/lib/lean/$(dirname "$module")"
  cp ".lake/build/lib/lean/$module" "$app/lib/lean/$module"
done
cat > "$app/vow" <<'LAUNCH'
#!/bin/sh
set -eu
root=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
ELAN_TOOLCHAIN=$(cat "$root/lean-toolchain")
export ELAN_TOOLCHAIN LEAN_PATH="$root/lib/lean"
unset LEAN_SYSROOT
exec "$root/bin/vow" "$@"
LAUNCH
chmod +x "$app/vow"
COPYFILE_DISABLE=1 tar -C "$stage" -czf "target/$name.tar.gz" "$name"
(cd target && shasum -a 256 "$name.tar.gz" > "$name.tar.gz.sha256")
mkdir "$stage/test"
tar xzf "target/$name.tar.gz" -C "$stage/test"
cd "$stage/test/$name"
test "$(./vow --version)" = "$VOW_VERSION"
./vow check --strict --json - < examples/limit.vow | grep -F '"status":"ok"'
./vow replay --exact examples/dispatch/flow.vow examples/replay/dispatch.json examples/replay/dispatch.jsonl
./vow prove --out proof examples/limit.vow
./vow verify examples/limit.vow proof/Shop_Limit.lean
