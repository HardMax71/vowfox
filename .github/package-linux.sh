#!/bin/sh
set -eu

# Run after lake build on the Ubuntu x86-64 runner.
name=vow-linux-x86_64
mkdir -p target
stage=$(mktemp -d)
trap 'rm -rf "$stage"' EXIT
dir="$stage/$name"
mkdir -p "$dir/bin" "$dir/lib/lean/Fox" "$dir/licenses"
cp .lake/build/bin/fox "$dir/bin/"
cp "$(command -v z3)" "$dir/bin/"
cp .lake/build/lib/lean/Fox/*.olean "$dir/lib/lean/Fox/"
cp -R examples LICENSE lean-toolchain "$dir/"
cp "$(lean --print-prefix)"/LICENSE* "$dir/licenses/"
cp /usr/share/doc/z3/copyright "$dir/licenses/Z3"
cat > "$dir/vow" <<'SH'
#!/bin/sh
set -eu
root=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
export PATH="$root/bin:$PATH"
export LEAN_PATH="$root/lib/lean"
export ELAN_TOOLCHAIN="$(cat "$root/lean-toolchain")"
exec "$root/bin/fox" "$@"
SH
chmod +x "$dir/vow"
tar -C "$stage" -czf "target/$name.tar.gz" "$name"
cd target
sha256sum "$name.tar.gz" > "$name.tar.gz.sha256"
