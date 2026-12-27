#!/bin/sh
set -eu

# Run after lake build on the Ubuntu x86-64 runner.
name=vow-linux-x86_64
mkdir -p target
stage=$(mktemp -d)
trap 'rm -rf "$stage"' EXIT

# Check the packer before running it, including on repeat local builds.
if [ ! -f target/wrappe-linux ]; then
  curl -fsSL --retry 3 https://github.com/Systemcluster/wrappe/releases/download/v1.0.7/wrappe-linux -o target/wrappe-linux
fi
if [ ! -f target/wrappe-LICENSE ]; then
  curl -fsSL --retry 3 https://raw.githubusercontent.com/Systemcluster/wrappe/v1.0.7/LICENSE -o target/wrappe-LICENSE
fi
sha256sum --check <<'SUMS'
2a9e29cc1cfa33e7c3f73f510fae5285880697a1d2fc8f619782abd4f6363e86  target/wrappe-linux
d58ac9ac6ec1e81f7028f5dbce0fa252dae0ee540dd970c929b7dfd18d3589c3  target/wrappe-LICENSE
SUMS
chmod +x target/wrappe-linux

app="$stage/vowfox"
runtime="$app/runtime"
lib="$runtime/lib/lean"
prefix=$(lean --print-prefix)
mkdir -p "$runtime/bin" "$lib/Fox" "$app/licenses"
# Strip the compiled program, never the Lean objects used for proofs.
strip -o "$app/vow" .lake/build/bin/vow
cp "$(command -v z3)" "$runtime/bin/"
# Stage only current modules, preserving their Lean import paths.
find Fox -type f -name '*.lean' ! -path 'Fox/CLI/Playground.lean' | while IFS= read -r source; do
  module=${source%.lean}.olean
  install -Dm644 ".lake/build/lib/lean/$module" "$lib/$module"
done
cp LICENSE lean-toolchain "$app/"
cp "$prefix"/LICENSE* "$app/licenses/"
cp /usr/share/doc/z3/copyright "$app/licenses/Z3"
cp target/wrappe-LICENSE "$app/licenses/Wrappe"

pack() {
  target/wrappe-linux --unpack-target local --verification checksum --show-information none \
    --compression 12 "$app" vow "target/$1"
  (cd target && sha256sum "$1" > "$1.sha256")
}

# Checking and replay only need the native program and solver. The
# compact archive also carries the Fox modules for a local Lean install.
pack "$name"
# Keep the examples archive compatible with existing download links.
mkdir "$stage/$name"
cp "target/$name" "$stage/$name/vow"
cp -R examples LICENSE lean-toolchain "$app/licenses" "$stage/$name/"
.github/bundle-agents.sh "$stage/$name"
tar -C "$stage" -czf "target/$name.tar.gz" "$name"
(cd target && sha256sum "$name.tar.gz" > "$name.tar.gz.sha256")

# Keep an offline option for users who cannot install a compiler.
cp "$prefix/bin/lean" "$runtime/bin/"
cp "$prefix"/lib/lean/libInit_shared.so "$prefix"/lib/lean/libleanshared*.so "$lib/"
# Lean needs the private and server data and interpreter code for imports.
# No Lake, headers, sources or static libraries are needed to check proofs.
(
  cd "$prefix/lib/lean"
  find Init Lean Std -type f \( -name '*.olean' -o -name '*.olean.private' \
    -o -name '*.olean.server' -o -name '*.ir' \) -exec cp --parents -t "$lib" {} +
  cp Init.olean* Lean.olean* Std.olean* Init.ir Lean.ir Std.ir "$lib/"
)
pack "$name-full"
