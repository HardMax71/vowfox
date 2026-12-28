#!/usr/bin/env bash
# Compile and run the suites with each target's own toolchain.
set -euo pipefail

target=${1:-all}
case "$target" in
  python|scala|rust|all) ;;
  *) echo "usage: $0 [python|scala|rust|all]" >&2; exit 2 ;;
esac
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mapfile -t sources < <(find docs/examples tests/codegen -name '*.fox' | sort |
  xargs grep -El '^module[[:space:]]' | grep -vE '^docs/examples/(approvals|billing|printing|queue)\.fox$')
mkdir "$out/random"
lake env lean --run tests/codegen/Random.lean "$out/random" 30
sources+=("$out"/random/*.fox)
echo "checking ${#sources[@]} processes for $target"
lake env lean --run tests/codegen/Render.lean "$out" "$target" "${sources[@]}"
folders=("$out/current" "$out/previous")
check_count() {
  local files=("$@")
  test "${#files[@]}" -eq "${#sources[@]}"
}
check_count "$out"/*/App_*.lean

if [[ $target == rust || $target == all ]]; then
  check_count "$out"/*/test_App_*.rs
  check_count "$out"/*/App_*.rs
  check_count "$out"/*/types_App_*.rs
  cp tests/codegen/invalid.rs "$out/"
  (
    cd "$out"
    cat >Cargo.toml <<'TOML'
[package]
name = "vowfox-check"
version = "0.1.0"
edition = "2024"
[dependencies]
num-bigint = "0.4"
[lib]
path = "lib.rs"
TOML
    for path in */App_*.rs; do
      name=$(basename "$path" .rs)
      if [[ $path == previous/* ]]; then name="previous_$name"; fi
      printf '#[path = "%s"] pub mod %s;\n' "$path" "${name,,}"
    done >lib.rs
    echo '#[cfg(test)] mod invalid;' >>lib.rs
    export RUSTFLAGS=-Dwarnings
    cargo clippy --all-targets -- -D warnings
    cargo test --lib --quiet
  )
fi

if [[ $target == scala || $target == all ]]; then
  check_count "$out"/*/App_*.scala
  check_count "$out"/*/types_App_*.scala
  check_count "$out"/*/Test_App_*.scala
  if [[ -z ${SCALA3_CP:-} ]]; then
    cat >"$out/pom.xml" <<'XML'
<project>
  <modelVersion>4.0.0</modelVersion>
  <groupId>vowfox</groupId><artifactId>checks</artifactId><version>1</version>
  <dependencies><dependency>
    <groupId>org.scala-lang</groupId><artifactId>scala3-compiler_3</artifactId>
    <version>3.6.3</version>
  </dependency></dependencies>
</project>
XML
    (cd "$out" && mvn -q -B org.apache.maven.plugins:maven-dependency-plugin:3.8.1:build-classpath \
      -Dmdep.outputFile=classpath)
    export SCALA3_CP=$(cat "$out/classpath")
  fi
  cp tests/codegen/Invalid.scala "$out/current/"
  for folder in "${folders[@]}"; do
    java -cp "$SCALA3_CP" dotty.tools.dotc.Main -classpath "$SCALA3_CP" -Werror \
      -Wunused:all -Wvalue-discard -Wnonunit-statement -Wsafe-init -deprecation -feature -unchecked \
      -d "$folder" "$folder"/*.scala
    for suite in "$folder"/Test_App_*.scala; do
      java -cp "$folder:$SCALA3_CP" "$(basename "$suite" .scala)"
    done
  done
  java -cp "$out/current:$SCALA3_CP" Invalid
fi

if [[ $target == python || $target == all ]]; then
  check_count "$out"/*/App_*.py
  check_count "$out"/*/types_App_*.py
  check_count "$out"/*/rules_App_*.py
  check_count "$out"/*/test_App_*.py
  if grep -nE '\b(isinstance|issubclass|type)\(|__class__|def _|(: |-> |\[)(object|Any)\b' "$out"/*/*.py; then
    echo 'generated Python must be typed, without type checks or underscore functions' >&2
    exit 1
  fi
  PYTHONPATH="$out/current" python3 -Werror tests/codegen/invalid.py
  # Each ignored error must exist, because a wider signature would let broken clients compile.
  cat >"$out/current/bad_calls.py" <<'PY'
import App_Shop_Returns as shop

shop.DeskOpen("4999", 5000)  # type: ignore[arg-type]  # pyright: ignore[reportArgumentType]
shop.DeskOpen(49.5, 5000)  # type: ignore[arg-type]  # pyright: ignore[reportArgumentType]
shop.post(shop.Store(), 1, 0, 0, None)  # type: ignore[arg-type]  # pyright: ignore[reportArgumentType]
shop.post(shop.Store(), "id", 0.0, 0, None)  # type: ignore[arg-type]  # pyright: ignore[reportArgumentType]
shop.post(shop.Store(), "id", 0, 0.5, None)  # type: ignore[arg-type]  # pyright: ignore[reportArgumentType]
shop.post(shop.Store(), "id", 0, 0, "after")  # type: ignore[arg-type]  # pyright: ignore[reportArgumentType]
shop.post(shop.Store(), "id", 0, 0, shop.Pending(4999, 5000))  # type: ignore[arg-type]  # pyright: ignore[reportArgumentType]
PY
  tools=(uv run --python 3.13 --with mypy==1.17.1 --with pyright==1.1.414 --with ruff==0.17.8)
  for folder in "${folders[@]}"; do
    cd "$folder"
    echo '{"typeCheckingMode": "strict", "pythonVersion": "3.10", "enableTypeIgnoreComments": false,
      "reportUnnecessaryTypeIgnoreComment": true}' >pyrightconfig.json
    "${tools[@]}" python -Werror -m unittest discover
    "${tools[@]}" mypy --strict --warn-unreachable --disallow-any-expr --python-version 3.10 ./*.py
    "${tools[@]}" pyright --warnings --project . ./*.py
    "${tools[@]}" ruff check --isolated --target-version py310 \
      --extend-select ANN,B,I,RUF,SIM,UP ./*.py
  done
fi
