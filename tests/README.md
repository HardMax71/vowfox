# Running and adding tests

Run from the repository root with the pinned Lean toolchain and Z3. The compiled drivers discover files each time they run. Adding a suite requires no import list or CI matrix edit.

For a new verification result, follow the [theorem reuse workflow](../CONTRIBUTING.md). The optional [CSLib experiment](../scientific-guide/uncertainty/cslib/) has a separate runner because it uses an external Lean library.

```sh
lake build vowfox tests cli-tests
lake test -- --list
lake test -- numeric
lake test -- example/dispatch/pack
lake test
lake env .lake/build/bin/cli-tests --list
lake env .lake/build/bin/cli-tests nested
lake env .lake/build/bin/cli-tests
```

[Lake's test driver](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/) runs the proof driver. Lake's library globs build shared helpers. The drivers run each discovered Lean suite in a separate `lean --run` process. A compilation error or a failing entry point fails the suite.

| Location | Discovery and execution |
| --- | --- |
| `tests/ProofTests/` | Every `.lean` file, including subdirectories. Define `main : IO Unit` or `main : IO UInt32`. |
| `tests/CLITests/` | Every `.lean` file. Import `TestSupport.CLI` to use the CLI harness. The MCP suite also needs `uv`. |
| `tests/PackageTests/` | Every `.lean` file. Use `lake env .lake/build/bin/cli-tests --package --list` to list them. Omit `--list` to run them after building the release archives with `VOWFOX_PACKAGE` and `VOWFOX_VERSION` set. |
| `tests/TestSupport/` | Shared Lean modules. Rebuild the drivers after changing helpers. |
| `docs/examples/` | The proof driver checks certificates for every parsed process. The CLI suite also checks flows and the expected diagnostics for libraries, migration files and the deliberately partial credit example. |
| `tests/cases/` and `runtime/examples/` | The runtime comparison collects `.fox` files recursively alongside `docs/examples/`. |
| `runtime/tests/` | Each Python script gets the CLI path. Files and directories beginning with `_` or `.` are helpers. |
| `runtime/protocol/` | The standard, proofs and standalone worker executables replay each `*.requests.jsonl` against the matching source and compare `*.replies.jsonl`. |
| `scientific-guide/uncertainty/` | `bash scientific-guide/uncertainty/check.sh` checks the top-level Lean files and runs the top-level Python studies. It also runs the edition experiment with its own inputs. |

A test in `ProofTests/Orders/Cancel.lean` has the name `orders/cancel`. List output is sorted. Duplicate names, names starting with a dash and empty suite directories fail discovery. The CI matrices use the same lists. Process examples retain the relative path and case under `example/`.

A minimal Lean suite can check a theorem or run a command.

```lean
import Fox.Equivalence.Delivery

open Fox.Equivalence.Composition

#guard (project "Pack" []).isEmpty

def main : IO Unit := do
  let queue : List Fox.Flow.Delivery := [("Desk", {tag := "Sale"}), ("Pack", {tag := "Prepare"})]
  unless (project "Pack" queue).map (·.tag) == ["Prepare"] do
    throw (IO.userError "unexpected delivery")
```

[Binding](CLITests/Binding.lean) checks startup against changed plans, edited certificates and missing dependencies. [The stream tests](../runtime/tests/lines.py) exercise framing, recovery, simultaneous wakes and journal edits through the executable.

The [runtime commands](../runtime/README.md#build-and-verification) run the Python regression suite. [Package tests](PackageTests/Package.lean) compare the distributed binaries and run the [protocol transcripts](../runtime/protocol/) with an empty search path, including a worker without the supporting tools. Tests that mutate a particular fixture still identify the input and the expected result in their own source.
