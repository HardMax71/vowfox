# Running and adding tests

Run from the repository root with the pinned Lean toolchain and Z3. The compiled drivers discover files each time they run. Adding a suite requires no import list or CI matrix edit.

For a new verification result, follow the [theorem reuse workflow](../CONTRIBUTING.md). The optional [CSLib experiment](../scientific-guide/uncertainty/cslib/) has a separate runner because it uses an external Lean library.

```sh
lake exe cache get Mathlib.Data.Rat.Floor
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

For an independent proof module under `Fox/`, use `lake query -q Fox:modules` to check discovery. The [proof workflow](../CONTRIBUTING.md#reviewing-proof-reuse) checks compiled modules independently of the test suite names.

The [runtime commands](../runtime/README.md#build-and-verification) run the Python regression suite. [Package tests](PackageTests/Package.lean) compare the distributed binaries and run the [protocol transcripts](../runtime/protocol/) with an empty search path, including a worker without the supporting tools. Tests that mutate a particular fixture still identify the input and the expected result in their own source.

## Which repetitions are intentional?

The [expression reader study](../scientific-guide/uncertainty/expression-elaboration.md) prompted a comparison of the tests before and after removing repeated work. Both runs discovered the same 39 proof suites and 36 process examples. These counts describe the audit and can change as files are added.

| Layer | What the audit established |
| --- | --- |
| Lean | Three declarations had two `#print axioms` checks each. Keeping one per declaration and adding the reader and predicate proofs increased the distinct declarations inspected from 142 to 144. |
| Certificates | The review step, dispatch sale, dispatch pack and countdown proofs matched the independently generated examples byte for byte. [Flow tests](ProofTests/Flows.lean) still check each composition, corrupt the graph evidence and publish a complete nested bundle. The CLI separately tests imports and stale output. |
| Application and history | Successful emission already runs normalisation. The remaining standalone checks cover special names, collisions and rounding. The guarded history cycle now checks both the exact path count and the impossible continuation in one place. |
| Runtime | [Comparison](../runtime/tests/compare.py) keeps all case steps, including repeats. A generated variation can be skipped only after identical JSON has appeared for that plan. Separate stream and journal tests keep their sequences intact. |
| Packaging and documentation | Each binary replays the same protocol under different installation conditions. The TypeScript example consumes the published cases independently. Browser checks vary the page, viewport and colour scheme. |

Both comparisons agreed with the previous executable on 60 plans. Removing 7,043 repeated generated inputs reduced the decision batches from 17,368 to 10,325 requests. Invalid inputs are compared by diagnostic code and severity. The other 12 plans check flow or history startup.

To check the reduction independently, we captured each batch in the Python debugger just before `decide`. We compared `sorted(set(raw.splitlines()))` per plan and the ordered pairs in `inputs` with a non-null expectation. Both comparisons matched exactly for all 48 decision plans, covering 10,051 distinct plan and request combinations and all 1,450 case steps. The remaining repetitions include deliberate case steps and fixed controls. These figures measure inputs to one test. They do not measure line coverage or total suite time.

A text scan also found repeated blocks in timer tests, migration pairs and example data. Small changes in a bound, an expected outcome or the caller can be the point of a test. Keep those cases unless the same assertion is exercised at the same boundary.
