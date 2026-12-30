# Run a checked Vowfox process

One `vowfox-run` binary reads one policy at startup and answers a stream of independent turns. The policy is data. The same binary serves different processes without compiling customer code.

## Try a deadline

Every v0.3.0 archive contains both executables. In an unpacked release, skip the build and use `./vowfox`, `./vowfox-run` and `examples/deadline.fox`. In a source checkout, run `lake build` first and use a recent stable Rust compiler.

```sh
cargo build --manifest-path runtime/Cargo.toml --release --locked
.lake/build/bin/vowfox pack docs/examples/deadline.fox > deadline.turn &&
  runtime/target/release/vowfox-run deadline.turn <<'EOF'
{"state":"fresh","event":"Desk.Ask"}
{"state":"Waiting","fields":{"attempt":1},"ageMs":300000,"event":"Desk.Retry"}
{"state":"Waiting","fields":{"attempt":1},"ageMs":300001,"event":"Desk.Retry"}
EOF
```

The second and third lines try the same retry a millisecond apart.

| Elapsed | Result | Ordered work |
| --- | --- | --- |
| 300000 ms | Retry commits. Attempt 2 has 1 ms left. | `AI.Cancel`, `AI.Draft` |
| 300001 ms | Expiry moves the ticket to `Queued`. Retry is refused with `Closed`. | `AI.Cancel`, `People.Assign` |

**Read the whole reply even on refusal.** The top-level `decision` describes the last answer. The final state, stack, age and `requests` reflect every answer, including any earlier expiry.

## Bind a plan to a source proof

The CLI checks full route coverage before exporting. A plain export calls the checker. For a release, stage a fresh candidate and recheck its exact bytes with the certificate from the same checkout.

```sh
set -eu
stage=$(mktemp -d)
src=docs/examples/deadline.fox
lake exe vowfox prove --strict --out "$stage/proofs" "$src"
.lake/build/bin/vowfox pack "$src" > "$stage/deadline.turn"
lake exe vowfox pack "$src" --proof "$stage/proofs/Support_Deadline.lean" --against "$stage/deadline.turn"
```

Only deploy the compared file from a successful run. The comparison includes the trailing newline. A changed reason, rule, timer or byte of whitespace fails. Store the approved plan with the exact source, dependencies, proof and tool revision. The runtime trusts its input path. It cannot authenticate an altered plan. A process name or the wire version alone cannot identify the approved business rules.

The Lean theorem `Generated.compiledExecution` relates the compiled source and the prepared Lean machine. The JSON codec and Rust evaluator are tested separately. The current proof template differs from v0.2.0. Preserve historical proof families and their original verifier. Regenerate complete families in a fresh directory when upgrading.

## Integrate a host

Start `vowfox-run PATH.turn` once. Write a UTF-8 JSON object and a newline to stdin. Read one flushed JSON object from stdout. Repeat in order. A line can belong to any case using the loaded policy.

- Supply the current `state`, `fields` and `stack`. Start at `fresh`. The stack lists saved states with the most recent first. For an empty record or stack you may omit `fields` or `stack`.
- Send `event` as a port name, or as `{"port":"Agent.Ready","fields":{"attempt":1}}` for a port with fields. Use `"wake"` to check for expiry and `"undo"` where enabled. The internal `after` event belongs to the interpreter.
- Supply `ageMs` as a nonnegative integer for timed states. For later turns add time elapsed since the previous turn to the returned `ageMs`. A change of stage resets the age, even if a later answer moves back to the original stage. A same-stage retry preserves it.
- Schedule the next wake using the returned `wakeInMs` when present and non-null. Expiry runs once before the input when `ageMs` exceeds the deadline. The host owns the clock, scheduling, persistence and delivery of work.
- Preserve exact integers. Use fixed-scale decimal strings such as `"10.00"` to avoid losing trailing zeros in floating-point clients. Choice values use their labels. Keys use ASCII letters, digits and `_@.-`.

Successful replies follow `vowfox decide` without CLI metadata or explanations. A malformed line returns `{"error":"..."}` and leaves the stream open. This reply supplies no replacement frame or work. At EOF the status is 1 if any line failed, otherwise 0. Business refusals are successful decisions. Startup or I/O failures use stderr and status 2.

## Scope and trust

Deploy the checked `vowfox.turn/1` artifact from your build. A plan describes one decision process. Journals and flows need other interfaces. The runner validates the version, schemas, references, route coverage and expression shapes at startup. It checks a unique matching rule at execution. It accepts plans with at most 127 nested JSON containers and decimal scales from 1 through 100,000.

The runner trusts the artifact's provenance and the frame supplied by the host. A valid state invariant alone cannot show that a caller reached that state legitimately. The Lean proofs cover the reference semantics. The independent Rust reader and interpreter are tested against that reference. They have no proof of equivalence. Hosts accepting external data should set suitable request size limits before writing to the pipe.

## Try a change against recorded inputs

The [worked examples](examples/) include an Integr8sCode cancellation race. The same typed adapter replays five recorded scenarios and changes the result of the race when the policy changes. The example runs locally without a service, message bus or database.

## Build and verification

```sh
cargo test --manifest-path runtime/Cargo.toml --locked
python3 runtime/tests/compare.py .lake/build/bin/vowfox runtime/target/release/vowfox-run
python3 runtime/tests/execution.py .lake/build/bin/vowfox runtime/target/release/vowfox-run
```

Run those commands from the same project root. The Python checks need Python 3.11 or later and the built CLI and runner. The runtime binary uses the target system libraries. The build profiled on Linux x86-64 uses glibc and libgcc_s.

When distributing a binary include the [project license](../LICENSE), the [dependency notices](THIRD_PARTY.txt) and the standard library notices from the corresponding Rust toolchain at `$(rustc --print sysroot)/share/doc/rust/COPYRIGHT-library.html`.
