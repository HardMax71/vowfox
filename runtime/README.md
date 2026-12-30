# Call one decision from any language

In v0.4.0 the application opens one local worker and calls `decide` for each event. The worker runs the compiled Lean evaluator. It remembers the approved rules between calls. Your service owns case state, credentials, clocks, delivery IDs, and requests to other systems. There is no daemon, scheduler, database or generated application handler.

**Upgrading from v0.3.1.** Vowfox v0.4.0 uses `vowfox.turn/3`. All earlier bundles require repacking, including ordinary policies. Version 2 could miss a parenthesised local safety assertion when checking a nested flow. Recheck the approved sources, reprove affected flows, and use [the comparison below](#bind-a-plan-to-a-source-proof) before deployment. An old bundle fails before `--ready`. The format is a compatibility check. It cannot authenticate a hand-edited file. Keep the executable and approved bundle together.

## Try the same retry a millisecond apart

From an unpacked release run the commands below. In a source checkout run `lake build`, use `.lake/build/bin/vowfox` and prefix `examples/` with `docs/`.

```sh
./vowfox pack examples/deadline.fox > deadline.turn &&
  ./vowfox run deadline.turn <<'EOF'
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

Deploy only the compared bytes from a successful run. This comparison includes the trailing newline. Protect the file against replacement. **The bundle contains all source text**, including comments, examples and imports.

## Check the policy when opening it

The source checkout adds an optional startup check to the v0.4.0 workflow. Continue the commands above in the same shell.

```sh
proof="$stage/proofs/Support_Deadline.lean"
plan="$stage/deadline.turn"
lake exe vowfox describe --proof "$proof" "$plan"
lake exe vowfox run --ready --proof "$proof" "$plan" <<'EOF'
{"state":"Waiting","fields":{"attempt":1},"ageMs":300001,"event":"Desk.Retry"}
EOF
```

`run --ready --proof` prints `{"ready":true,"sourceCertified":true}` only after it has compared the exact plan, reconstructed the closed source set and checked fresh Lean proofs against the supplied certificates. Keep the participant proofs beside a linked flow's root certificate. The worker reads supplied certificates as data. It runs Lean on its own reconstruction. Use the proofs archive with its specified Lean toolchain or run inside `lake env`. Replay uses saved solver evidence. No solver or Lean subprocess runs per decision.

A failed check stops startup. Never fall back to ordinary mode on failure. With an already approved, protected bundle, plain `run --ready` checks the format and loads the policy without Lean. It prints `{"ready":true}`. Both modes use the same in-memory policy throughout the session. Replacing a file has no effect on a running worker.

Pin the approved certificate and its dependencies, the worker and the toolchain. A different valid certificate and matching plan can pass too. `sourceCertified` establishes the check that ran, without authenticating who approved a policy or the case data. The bundle stays at `vowfox.turn/3`. The new proof template requires a fresh `prove --strict` or `recertify --out fresh FILE.fox OLD.lean` on the same approved inputs.

The [certificate contract](../Fox/Portable/DecisionProof.lean) covers the policy loaded from the checked syntax. See [the evidence and limits](../scientific-guide/uncertainty/decision-interface.md) for what follows for each reply. In particular a service must preserve the identity and provenance of a checkpoint.

### Inspect the interface

`vowfox describe --source FILE.fox` checks the source. `vowfox describe PLAN.turn` inspects the actual plan. Add `--proof CERTIFICATE.lean` before the plan to recheck it. Each returns a `vowfox.interface/1` inventory with the protocol, states, field types, public events and outgoing requests. For flows, consult the checked population sizes, allowed offers and internal links. A declared event may still be refused in the supplied state. The [three callers](clients/) send a request and read the complete reply. Their sources ship in `clients/` in both development archives. The Rust example requires the matching crate from this source checkout.

## Open once, decide many times

Every archive contains `vowfox`, `vowfox.h` and `libvowfox.so` on Linux or `libvowfox.dylib` on macOS. Pass trusted absolute paths to `vowfox_open`. For a proof check use `vowfox_open_verified(executable, bundle, proof)` in C or `Vowfox::open_verified` in Rust. Both openers use the same `decide` call. One handle owns one local subprocess. A call blocks for its reply. Use one caller at a time per handle. A null result is a startup, framing or transport failure. Close the handle and investigate before retrying. No request is automatically retried.

The library writes to the worker through a local [Unix socket pair](https://doc.rust-lang.org/std/os/unix/net/struct.UnixStream.html#sigpipe) so a disconnected worker cannot terminate the host with `SIGPIPE`. On macOS it sets [`SO_NOSIGPIPE`](https://developer.apple.com/library/archive/documentation/System/Conceptual/ManPages_iPhoneOS/man2/setsockopt.2.html) on the writer. It opens no listening socket and leaves the host's signal handlers alone. In a sandbox that denies socket operations, use `vowfox run` directly over standard streams.

```c
#include "vowfox.h"
#include <stdio.h>
int main(int argc, char **argv) {
    if (argc != 3) return 2;
    Vowfox *worker = vowfox_open(argv[1], argv[2]);
    if (!worker) return 1;
    const char *reply = vowfox_decide(worker, "{\"state\":\"fresh\",\"event\":\"Desk.Ask\"}");
    int failed = reply == NULL;
    if (reply) puts(reply);
    vowfox_close(worker);
    return failed;
}
```

Keep the returned string only until the next call or close. Copy it if necessary. [Python's ctypes example](tests/native/client.py) uses the same [C interface](include/vowfox.h). Rust callers can depend on this directory and use [`Vowfox::open` and `decide`](src/lib.rs) directly.

```rust
let mut worker = vowfox::Vowfox::open(executable, bundle)?;
let reply = worker.decide(r#"{"state":"fresh","event":"Desk.Ask"}"#)?;
```

For Scala or any service with standard streams, start `vowfox run PATH.turn` once. Send a UTF-8 JSON object and a newline, flush and read one line. Repeat in order. With plain `--ready` the first line is `{"ready":true}` after loading. For `--proof` require the [verified greeting](#check-the-policy-when-opening-it). The same worker can serve unrelated cases under one policy. Keep stderr separate. For example, with Scala 3 and JDK 17 or later use the following inside a method.

```scala
val worker = new ProcessBuilder(executable, "run", bundle)
  .redirectError(ProcessBuilder.Redirect.INHERIT).start()
val input = worker.outputWriter(java.nio.charset.StandardCharsets.UTF_8)
val output = worker.inputReader(java.nio.charset.StandardCharsets.UTF_8)
def decide(request: String): String =
  require(!request.contains('\n') && !request.contains('\r'))
  input.write(request)
  input.newLine()
  input.flush()
  Option(output.readLine()).getOrElse(throw new java.io.EOFException())
try println(decide("""{"state":"fresh","event":"Desk.Ask"}"""))
finally
  input.close()
  output.close()
  worker.waitFor()
```

A line with `error` is an invalid request and supplies no decision, work or replacement state. With `run` the worker continues after such a line and exits with status 1 at EOF. A business refusal is an ordinary reply. Startup errors exit with status 2. Bound request sizes and worker lifetimes at the service boundary.

## Ordinary process

- Supply the current `state`, `fields` and `stack`. Start at `fresh`. The stack lists saved states with the most recent first. For an empty record or stack you may omit `fields` or `stack`.
- Send `event` as a port name, or as `{"port":"Agent.Ready","fields":{"attempt":1}}` for a port with fields. Use `"wake"` to check for expiry and `"undo"` where enabled. The internal `after` event belongs to the interpreter.
- For an exact reading supply `ageMs` as a nonnegative integer for timed states. For later turns add time elapsed since the previous turn to the returned `ageMs`. A change of stage resets the age, even if a later answer moves back to the original stage. A same-stage retry preserves it.
- Schedule the next wake using the returned `wakeInMs` when present and non-null. Expiry runs once before the input when `ageMs` exceeds the deadline. The host owns the clock, scheduling, persistence and delivery of work.
- Preserve exact integers. Use fixed-scale decimal strings such as `"10.00"` to avoid losing trailing zeros in floating-point clients. Choice values use their labels. Keys use ASCII letters, digits and `_@.-`.

### A bounded clock reading

Vowfox v0.4.0 accepts an inclusive age interval on an ordinary timed frame. The same worker and C function handle this request. Supply exactly one of `ageMs` and `ageRangeMs`.

```json
{"state":"Waiting","fields":{"attempt":1},"ageRangeMs":{"min":299997,"max":300000},"event":"Desk.Retry"}
```

With `deadline.fox` this returns the second attempt, both requests in order, `ageRangeMs` unchanged and `wakeInRangeMs` equal to `{"min":1,"max":4}`. An interval response omits `ageMs` and `wakeInMs`. The next interval starts at zero after a stage change. A null wake range means there is no timer in the final stage. On a subsequent timed call add the lower and upper bounds on elapsed time to the corresponding saved endpoints, or use a tighter justified measurement. If the final stage has no timer, omit the interval on the next call.

A wake hint tells the scheduler when to check again. An early poll can still be inconclusive. If the supplied age covers both 300000 and 300001, `run` returns only `{"error":"inconclusive: ..."}` on that line. `decide --json` reports exit 3. Preserve the previous state and dispatch nothing. To adjudicate a past arrival, recover evidence of its age at the relevant instant. Substituting the current age changes the question. A case that must accept uncertain arrivals needs an explicit business rule for them.

This input assumes one timer and a trustworthy containing interval. Flow `afterMs` and journal history have their existing formats. Exact callers keep their previous reply shape. See [the proof](../Fox/Application/ClockWindow.lean) and [the clock study](../scientific-guide/uncertainty/).

## Journal

A journal accepts either a committed history or a [checkpoint](#resume-a-journal). Send the next command with its id and expected revision. For [printing](../docs/examples/printing.fox) the first two requests are shown below.

```jsonl
{"history":[],"id":"open","revision":0,"event":{"port":"Desk.Start","fields":{"job":"A","total":12}}}
{"history":[{"id":"open","revision":0,"event":{"port":"Desk.Start","fields":{"job":"A","total":12}}}],"id":"c","revision":1,"event":{"port":"Press.Count","fields":{"job":"A","left":8}}}
```

The second reply has revision 2 and a credit of 4 for receipt `c`. Use the returned `history` and `revision` with a fresh id. To correct the count supply `{"port":"correct","fields":{"actor":"Press","receipt":"c","amount":2}}`. For `reverse` omit the amount. For `amend` omit the receipt. A stale revision, duplicate id or unauthorised correction is refused and leaves the book intact. The host authenticates the actor. A repeated transport delivery is the host's responsibility.

### Resume a journal

Vowfox v0.4.0 can skip execution of the old decisions. Add `scope` to the first request above or to a call with an existing committed history. The evaluator checks the history once, processes the current command and returns `checkpoint` in place of `history`. Supply that value unchanged on the next call. The same interface works through `decide`, `run` and `vowfox_decide`.

The following example uses a Python callable `decide(request)` that returns the raw worker reply. It opens a job, records a count, corrects the credit from four to two and retries the original count.

```python
scope = {"caseId": "job-A", "edition": "2026.1"}
saved = {"history": []}
for uid, rev, port, fields in [
    ("open", 0, "Desk.Start", {"job": "A", "total": 12}),
    ("c", 1, "Press.Count", {"job": "A", "left": 8}),
    ("edit", 2, "correct", {"actor": "Press", "receipt": "c", "amount": 2}),
    ("c", 1, "Press.Count", {"job": "A", "left": 8}),
]:
    reply = decide({**saved, "scope": scope, "id": uid, "revision": rev,
                    "event": {"port": port, "fields": fields}})
    if "error" in reply:
        raise ValueError(reply["error"])
    saved = {"checkpoint": reply["checkpoint"]}
assert reply["reason"] == "Duplicate" and reply["revision"] == 3
assert reply["fields"]["left"] == 10 and reply["requests"] == []
```

* Send exactly one of `history` and `checkpoint`. Omit `scope` for the original replay format. To resume, the host must supply its own nonblank `caseId` and `edition` strings each time. Obtain them from the case and deployment records independently of the checkpoint.
* Save the checkpoint, revision and ordered work together. A refusal keeps the prior checkpoint. An `error` has no replacement. A worker restart needs only the matching plan and the saved value. Keep the original log separately for audits, policy comparisons or reconstruction.
* Treat `vowfox.journal/1` as private, opaque data. It contains old command values. Its checksum and source fingerprint (including imports) help catch mix-ups. Anyone able to replace a checkpoint can also replace its checksum. The host must authenticate the stored value, bind the exact approved plan and prevent rollback. An earlier valid checkpoint for the same case will still load.
* A changed edition or source requires a separately reviewed whole migration. Never relabel a checkpoint, reset a case or retry against an empty history after a load error. A restart under the same plan is a different operation from an edition change.

The [continuation theorem](../Fox/Portable/Checkpoint.lean) covers arbitrary subsequent typed commands. The [wire check](../Fox/Portable/CheckpointJson.lean) reloads each new checkpoint and compares the entire book and key dictionary before returning it. Replaying a history validates how the book was reached. Resuming trusts the host to return the checkpoint that was actually saved. [Measurements](../scientific-guide/uncertainty/assessment.md#what-must-survive-a-correction) show where the smaller format starts to help. It still grows with the number of accepted IDs.

## Linked flow

Use one history or [checkpoint](#resume-a-linked-flow) for the whole population. The [dispatch example](../docs/examples/dispatch/flow.fox) shares one bench between two cases.

```jsonl
{"cases":2,"history":[],"case":1,"afterMs":0,"event":{"port":"Sale.Store.Purchase","fields":{"parcel":"A"}}}
{"cases":2,"history":[{"case":1,"afterMs":0,"event":{"port":"Sale.Store.Purchase","fields":{"parcel":"A"}}}],"case":2,"afterMs":0,"event":{"port":"Sale.Store.Purchase","fields":{"parcel":"B"}}}
```

The second purchase is `blocked` until the first parcel is packed. A blocked batch changes no records or history and emits no work. Keep `cases` fixed at a checked population size and use one-based `case` indices. Qualify each event with the full participant alias. The reply gives the selected case's `states` and `records`, the batch's external `requests` and the next `pendingWake`, if any.

`afterMs` is elapsed time for this case since its last commit. Include elapsed time from blocked attempts in the next delay. For an expiry send `Cart.wake` with the appropriate alias and delay before a late external event. When `pendingWake` is present, submit that row with zero delay before other work. Each linked wake is a separate batch. For flow adjustments the checked model uses one-based numeric receipt slots and amounts. Pass both fields, with receipt 0 for `amend` and amount 0 for `reverse`.

### Resume a linked flow

In v0.4.0, add `scope` with two nonblank strings, `populationId` and `edition`, to a history request. Use the same `cases` count and stable case numbering throughout. The evaluator checks the committed prefix and returns one opaque `vowfox.flow/1` checkpoint in place of `history`. Next time send the checkpoint, the same scope from the host and the next input. This works through `decide`, `run` and `vowfox_decide`.

For example, the following calls use the dispatch policy and a Python callable `decide(request)` that returns the raw worker reply. The second case initially has a fresh record. It still has to wait for the first case to release the bench.

```python
scope = {"populationId": "packing-bench-7", "edition": "2026.1"}
saved = {"history": []}
for case, port, parcel, expected in [
    (1, "Sale.Store.Purchase", "A", "commit"),
    (2, "Sale.Store.Purchase", "B", "blocked"),
    (1, "Pack.Warehouse.Packed", "A", "commit"),
    (2, "Sale.Store.Purchase", "B", "commit"),
]:
    reply = decide({**saved, "scope": scope, "cases": 2, "case": case, "afterMs": 0,
                    "event": {"port": port, "fields": {"parcel": parcel}}})
    if "error" in reply:
        raise ValueError(reply["error"])
    assert reply["decision"] == expected
    if expected == "blocked":
        assert reply["checkpoint"] == saved["checkpoint"]
    saved = {"checkpoint": reply["checkpoint"]}
```

* Save the checkpoint with the ordered `requests`, any `pendingWake` and the host's time reference for each case. The `records` in the reply describe only the selected case. The checkpoint covers **all** cases, including undo frames, exact ages and live credits. On `blocked` keep the previous reference time. On `error` there is no replacement.
* When `pendingWake` names a case and event, use that row with `afterMs: 0` for the next call, before any other input. The evaluator checks this priority across the population, including after a worker restart. It owns no timer or storage.
* Keep the checkpoint private and protect it against substitution and rollback. Bind the exact approved plan, edition and ordered case roster independently. The checksum catches accidental damage. A valid older value can still load, and a reordered roster of the same size is invisible to the evaluator. Never merge per-case fragments, change the scope to force a load or migrate only part of the population.

The [continuation proof](../Fox/Portable/FlowCheckpoint.lean) covers arbitrary future inputs after a committed prefix. The [wire check](../Fox/Portable/FlowCheckpointJson.lean) decodes and compares every new checkpoint before returning it. As with journals, the host must establish where the saved value came from. Retain the audit log separately. Use unscoped full histories for `ask`.

## History boundaries and upgrades

For both forms of history pass `[]` only at the start. Save the returned history intact, oldest first, and bind it to the case or population and the approved edition. [Reconstruction](../Fox/Portable/History.lean) accepts only committed entries. Previous work is never returned again by replay of that prefix. An omitted or substituted valid prefix can still represent the wrong case. Protect completeness, ordering and provenance at the service boundary.

Each call with `history` decodes and replays the full prefix. Transport grows with the history, and repeated ledger checks can cost more than linear time. Measure long histories before deploying. An ordinary frame avoids this cost. The host owns atomic persistence, retries and delivery. A migration covers the entire affected population or leaves every case on the original edition.

Use [`migrate --review`](../docs/content/docs/verification/checks/commands.md#review-a-complete-live-population) for a read-only proposal across an independent roster, a reviewed snapshot and the latest snapshot. Ordinary frames need exact ages and complete stacks. A journal needs a checkpoint per case. A linked flow needs one checkpoint for the entire ordered population. Retain the original version on any mismatch or inconclusive result. At publication, the host rechecks that revisions, pending work, clock references and roster still match the approved snapshot.

For [journal comparisons](../docs/content/docs/verification/checks/commands.md#compare-receipt-journals), preserve the original command IDs, revisions, actors and targets. Every proposed checkpoint must reload to the same book and key dictionary. `incompatiblePost` names an old adjustment whose actor the new policy would change. A `witness` instead gives a future sequence from `rootCaseId`. Retry checks are refused posts and stay outside the committed history.

When a [child comparison](../docs/content/docs/verification/checks/commands.md#replace-a-child-process) succeeds, the review checks the participant records in the complete checkpoint against the local tables. Keep the public offers, internal deliveries and capacity limits with the review. A new caller can invalidate the result by sending a different value through a link. The application still calls the same evaluator.

For [timed flows](../docs/content/docs/verification/checks/commands.md#compare-timed-participants) the reviewer can prove that rewritten participant decisions leave scheduling unchanged. Resume a pending expiry at zero delay before accepting another input, even in a different case. If the review finds a lost wake, replay the review on the original snapshot. A witness excludes the proposed checkpoint.

For ordinary processes the optional [`--entitlements` contract](../docs/content/docs/verification/checks/commands.md#check-a-promised-change) relates specific integer requests across editions. Archive the independently approved text with the result. A failed comparison identifies the case and, for an amount violation, the two values. Keep the deployed plan until the whole population qualifies. The host call and its wire format stay the same.

Keep v0.3.0 with historical standalone files and version 1 bundles. Repack from reviewed sources for version 3. To reuse older solver evidence run `vowfox recertify --out fresh FILE.fox OLD.lean`, then `verify` the new file. This checks exact inputs and a fresh proof. Only the original verifier can establish that a historical file matched its own proof template. If proof obligations have changed, rerun `prove` and review the result.

## Try a change against recorded inputs

The [worked examples](examples/) include an Integr8sCode cancellation race. The same typed adapter replays five recorded scenarios and changes the result of the race when the policy changes. The example runs locally without a service, message bus or database.

## Build and verification

Run from the repository root with Lean, Z3, stable Rust and Python 3.11 or later.

```sh
lake build vowfox Proofs
cargo test --manifest-path runtime/Cargo.toml --locked
cargo build --manifest-path runtime/Cargo.toml --release --locked
python3 runtime/tests .lake/build/bin/vowfox --native runtime/target/release
python3 runtime/tests .lake/build/bin/vowfox
```

Add `--list` to either Python command to inspect its suites. See [test discovery](../tests/README.md) for the file conventions.

For comparison against a previous release, pass that CLI as the second argument to `runtime/tests/compare.py`. Distribute the [project licence](../LICENSE) and the standard library notices from `$(rustc --print sysroot)/share/doc/rust/COPYRIGHT-library.html` with the caller library. Include the [libc notice](libc-LICENSE-MIT) on macOS.
