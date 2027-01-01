# Call one decision from any language

Start `vowfox run` once and use the [JSON Lines protocol](protocol/). Your application supplies a case and event on stdin and reads a complete decision on stdout. The executable holds the policy in memory between calls. Your service owns case state, credentials, clocks, delivery IDs and external effects.

**After v0.5.0.** The worker requires `vowfox.turn/4`. For −3.5 the three results are now −4 (floor), −3 (ceiling) and −3 (nearest, ties towards positive infinity). Check negative intermediate amounts, prove the approved policy again, then repack it and compare it with the proof. A version 3 plan fails before readiness. The request and reply protocol remains `vowfox.jsonl/1`.

**Moving from the v0.4.0 library.** Vowfox v0.5.0 retires the native library and language clients. Replace the old open call with a persistent subprocess, pass the same request objects and consume the same replies. That release continued to accept `vowfox.turn/3` bundles. For a previously approved and protected plan, deploy just the executable and plan with the required licence notices. Proof-backed startup also needs the evidence, proof modules and Lean.

**Upgrading from v0.3.1.** Vowfox v0.4.0 uses `vowfox.turn/3`. All earlier bundles require repacking, including ordinary policies. Version 2 could miss a parenthesised local safety assertion when checking a nested flow. Recheck the approved sources, reprove affected flows, and use [the comparison below](#bind-a-plan-to-a-source-proof) before deployment. An old bundle fails before `--ready`. The format is a compatibility check. It cannot authenticate a hand-edited file. Keep the executable and approved bundle together.

| Release archive | Use |
| --- | --- |
| Standard | Check, pack, inspect and replay policies. Includes Z3, examples, protocol transcripts and agent tools. |
| `-proofs` | Adds the modules for certificate verification. Install the specified Lean release. |
| `-worker` | Deploy the same executable and licence notices. Supply your own approved `.turn` plan. Use `run` and `describe` without `--proof`. |

## Try the same retry a millisecond apart

From an unpacked standard or proofs archive run the commands below. In a source checkout run `lake build`, use `.lake/build/bin/vowfox` and prefix `examples/` with `docs/`.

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

Vowfox v0.5.0 can check the policy proof before accepting the first request. Continue the commands above in the same shell.

```sh
proof="$stage/proofs/Support_Deadline.lean"
plan="$stage/deadline.turn"
lake exe vowfox describe --proof "$proof" "$plan"
lake exe vowfox run --ready --proof "$proof" "$plan" <<'EOF'
{"state":"Waiting","fields":{"attempt":1},"ageMs":300001,"event":"Desk.Retry"}
EOF
```

`run --ready --proof` prints `{"ready":true,"sourceCertified":true}` only after it has compared the exact plan, reconstructed the closed source set and checked fresh Lean proofs against the supplied certificates. Keep the participant proofs beside a linked flow's root certificate. The worker reads supplied certificates as data. It runs Lean on its own reconstruction. Use the proofs archive with its specified Lean toolchain. In a source checkout, run inside `lake env` so the first Fox package on `LEAN_PATH` belongs to the executable’s own build. A standalone worker refuses proof startup even when launched inside another checkout. Replay uses saved solver evidence. No solver or Lean subprocess runs per decision.

A failed check stops startup. Never fall back to ordinary mode on failure. With an already approved, protected bundle, plain `run --ready` checks the format and loads the policy without Lean. It prints `{"ready":true}`. Both modes use the same in-memory policy throughout the session. Replacing a file has no effect on a running worker.

Pin the approved certificate and its dependencies, the worker and the toolchain. A different valid certificate and matching plan can pass too. `sourceCertified` establishes the check that ran, without authenticating who approved a policy or the case data. Regenerate the certificate with `prove --strict` before packing the new plan.

The [certificate contract](../Fox/Portable/DecisionProof.lean) covers the policy loaded from the checked syntax. See [the evidence and limits](../scientific-guide/uncertainty/decision-interface.md) for what follows for each reply. In particular a service must preserve the identity and provenance of a checkpoint.

### Inspect the interface

`vowfox describe --source FILE.fox` checks the source. `vowfox describe PLAN.turn` inspects the actual plan. Add `--proof CERTIFICATE.lean` before the plan to recheck it. Each returns a `vowfox.interface/1` inventory with the protocol, states, field types, public events and outgoing requests. For flows, consult the checked population sizes, allowed offers and internal links. A declared event may still be refused in the supplied state. The `wireFormat` field identifies the conversation as `vowfox.jsonl/1`. The `protocol` field selects `ordinary`, `journal` or `flow`. The plan format, inventory format and business edition serve separate purposes.

## Open once, decide many times

1. Start `vowfox run --ready PLAN.turn` with a protected plan or use the [proof-backed startup](#check-the-policy-when-opening-it). Require the correct greeting for the selected mode. Omit `--ready` to suppress the greeting.
2. Write one UTF-8 JSON object followed by LF to stdin, flush, and read one complete line from stdout. Keep stderr separate. Serialise calls on each stream. The worker can serve unrelated cases under one policy.
3. Save the complete result and ordered work. A refusal can follow a committed expiry. An `error` supplies no replacement. An interrupted or malformed reply requires host recovery before retrying.
4. Close stdin at shutdown. The worker exits 0 after a clean stream, 1 if any row produced an error, and 2 on startup failure. Bound request sizes and worker lifetimes at the service boundary.

Run the [conformance transcripts](protocol/) against your integration. The same files ship under `protocol/` in the standard and proofs archives in this build. For example, from a source checkout after building, run

```sh
set -eu
work=$(mktemp -d)
v=.lake/build/bin/vowfox
"$v" pack docs/examples/deadline.fox > "$work/plan.turn"
"$v" run "$work/plan.turn" < runtime/protocol/deadline.requests.jsonl > "$work/replies.jsonl"
diff -u runtime/protocol/deadline.replies.jsonl "$work/replies.jsonl"
```

## Ordinary process

- Supply the current `state`, `fields` and `stack`. Start at `fresh`. The stack lists saved states with the most recent first. For an empty record or stack you may omit `fields` or `stack`.
- Send `event` as a port name, or as `{"port":"Agent.Ready","fields":{"attempt":1}}` for a port with fields. Use `"wake"` to check for expiry and `"undo"` where enabled. The internal `after` event belongs to the interpreter.
- For an exact reading supply `ageMs` as a nonnegative integer for timed states. For later turns add time elapsed since the previous turn to the returned `ageMs`. A change of stage resets the age, even if a later answer moves back to the original stage. A same-stage retry preserves it.
- Schedule the next wake using the returned `wakeInMs` when present and non-null. Expiry runs once before the input when `ageMs` exceeds the deadline. The host owns the clock, scheduling, persistence and delivery of work.
- Preserve exact integers. Use fixed-scale decimal strings such as `"10.00"` to avoid losing trailing zeros in floating-point clients. Choice values use their labels. Keys use ASCII letters, digits and `_@.-`.

### A bounded clock reading

Vowfox v0.4.0 accepts an inclusive age interval on an ordinary timed frame. Supply exactly one of `ageMs` and `ageRangeMs`.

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

Vowfox v0.4.0 can skip execution of the old decisions. Add `scope` to the first request above or to a call with an existing committed history. The evaluator checks the history once, processes the current command and returns `checkpoint` in place of `history`. Supply that value unchanged on the next call. For example, send `"scope":{"caseId":"job-A","edition":"2026.1"}` alongside the first line of the [printing transcript](protocol/printing.requests.jsonl). On each later line replace `history` with the latest `checkpoint` and supply the same `scope`. The correction reduces the credit from four to two. The duplicate leaves revision 3 and a balance of ten, with no new work.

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

In v0.4.0, add `scope` with two nonblank strings, `populationId` and `edition`, to a history request. Use the same `cases` count and stable case numbering throughout. The evaluator checks the committed prefix and returns one opaque `vowfox.flow/1` checkpoint in place of `history`. Next time send the checkpoint, the same scope from the host and the next input. Try the [dispatch transcript](protocol/dispatch/flow.requests.jsonl) with `"scope":{"populationId":"bench-7","edition":"2026.1"}`. Carry the returned checkpoint from case 1 to case 2. Although case 2 is fresh, its purchase is blocked while case 1 holds the bench. The blocked reply retains the same checkpoint.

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

Keep v0.3.0 with historical standalone files and version 1 bundles. Repack from reviewed sources using the current executable as described above. To reuse older solver evidence run `vowfox recertify --out fresh FILE.fox OLD.lean`, then `verify` the new file. This checks exact inputs and a fresh proof. Only the original verifier can establish that a historical file matched its own proof template. If proof obligations have changed, rerun `prove` and review the result.

## Try a change against recorded inputs

The [worked examples](examples/) include an Integr8sCode cancellation race. The executable replays five recorded scenarios. Changing the policy changes which operation wins the race. The example runs locally without a service, message bus or database.

## Build and verification

From the repository root, use Lean and Z3 to build and check policies. The integration tests use Python 3.11 or later.

```sh
lake build vowfox cli-tests
python3 runtime/tests .lake/build/bin/vowfox
lake env .lake/build/bin/cli-tests binding
```

Add `--list` to the Python command to inspect its suites. See [test discovery](../tests/README.md) for the file conventions. For comparison against a previous release, pass that CLI as the second argument to `runtime/tests/compare.py`.

The comparison keeps every case step in order, including repeated requests. It skips a generated variation only when the same plan has already received that exact JSON input. The stream and journal suites exercise deliberate retries separately.
