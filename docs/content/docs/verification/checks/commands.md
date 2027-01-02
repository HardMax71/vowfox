---
title: Check a process and save the proof
sidebar:
  label: Commands and output files
  order: 2
---

In the [refund process](../../../../examples/refund.fox), the shop requests payment for small claims after inspection. At the approval limit or above, a manager has to decide first. Start with the unmodified file. Then try letting the shop pay at the limit and [read the difference](results.md#when-a-rule-breaks-a-contract).

## Run a check

Run these commands from the [release directory](index.md#install-vowfox). In a [source checkout](index.md#build-from-source), use `lake exe vowfox` in place of `./vowfox` so Lean can find the Fox modules. The commands that call Z3 or Lean directly use the source checkout and its development tools.

```sh
./vowfox --version
./vowfox parse examples/refund.fox
./vowfox check --out /tmp/shop examples/refund.fox
./vowfox prove --out /tmp/shop examples/refund.fox
```

| Command | What a successful run tells you |
| --- | --- |
| `parse` | The file follows the grammar. You can parse a library or a proposed language feature. |
| `check` | The declarations, rules, contracts and supplied examples passed their checks. Vowfox also explored the required histories or flow. |
| `prove` | Lean checked a certificate for the supplied files and the obligations derived from them. |
| `verify` | Lean rechecked the saved evidence against the current files, including dependencies and companion libraries. This command runs without Z3. |
| `recertify` | Lean checked a fresh source proof using the saved inputs and solver evidence. The old proof text remains unchecked. |
| `replay` | The mapped outcomes and any recorded request lists agree on every included case. Check the warnings for missing data. |
| `decide` | One event was evaluated against a supplied state. The answer can include a refusal. |
| `cases` | The process passed its checks with complete contracts. The output is a list of test cases for [a service you wrote yourself](cases.md). |
| `ask` | A next question is available, or just one candidate remains. See [the panel limits](#choose-the-next-question). |
| `diff` | The processes agree within the comparison below, or the two checked flows have identical source and dependencies. |
| `migrate --review` | Every supplied live root passed the [whole-population review](#review-a-complete-live-population). |
| `diff --exact` | All typed executions from fresh agree within the [supported interface](#check-agreement-from-fresh). |
| `migrate` | Two checked processes differ only by the specified state renames. |
| `pack` | Vowfox checked full coverage and bundled the source and dependencies. Add `--proof` to check a certificate. |
| `run` | A local worker answered each input without a protocol error. Review the decisions, including refusals. |
| `generate` | Lean checked the [generated Lean library](../generated-code/generate.md) and its proof. |
| `extract` | The library fits the supported format. Add `--against` to compare it with a particular source. |

### Protect an approved requirement

In development after v0.5.0, use `check --against` for a handler rewrite. Strict checks run on both snapshots. Each side resolves its own files. This command deliberately keeps the approved requirement outside the edit.

```sh
d=scientific-guide/uncertainty/settlement
.lake/build/bin/vowfox check --strict "$d/removed.fox"
.lake/build/bin/vowfox check --json --against "$d/approved.fox" "$d/removed.fox"
```

The edit removes an investigation request and the corresponding expectation. The first check succeeds. The second exits 1 and names `ConflictingConfirmation`. Keep the approved inputs and command in a protected CI job. An agent can also supply the complete approved project in the MCP `check` tool's `approved` argument.

The comparison allows handler changes and ignores spacing, comments and locations. It keeps declarations, helper policies, assertions, imports, selected library types, route domains, explicitness, undo, deadlines, examples and contracts. It also checks nested flow declarations. A reordered declaration or equivalent restatement can require fresh approval. Read the [limits of the proof](../../../../../scientific-guide/uncertainty/settlement/README.md#keep-the-approval-independent). Compare behaviour separately where the requirements leave choices open.

## Check a project

```sh
./vowfox check --strict --json examples/dispatch
./vowfox check --strict --json - < examples/limit.fox
```

A directory check visits processes and flows in filename order, including nested directories. It skips hidden directories, `target`, `node_modules` and symlinks during discovery. It checks libraries through their importers. Run `migrate` separately for migration maps. Invalid files still get a diagnostic. For `parse -` and `check -`, keep dependencies in the working directory. Use [one JSON result per file](results.md#read-json-output) to handle mixed results.

## Try one decision

The [handoff](../../../../examples/handoff.fox) accepts an answer at exactly five minutes. Try one millisecond later.

```sh
echo '{"state":"Waiting","ageMs":300001,"event":"AI.Answer"}' |
  ./vowfox decide --json examples/handoff.fox --input -
```

The timeout commits `Queued` and requests `Human.Assign`. Then the late answer receives `reject Closed`. The top-level `decision` describes the last answer. Read `answers` in order and `requests` for all work in the turn. No requests are sent.

Start with `{"state":"fresh","event":{"port":"Desk.Request","fields":{"amount":5000}}}` for the [refund limit](../../../../examples/limit.fox). For later calls, carry over the returned `state`, `fields` and undo `stack`. Add elapsed milliseconds to `ageMs` for a timed state. `wakeInMs` gives the delay until expiry, or `null` for an untimed state. Use `"wake"` for a timer poll and `"undo"` for a reversible process. Decimal fields accept strings such as `"42.00"` and return strings to preserve scale.

Read all of `answers` and save the ordered `requests` even when `decision` is `reject`. Expiry can commit first and leave a new state and clock behind. For the next request, copy the saved fields above and supply a new `event`. Sending the entire reply fails because it contains output-only fields. If the successor is untimed, omit `ageRangeMs` even when the preceding reply reported a range.

For an ordinary process, send fields by name in any order. [The decoder](../../../../../Fox/Recorded/Fields/Proof.lean) reads them in declaration order. Supply every declared field and omit extras. Key strings are case-sensitive. Use the label for a choice and the declared scale for a decimal. For example, `"1.20"` supplies two fractional digits and `"1.2"` supplies one.

`decide` requires complete coverage. For an ordinary process it checks the supplied state against its invariants. For a journal or linked flow supply a [history or checkpoint](#run-a-checked-process). A flow always needs the whole population. The caller owns persistence and delivery IDs. Use [replay](replay.md) to check a recorded sequence of decisions.

### Find the rule behind each answer

`--explain` is available for ordinary processes. For a journal or linked flow, inspect the accepted history and use `replay --coverage` on the recorded log.

Add `--explain` to see which rules ran. Each entry in `explanations` corresponds to the answer at the same position in `answers`. The late reply above takes two steps.

| Starting state | Event | Rule | Applicable contract |
| --- | --- | --- | --- |
| Waiting | after | Line 13 queues the ticket for a human. | Timeout, line 22 |
| Queued | AI.Answer | Line 15 refuses further replies. | Default refusal, line 18 |

The branch `index` starts at 1 within each state and event. Two branches on one line have different indices. Compare positions only within the same source revision. An idle wake has no answers. Undo uses the saved stack and has no handler line.

### Compare independent requests

Use `--batch` to check the process once and evaluate one JSON request per line. Here the two replies start from the same state.

```sh
./vowfox decide --batch --explain examples/handoff.fox --input - <<'JSON'
{"state":"Waiting","ageMs":300000,"event":"AI.Answer"}
{"state":"Waiting","ageMs":300001,"event":"AI.Answer"}
JSON
```

The first reply closes the case. The second queues human review. Each JSON result includes its one-based `inputLine`. A malformed request gets its own error and later requests still run. The exit code is the highest one in the batch. An invalid policy or an empty input produces one diagnostic without an input line. Use [replay](replay.md) for events that share state.

## Run a checked process

Pack a fully covered process or flow once. Keep the local worker open and send one turn per line. Each request supplies its own saved state, committed history or checkpoint. The worker keeps the policy in memory. It never schedules a timer.

```sh
./vowfox pack examples/deadline.fox > deadline.turn &&
  ./vowfox run deadline.turn <<'JSON'
{"state":"Waiting","fields":{"attempt":1},"ageMs":300000,"event":"Desk.Retry"}
{"state":"Waiting","fields":{"attempt":1},"ageMs":300001,"event":"Desk.Retry"}
JSON
```

At 300,000 ms the retry requests a cancellation and another draft. One millisecond remains. At 300,001 ms the expiry requests cancellation and human assignment before the retry is refused. Save the returned state, fields, stack and age. Process the entire ordered `requests` list even if the last answer was a refusal. A line with `error` supplies no replacement state. The service supplies elapsed time, schedules a wake when `wakeInMs` is present and non-null, and performs the work.

To check the exact file before deploying it, use the proofs archive and a fresh directory. Plain `pack` writes the plan. Adding `--json` wraps it in a diagnostic report which the runner cannot read.

```sh
set -eu
stage=$(mktemp -d)
src=examples/deadline.fox
./vowfox prove --strict --out "$stage/proofs" "$src"
./vowfox pack "$src" > "$stage/deadline.turn"
./vowfox pack "$src" --proof "$stage/proofs/Support_Deadline.lean" --against "$stage/deadline.turn"
```

Vowfox v0.5.0 can also repeat the check at startup. Keep the proof directory and matching Lean toolchain. Run the following in the same shell.

```sh
proof="$stage/proofs/Support_Deadline.lean"
./vowfox describe --proof "$proof" "$stage/deadline.turn"
./vowfox run --ready --proof "$proof" "$stage/deadline.turn"
```

Wait for `{"ready":true,"sourceCertified":true}` before sending requests. Stop if that greeting is missing. Plain `run --ready` trusts the plan you installed. Both modes use the same decision function. Older proof templates require recertification. Build the plan from the approved sources with the executable you deploy.

Use `describe --source FILE.fox` before packing or `describe PLAN.turn` to inspect a bundle directly. The reply gives typed inputs, states and outgoing requests. Read `protocol` for the request shape (`ordinary`, `journal` or `flow`). For a linked flow, distinguish public events from internal deliveries and respect the listed offers and populations. An event's presence alone cannot tell you whether it will commit.

A module or flow can declare a nonnegative integer label once, for example `module Council.Permits version 2` or `flow Dispatch version 7 {`. The inventory includes `version` only when declared. This number is for people. The worker binds checkpoints to the exact source and dependencies. Even editing just the label changes the source. Supplying the same number on two different sources cannot make their checkpoints interchangeable.

In an application, start the executable once per serial stream. Send one UTF-8 JSON object and a newline to stdin, flush, and read a complete line from stdout. Leave stderr separate. An invalid request produces an `error` reply and the worker continues. At EOF it exits 1 if any line produced an error and 0 otherwise. A business refusal is an ordinary reply. Startup failure exits 2. A broken connection requires recovery by the host.

To check the integration, the standard and proofs archives in this build include [sample conversations](https://github.com/HardMax71/vowfox/tree/main/runtime/protocol). Use the same input with your service and compare complete replies in order. With the plan prepared above, try

```sh
./vowfox run "$stage/deadline.turn" < protocol/deadline.requests.jsonl > "$stage/actual.jsonl"
diff -u protocol/deadline.replies.jsonl "$stage/actual.jsonl"
```

Deploy only the compared bytes from a successful run. Protect the file against replacement and disclosure. It contains the full source. The [proof boundary](../../semantics/code.md#what-crosses-the-application-boundary) leaves service inputs, transport and actual effects to the host.

For journals send `history`, `id` and `event`. For linked flows send the joint `history`, `cases`, `case`, `afterMs` and a qualified `event`. Begin with `history: []` and persist the returned history intact. Refusals and blocked batches leave it unchanged. The worker checks a supplied history anew on each call. Only this turn's work appears in `requests`.

To start a checkpoint, add `"scope":{"caseId":"job-A"}` to a journal call with `history`. For a linked flow use `"scope":{"populationId":"bench-7"}` with the joint history. The reply replaces `history` with `checkpoint`. On the next call pass the unchanged `checkpoint`, the same `scope` and the usual input fields. Omit `history`. A refusal or blocked batch keeps the checkpoint and an error supplies no replacement.

Keep `cases` and the ordered roster fixed. The flow checkpoint covers every case even though the reply shows only the selected case's records. Save the work and `pendingWake` with the checkpoint. Submit any pending wake at zero delay before other inputs. Keep the value private and protect its integrity and freshness in the host. A change to the source or its imports needs a separate migration. The [integration guide](https://github.com/HardMax71/vowfox/tree/main/runtime) covers the exact formats, clock priority and replay of captured decisions.

## Compare two policies

Suppose an edit lets a $50 refund through and changes the contract to agree. Each file passes independently. Compare the proposal with the original.

```sh
sed 's/< 5000/<= 5000/g; s/>= 5000/> 5000/g' examples/limit.fox |
  ./vowfox diff --json examples/limit.fox -
```

The command exits with 1 and reports `changed`. At 5,000 cents the old decision was `Review`, the new one is `Auto`, and the old `AtLimitOrMore` contract fails. A change can also remove exact coverage without altering any decision.

For a pair of processes Vowfox compares typed steps, ordered requests, undo eligibility and deadlines. It checks Z3's examples with the interpreter. It also flags edits to requirement declarations, even equivalent rewrites. A schema change stops the decision comparison. An `unchanged` result covers individual typed inputs, including states that might never be reached. Use `prove` for a Lean certificate and replay the approved histories separately.

### Read a change to a requirement

A desk sends every receipt of 5,000 cents or more for review. A second rule forbids automatic payment from 10,000 cents. Raising that second threshold to 20,000 changes no decisions. It removes an independent protection for every amount from 10,000 through 19,999. A later change to the desk rule could now allow those payments. Compare each proposal with the last **approved** source. Keep the earlier expected examples separately.

| JSON field or change | What to check |
| --- | --- |
| `sharedRouteDecisions` | `same` or `different` compares answers on common typed routes. Different schemas give `not_compared`. Check deadlines and undo changes separately. |
| `scope_lost`, `scope_gained`, `scope_equivalent` | Which inputs does this named step contract cover in each version? A printed interval includes both ends. The solver checks the whole proposed range. Without an interval the example is just one witness. |
| `permission_lost`, `permission_gained` | A `permittedAnswer` is the permitting version’s actual answer. A `hypotheticalAnswer` illustrates what one clause alone would allow. Inspect `alsoBlockedBy`. The current handler may never give that reply. The search tries selected reply shapes and cannot establish equality by failing to find a difference. |
| `request_limit`, `new_request` | The strongest declared per-case cap for one request changed, or a new request appeared alongside an existing limit. Ask which transfers count together. A permitted count may be unreachable. |
| `fallback` | An explicit route now uses the default. |
| `work_trace`, `work_search` | A trace follows events from `fresh` to different work. A search status of `unsupported` or `inconclusive` leaves reachability open. |
| `deadline` | `firstExpiryDifferenceMs` is the first age where the two expiry tests differ. Wake hints can already differ on entry. |

For `work_trace` Vowfox v0.4.0 first tries to explain changed defaults, then other decisions. It takes up to 64 example or fieldless events per version, adds solver witnesses and keeps the first 128 distinct inputs. Each search visits at most 512 nodes to depth eight. For timers, undo and key fields see [execution traces](#compare-two-executions). Neither search follows standalone receipt journals. A missing trace settles nothing about reachability. Other inputs in the report are typed records. In JSON, diagnostic fields use the checker's integer representation, including scaled amounts and symbolic identities. The events in `work_trace.steps` use the turn format.

The comparison matches step contracts by name and route. Renaming a contract can appear as a loss and a gain. Changes to other history requirements and examples appear as declaration edits. The comparison does not establish equivalence of whole histories. See the [expense and merge examples](https://github.com/HardMax71/vowfox/tree/main/runtime/examples) for reproducible edits.

For a one-step example accepted by both ordinary evaluators, the source build includes a `probe` with a ready-to-send `request`, plus `beforeReply`, `afterReply` and `replyChanged`. These use the wire format, including example names for abstract keys. A probe assumes the stated frame, an empty stack and age zero for an external event. For expiry it uses `wake` at the indicated age. It can describe an unreachable frame. A missing probe may require a journal or a different valid state. For a partially covered process, fill the gaps before using `ask`.

### Compare two executions

In v0.4.0, run `vowfox diff --json old/flow.fox new/flow.fox`. Each side loads its own dependencies and must pass full checks. Compare the same public inputs from `fresh`. The parent files may be identical while an imported process has changed.

| Flow result | Meaning |
| --- | --- |
| `changed` (exit 1) | An `execution_trace` reproduces a difference. A failed check also exits 1, so inspect `status`. |
| `unchanged` (exit 0) | The checked source and ordered dependency texts are identical. |
| `inconclusive` (exit 3) | No witness was found, or the participants, public inputs or checked case counts could not be matched. Even a whitespace edit can give this result. |

Read `changes[].steps` in order. Each step sends one event to the same case after the same elapsed time. Each version continues from its own reply. `beforeRequest` and `afterRequest` are ready for `run` with the respective bundles. Compare ordered work, decisions and reasons, completion, wake priority, saved records and clocks. The search prefers an effect on work or a decision over an earlier change to a clock. A shared `probe` is present only when the last request is identical and both versions returned a reply.

Suppose a checkout now allows 31 minutes. At 1,800,001 ms the previous version requires a wake before it can take the payment. The new one accepts payment immediately. This is an `availability` difference. The unavailable side has an error field because submitting the payment first violates scheduling. When `afterScheduling` is present, follow its separate calls for each version, starting just before the last step. The previous version releases stock and requests reconciliation. The new one ships. [Run the checkout example](https://github.com/HardMax71/vowfox/tree/main/runtime/examples#what-does-an-extra-minute-buy).

The search matches participant aliases, public ports and their field types. It tries shared checked sizes up to 32 cases, with at most 128 distinct sampled events, eight steps, 512 paired positions and 4,096 attempts per size. Wakes are added from each version's live timers. Check `search` on a trace and `searches` on a search miss. The search samples examples and boundary values. It cannot certify equivalence, migration or the absence of a longer trace.

For fully covered ordinary processes, the same search can explain deadline and undo changes, or changed decisions and defaults involving timers, undo or keys. Here `afterMs` is the increment applied to the previous `ageMs`. For a flow it is time since that case's last commit. An inconclusive `execution_search` leaves a reported one-step change in force.

### Compare correction rights

For fully covered standalone journals, `diff` looks for a `journal_trace` when it detects an edit and cannot establish decision agreement. `ask --auto` can use the same search. Its `probe.request` contains a shared committed history and the final post. Replay it with `run` on each version. The ordinary handlers may agree even when a correction commits on one side and is refused on the other.

The search samples up to 128 ordinary events per history, proposes adjustments to actual receipts and retries the last accepted ID with both the original command and a different one when available. It considers the newest 16 receipts, the oldest and the most recent positive credit. For a trace with `retryChecks`, submit each listed `post` against the same history immediately before the final post. Both versions must refuse it with the stated reason. Keep the history unchanged. The search keeps at most 128 histories, looks six steps ahead and makes at most 4,096 attempts. A `journal_search` miss leaves cross-edition journal behaviour unresolved. The host still needs to retain old IDs and their contents.

### Check agreement from fresh

Suppose someone renames a requirement in a process with a loop. The ordinary comparison reports the changed declaration. The exact comparison checks whether the running process will respond differently.

```sh
sed 's/OneNotice/SingleNotice/' examples/heartbeat.fox |
  ./vowfox diff --exact --json examples/heartbeat.fox -
```

The result is `equivalent`. Three saved states and twelve transitions cover any number of ticks. The checker starts at `fresh` and requires the same answer and next saved state for every public input at each visited state. It then independently rechecks that every successor is in the set. A changed reply must replay through both evaluators before the command reports `changed`.

| JSON status | Exit | How to use it |
| --- | --- | --- |
| `equivalent` | 0 | Read `method` and `checks` to see which argument established agreement. |
| `changed` | 1 | Replay the `execution_trace` or `journal_trace`. A changed wake hint alone is observable. The ordinary comparison may show a later consequence for the customer. |
| `failed` | 1 | Fix the failed input check before comparing policies. |
| `inconclusive` | 3 | Read `reason` or `diagnostics`. Try ordinary `diff` to look for an example. |

Both sources need full coverage. Keep the same typed interface, including nominal types and saved layouts. For a process the comparison covers refusals, ordered work, saved fields, undo, stage entry and all exact ages. Internally it checks representative readings on each side of a deadline. For flows it includes blocking, external work, completion, shared capacity, participant records and live receipt edits. Both versions must use the same participant order and checked population sizes, with at most 32 cases per size.

**Finite closure.** Enumerate at most 512 payloads across the public ports of each policy. Fixed offers may include concrete keys. Each search can visit 512 states and try 32,768 transitions. This method requires finite public inputs, no reachable active flow timers and no standalone journal.

**Symbolic guards.** For an ordinary process, the checker can also compare every typed frame directly. On a rewritten route it groups integer tests that compare the same quantity or difference. Try splitting a refund rule into two cases.

```sh
sed 's/when amount < 5000/when amount < 4999 or amount == 4999/' examples/limit.fox |
  ./vowfox diff --exact --json examples/limit.fox -
```

Three tests would give eight Boolean combinations (`booleanCells`). For an integer amount only three can occur, below 4,999, exactly 4,999 or above it. The result reports `cells: 3` and `excludedCells: 5`. The counts sum across rewritten routes. Identical route bodies contribute zero. For every input in a retained combination the two versions must give equal answers, including refusal reasons, saved fields and ordered requests.

The checker also uses common input bounds and constant offsets. In the [allowance policy](../../../../../scientific-guide/uncertainty/guards/allowance.fox), a claim of at least 40,000 cannot fall below a saved ceiling of at most 20,000. Vowfox can discard this combination by combining inequalities across fields.

A rewritten route may use up to 32 distinct predicates after normalisation. The product of the individual partitions must fit in 1,024 rows before checking inequalities across fields. That extra check uses at most six terms including zero. Larger comparisons keep the individual partitions. Some impossible rows can survive. Different expressions for the same payment can also leave the result `inconclusive`.

**Inductive field equalities.** In development after v0.5.0, the checker can prove agreement from a particular root even when the machines differ elsewhere. A [quote and its revision](../../../../../scientific-guide/uncertainty/quotes/README.md) stay equal on new jobs. The proof checks that the current state and every undo entry meet the proposed equalities, and that every committing route preserves them. Read `checks[].equalities` for the fields and state. Imported jobs need their own review.

**Rewritten outputs.** A payment of `amount * 3 - amount * 2` always equals `amount`. Paying the saved ceiling instead only works where the guard or the declared bounds force equality. For example, at a ceiling of two and an allowed claim of one it would overpay by one. The checker compares the values of corresponding fields. It preserves field names, state and request tags, order and repeated requests.

The [output check](../../../../../scientific-guide/uncertainty/frontiers.md#when-can-different-expressions-give-the-same-answer) handles addition, subtraction and multiplication by integer literals. All three rounding modes allow exact cancellation when a positive literal divisor divides a literal scale factor. For halves, `round_up` and `round_half_up` both equal the numerator minus its downward half. The [proof for rational coefficients](../../../../../Fox/Equivalence/Affine.lean) also covers complementary shares rounded in opposite directions and complementary nearest shares with a common odd denominator after reduction. When present, `outputCells` counts the subset of `cells` that needed a proof for different expressions. It counts a combination once even if several fields changed.

In development after v0.5.0, the [arithmetic check](../../../../../Fox/Equivalence/Affine.lean) also compares complete affine numerators across positive literal divisors. For any amount `a` and the same rounding mode, `3 * a / 100` and `(4 * a + 2 * a) / 200` give the same result. Rounding the parts separately can change the total. At 50 cents the fee is 1.5 cents before rounding, so the choice of mode matters.

**Linked decision agreement.** A participant can rewrite a guard or rephrase a contract while a clock is running. Vowfox compares each participant's decisions, including errors and undo flags, using the same limits per rewritten route. It also checks the timer tables, the information used to choose clock samples, the order of roles, the links, the allowed inputs and edits, completion conditions and shared constraints. Together these checks cover every finite sequence of calls at arbitrary nonnegative delays. See the [timed example](#compare-timed-participants).

**Bound model equality.** If the linked models are identical, the result reports this simpler reason. The same shortcut applies to identical executable programs and journal specifications. Different journal models can also pass the [decision check](#compare-receipt-journals).

**Bounded replay.** When these arguments fail, the checker can still report a concrete difference. A shifted threshold can suggest an input. In a live review the checker can also try a claim equal to a saved ceiling. Both versions must replay the difference. Exhausting a search never establishes agreement.

The result concerns the typed evaluator. `certified` is false because this command emits no independent source certificate. `contractsCompared` is false. Use ordinary `diff` to check for changed obligations. A record created under an earlier edition can contain values that neither current version can reach from fresh. Review the entire migration separately.

### Replace a child process

A warehouse checks that a completion names the parcel it is packing. A [candidate](../../../../../scientific-guide/uncertainty/substitution/pack.fox) removes that check. The two processes disagree in isolation. Can a particular caller ever expose the difference?

The [dispatch flow](../../../../../scientific-guide/uncertainty/substitution/flow.fox) offers purchases and completions only for parcel X. A purchase sends an internal request to prepare X. The original and candidate agree on every delivery this caller can make, including a second purchase while another order holds the only bench.

Run from the repository root after `lake build vowfox`. In a packaged build use `examples/dispatch`, `examples/substitution` and `./vowfox` instead.

```sh
base=docs/examples/dispatch
example=scientific-guide/uncertainty/substitution
tmp=$(mktemp -d)
mkdir "$tmp/old" "$tmp/new"
for side in old new; do
  cp "$base/sale.fox" "$base/types.fox" "$example/flow.fox" "$tmp/$side/"
done
cp "$base/pack.fox" "$tmp/old/"
cp "$example/pack.fox" "$tmp/new/"
.lake/build/bin/vowfox diff --exact --json "$tmp/old/flow.fox" "$tmp/new/flow.fox"
```

Read the single entry in `checks` when `method` is `child substitution`.

| Field | What to check in this example |
| --- | --- |
| `offers` | Both public inputs carry X. |
| `deliveries` | `Sale.Packing.Prepare` sends X to `Pack.Warehouse.Prepare`. |
| `children` | Each boundary state is checked against every ordered input block for its participant. |
| `capacities` | Both editions count `Pack.Waiting` against the same bench. |
| `sizes` | Five local states and eight transitions cover 1, 2 and 32 orders. |

Add `offer Sale.Store.Purchase(parcel = "Y")` to **both** flow files. Run the same command again. Buying Y now prepares Y internally. A completion for X is blocked in the original and requests collection of Y in the candidate. The command returns `changed` and exits with code 1.

The checker starts from fixed offers and follows links. Both parents must agree on wiring and constraints. The method excludes timers, edits and open inlets. It checks up to 512 concrete boundary states, 512 input occurrences across distinct blocks, 32,768 potential delivery steps and 32,768 output occurrences.

Review the removal of the written parcel requirement separately. A different caller must establish the assumptions again.

### Keep paired deliveries together

The [sale desk](../../../../../scientific-guide/uncertainty/substitution/paired/sale.fox) sends a parcel and its label. The [caller](../../../../../scientific-guide/uncertainty/substitution/paired/flow.fox) only offers X with X and Y with Y. The [warehouse](../../../../../scientific-guide/uncertainty/substitution/paired/pack.fox) checks the label before collection. Use the same candidate from the previous example.

```sh
cp -R "$example/paired" "$tmp/candidate"
cp "$example/pack.fox" "$tmp/candidate/pack.fox"
for entry in flow.fox via-relay.fox; do
  .lake/build/bin/vowfox diff --exact --json "$example/paired/$entry" "$tmp/candidate/$entry"
done
```

For the direct link, `deliveryBlocks` groups linked messages from one decision. Each participant's `inputBlocks` gives the ordered messages it receives from each such decision or public offer. Keep repeated messages. The flat `inputs` list loses this information. Six boundary states and twelve state and block pairs suffice for all three population sizes.

With [a relay](../../../../../scientific-guide/uncertainty/substitution/paired/via-relay.fox), the label comes from a second decision. The result reports `case closure`. Vowfox checks all participants in one order together. If the order alone would exceed a shared limit, its batch is blocked for every population. Otherwise both proposals must agree and the shared limit still applies across orders. Three states (`caseStates`) and six transitions (`caseTransitions`) cover this example. The limits are 512 offers, 512 case states and 32,768 transitions.

Offer parcel X with label Y on both sides. The original withholds collection and the replacement issues `Collect(X)`. Vowfox must replay a difference on the public interface before reporting `changed`. A shared limit could block a proposal on both sides.

In development after v0.5.0, `component closure` can keep the relay together and compare unrelated participants separately. In the [eight-desk experiment](../../../../../scientific-guide/uncertainty/substitution/README.md) the checker needs 19 states and 22 transitions. Read `checks[].components` for the groups. Admission still enforces a shared bench across cases. No proof permits reordering two public calls.

### Compare timed participants

In the [cold-chain flow](../../../../../scientific-guide/uncertainty/cold-chain/flow.fox), a [gate](../../../../../scientific-guide/uncertainty/cold-chain/inspection.fox) releases a shipment below eight degrees. After five minutes without a reading it calls an inspector. A note leaves the original deadline in force. Run this from the repository root with `lake build vowfox` complete.

```sh
src=scientific-guide/uncertainty/cold-chain
tmp=$(mktemp -d)
cp "$src/flow.fox" "$tmp/"
sed 's/when celsius < 8/when not (celsius >= 8)/;s/5min/300000ms/g' \
  "$src/inspection.fox" > "$tmp/inspection.fox"
.lake/build/bin/vowfox diff --exact --json "$src/flow.fox" "$tmp/flow.fox"
```

The result reports `linked decision agreement`. Two truth assignments cover the rewritten guard for both checked population sizes. A reading at 300,000 ms is still on time. At 300,001 ms the host must deliver `Gate.wake` first. The comparison preserves `wakeInMs`, including the first overdue millisecond, and the next `pendingWake` after each delivery.

If two participants expire together, declaration order breaks the tie. For a disputed wake, `wakeOrder` gives the calls that actually ran on each side and their ordered work. For a displaced external input, `afterScheduling` includes the arrival following the mandatory wakes. The second wake at the same instant costs zero additional milliseconds. A missing trace leaves the question open.

### Compare receipt journals

A press reports how many copies remain. Negating the opposite comparison and adding zero to the reported count preserve the decision. Reassigning correction rights to the desk changes who can fix a count. Run this from a source checkout after `lake build vowfox`. The first command removes the written histories so the search has to construct the opening and count.

```sh
tmp=$(mktemp -d)
sed '/^history Recount/,$d' docs/examples/printing.fox > "$tmp/before.fox"
sed 's/Produce/Fulfil/g;s/when event.left < left/when not (event.left >= left)/;s/left = event.left)/left = event.left + 0)/g' \
  "$tmp/before.fox" > "$tmp/rewrite.fox"
sed 's/correct by Press/correct by Desk/' "$tmp/before.fox" > "$tmp/desk.fox"
.lake/build/bin/vowfox diff --exact --json "$tmp/before.fox" "$tmp/rewrite.fox"
.lake/build/bin/vowfox diff --exact --json "$tmp/before.fox" "$tmp/desk.fox"
```

The first comparison reports `journal decision agreement`. Of four guard combinations, one selects the rewritten count (`outputCells: 1`). The [Lean proof](../../../../../Fox/Equivalence/Journals.lean) pairs ordinary routes and checks the schemas, invariants, timers, pending states, progress event, balance fields, quantity limit and authorities. The same typed posts then give the same replies and preserve the whole book, including IDs, actors and zero credits from reversals. The number of receipts and retries is unbounded. A renamed commitment can pass. Ordinary `diff` still reports the changed obligation.

The second comparison exits with code 1. Replay `changes[0].probe.request` on each edition. The press can correct the referenced count under the first policy. The desk policy returns `Unauthorized`. The two `retryChecks` show why reusing the count ID would hide this change. An exact retry is a duplicate. Using that ID for the edit is a conflict. The distinguishing correction needs a fresh ID.

Splitting `event.left` into `round_down(event.left / 2) + round_up(event.left / 2)` preserves the count. Changing both modes to `round_down` loses a copy on an odd count. A third rounded up and four sixths rounded down also preserve the count. Rounding both shares to nearest works for thirds, including when written as two sixths and four sixths. A quarter and three quarters can both round up on a tie. An equivalent expression such as `round_down((event.left + event.left) / 2)` can still give `inconclusive`. Live review withholds the replacement when a search misses and no proof applies.

### Review a complete live population

Suppose an earlier edition recorded both a quotation and a revision. Today every new case gives these fields the same value. Switching which field goes on the invoice passes a check from fresh. The switch can still change a live invoice.

Use `migrate --review` on two fully checked sources with the same layout. This example keeps one case at the expiry boundary. Run it from the documentation directory.

```sh
./vowfox migrate --review - examples/deadline.fox examples/deadline.fox --json <<'JSON'
{
  "roster": ["T7"],
  "reviewed": {"rows": [
    {"caseId": "T7",
     "saved": {"state": "Waiting", "fields": {"attempt": 1}, "ageMs": 300000, "stack": []}}
  ]},
  "current": {"rows": [
    {"caseId": "T7",
     "saved": {"state": "Waiting", "fields": {"attempt": 1}, "ageMs": 300000, "stack": []}}
  ]}
}
JSON
```

Supply the complete independent `roster`, the snapshot you reviewed and a fresh read of the population. Compare both at the same clock reference. Keep every saved field, exact age and undo frame. The checker groups equal frames and covers every exact age. This can withhold a proposal even when a particular clock has already passed the disagreement.

For a linked flow add `populationId` at the top level. Give both snapshots a single `checkpoint` and ordered `rows` with just `caseId`. Position one corresponds to case one. Use the same population ID when saving and restoring the checkpoint. The checker explores the whole population together and reconstructs a target checkpoint that loads to the same population. [Linked decision agreement](#compare-timed-participants) covers active clocks, including a checkpoint saved between tied expiries. Keep the pending wake and its priority with the replacement.

A changed timer can pass [`pending wake closure`](../../../../../Fox/Equivalence/Pending.lean) at a saved checkpoint. For example, shortening five minutes to four leaves an already overdue wake due immediately. Review compares the remaining delays, priority and complete replies across the whole population. Each forced call must reduce the number of overdue participants. When the lock clears, every participant must be finished, with all inlets closed and no active timers. This check requires matching input schemas and offers and excludes linked edits. The replacement keeps the original pending wake. The host still sends it at zero delay.

For this closure, Lean also [proves eventual completion](../../../../../Fox/Equivalence/Pending.lean) if the host eventually delivers every wake that stays at the head of the queue. Retrying the wrong participant can leave the same wake pending indefinitely. The guarantee gives no time limit for the host.

If further work remains, [`wake and offer closure`](../../../../../Fox/Equivalence/AfterWake.lean) checks every fixed offer in every case once the population has no active timers. A filing desk can therefore remain open after an overdue check. The argument covers arbitrary delays in quiet states. It excludes open input domains (`accept`), linked edits and successors that leave an active timer without a pending wake.

Two more checks are in development after v0.5.0.

* For an ordinary process, `overdue first turn` can handle a changed deadline if the supplied exact age is past both deadlines. Review checks every possible first input, including a message or undo following expiry. All later states must agree at every age. The proof assumes accurate saved ages and nonnegative elapsed times. It excludes uncertain intervals and diagnostic deadline metadata. Two identical records a millisecond apart may require different answers.
* For linked flows, [`follow-up timer closure`](../../../../../scientific-guide/uncertainty/followup/README.md) can preserve a countdown started by a forced wake. In the two-desk example, losing a reminder becomes visible only after a second call at +60,001 ms. The method requires the zone dispatcher on both sides, fixed offers and no open inputs or edits.

If the proof cannot establish agreement, the reviewer can still search from the saved clocks. A linked `witness` with `start` set to `saved state` records the case, delay and event for each call. The reviewer checks both encodings internally and omits checkpoint bodies from the trace. To reproduce it, run the same review with the original snapshot and both sources. A failed search cannot authorise publication.

For [child substitution](#replace-a-child-process) every participant in every saved case must fall within the checked boundary states. For [case closure](#keep-paired-deliveries-together) each complete case must belong to the checked set. If the editions differ from fresh, [`live case closure`](../../../../../scientific-guide/uncertainty/admission.md#which-orders-still-need-the-old-rule) can start from the distinct saved records instead. It still checks every case and applies shared capacity limits to the whole population. The result covers continuations of this population only. The reviewer withholds the whole proposal if agreement remains unresolved.

For a standalone receipt journal use the ordinary row shape, with the entire checkpoint in `saved`. The scope must use the same case ID. After [journal agreement](#compare-receipt-journals), each proposed checkpoint must reload to the exact original book and key dictionary. Keep the entire current population unless every row passes.

Two cases with identical books can share one comparison in `checks`. Each still gets its own checkpoint bound to its case ID and target source. Replacement rows follow the order of `current.rows`. Use the case ID to match them to the roster. If even the last save fails, the [batch conversion](../../../../../Fox/Migration/Reissue.lean) returns an error and supplies no replacement.

If `incompatiblePost` appears, `rootCaseId` identifies a case that already used an authority the proposal revokes. The checkpoint format recovers the actor from the policy. Reassigning an old edit would change the result of retrying it. If `witness` appears instead, it describes a future disagreement. At that case's checkpoint, submit `witness.steps` in order. Insert `witness.retryChecks` just before the last step. Only commits extend the history. The reviewer replays each side privately and excludes the proposed checkpoint from the report. Rerun the same review to reproduce both sides. The live search shares a budget of 4,096 candidate posts across the roster. A miss cannot authorise a migration.

Only `eligible` (exit 0) supplies a complete `replacement`. [Lean connects that status](../../../../../Fox/CLI/LiveReview/Proof.lean) to a successful roster check and the exact replacement in the JSON reply. A stale snapshot, invalid row or replayed difference holds back the whole proposal (exit 1). Read `witness` if present. An unsupported or unfinished comparison gives `inconclusive` (exit 3). Every result is read-only. Check changes to written requirements separately.

The host authenticates the source, roster and snapshot. At publication, compare the saved values, pending work and clock references atomically. If a case can change and return to the same value between reads, use the host store’s own concurrency control to detect that change. Recheck all of these at publication and install the whole proposal atomically or retain the old edition. The check covers future decisions. It cannot establish how the supplied records arose or discharge outstanding work.

For an ordinary process with a [state or field rename](../generated-code/migrate.md#apply-a-map-to-a-live-roster), use `migrate --review snapshot.json --map rename.fox before.fox after.fox`. This checks the change at every saved case, including the undo stack and remaining time. For a state split or a change of stored quantities, use a [state conversion](../generated-code/migrate.md#change-the-representation-of-a-live-case). Supply [`callGapMs`](../generated-code/migrate.md#when-calls-take-time) in the review snapshot when a proposed counterexample must respect a fixed delay or an interval between public calls. This restricts the search for an explanation. The preservation check still covers all timings.

### Compare the export with the source

In development after v0.5.0, add `--against SOURCE.json` directly after the snapshot. Use a separately obtained roster and originals. For example, an exporter might lower a spending limit in both the reviewed and current copy. Their equality would hide the loss.

```sh
d=scientific-guide/uncertainty/quotes
.lake/build/bin/vowfox migrate --review "$d/lossy.json" --against "$d/source.json" \
  "$d/quote.fox" "$d/revision.fox" --json
```

The [independent input](../../../../../scientific-guide/uncertainty/quotes/source.json) contains `roster` and `current`, plus `populationId` for a linked flow. Supply the same roster order. The reader matches ordinary and journal rows by case ID, and linked rows by ID and position. It compares all parsed values before conversion, including fields, undo stack, age and checkpoint. The example retains the original policy and identifies `job-1`. A successful `sourceCompared` check still relies on the authenticity, completeness and independence of the read. The MCP `review_migration` tool accepts this object as `source`.

Use the same option after the snapshot in both `--review` and `--verify-review` when issuing and rechecking an offline proposal. A proposal issued with this comparison needs the independent record again. The release job must also enforce the flag itself, since a new proposal could be created without it.

### Recheck a replacement offline

Use this for ordinary processes, standalone journals and linked flows with unchanged representations and exact future agreement. Review with `--map` or `--entitlements` cannot issue a certificate. Keep the two approved `.turn` files and the independent review snapshot. Treat the certificate as sensitive. It contains the complete source bundles and both populations.

```sh
vowfox migrate --json --review snapshot.json --certificate before.fox after.fox > proposal.json
vowfox migrate --json --verify-review snapshot.json proposal.json before.turn after.turn
```

Only an eligible proposal produces a certificate. On the second machine, supply trusted plans and the current snapshot independently. The verifier loads the plans, checks the schemas, reconstructs the agreement from every root and repeats the whole-roster check. It recomputes every scoped replacement and compares the parsed report, including both plans and the input snapshot. The original filename is informational. The verifier never opens paths from the proposal and needs neither Z3 nor the original source directory. Use only the replacement in a successful `verified` response.

Ordinary and linked reviews repeat the comparison, including bounded search where needed. Journal verification needs no search. Its [Lean checker](../../../../../Fox/Migration/JournalCheck.lean) returns a proof with each successful typed batch. It covers the roster, exact reload and all subsequent typed posts. The [JSON interface](../../../../../Fox/CLI/ReviewCertificate.lean) relies on the reader and writer, trusted approved plans and the host's roster and snapshot. This check provides no evidence of authorship, source contract coverage or publication. Use `verify` and `pack --against` for source proofs. Recheck freshness at publication.

### Check a promised change

A club promises existing members one or two extra points **on every credit**. Each credit used to be worth ten points. Exact equality would reject an eleven-point credit and accept an unchanged ten-point credit. Have the business owner approve the promise separately from both editions.

```fox
migrate Club.Rewards process Grant {
  contract Bonus {
    sink Ledger.Credit(points as prior)
    ensuring next.points >= prior + 1 and next.points <= prior + 2
  }
}
```

Run from the repository root after `lake build vowfox`. Compare the [old process](../../../../../scientific-guide/uncertainty/entitlements/before.fox) with the [approved change](../../../../../scientific-guide/uncertainty/entitlements/approved.fox) and the [missed bonus](../../../../../scientific-guide/uncertainty/entitlements/loss.fox). Use the same [promise](../../../../../scientific-guide/uncertainty/entitlements/promise.fox) and [three-member snapshot](../../../../../scientific-guide/uncertainty/entitlements/holders.json) for both. In a packaged build the files are under `examples/entitlements`.

```sh
d=scientific-guide/uncertainty/entitlements
.lake/build/bin/vowfox migrate --json --review "$d/holders.json" \
  --entitlements "$d/promise.fox" "$d/before.fox" "$d/approved.fox"
```

The result is `eligible`. Replace `approved.fox` with `loss.fox` and the entire proposal is `retained`. Read `rootCaseId` and `witness.violation`. For `member-3` a late claim first triggers automatic validation. That credit rises to eleven. The second credit still pays ten. The zero-based `answerIndex` and `workIndex` locate the breach within the turn. Replay each side of `witness.steps` with its own packed process. A raw `difference` can be permitted and an identical reply can violate the promise. Use `comparisons` to see which.

The file must name the module and process. Give each contract a unique name and choose one declared `Int` field on a distinct sink port. The alias denotes its old value. `next.field` denotes its proposed value. Express money in a common minor unit. Changing either argument alone must be capable of changing the predicate's truth within the declared range. A constant, impossible or one-sided test fails. The direction is yours to specify. For example, a fee cap could require `next.fee <= cost`.

By default every occurrence must satisfy its clause. In v0.5.0, an owner can instead require a sum over disjoint pairs. Write `sink Ledger.Credit(points as prior) per 2 requests` with `ensuring next.points >= prior + 2` to compare each pair of future credits for one member. The first pair begins at the migration cut. The second credit may arrive in a later turn. A lone credit has **no individual protection** under this clause and a second credit need never arrive. Each paired clause needs a feasible complete pair within one case. See the [paired example](../../../../../scientific-guide/uncertainty/paired-credits.md) for the difference between nine plus thirteen and two credits of eleven.

Use `per 3 requests` for disjoint triples. Any integer group size of at least two is allowed. A [running promise](../../../../../scientific-guide/uncertainty/entitlements/running.fox) uses `sink Ledger.Credit(points as prior) per case always next.points >= prior`. It checks the cumulative total after **each** matching request, starting at zero at the cut. For a fee ceiling use `<=`. Counts and totals never cross cases or ports. For running promises the initial sensitivity test uses the single-request range. [See the worked comparison](../../../../../scientific-guide/uncertainty/paired-credits.md#when-is-a-shortfall-allowed).

#### A running floor on a repeating cycle

Suppose the old policy pays 50 points on validation and 50 on a claim. The claim returns the case to pending. A candidate pays 92 and then 10. The member gains 42 relative to the old policy, then spends 40 of that surplus. The promise holds for any number of cycles starting in pending. A member starting in the active stage can claim immediately and lose 40 points. One such member blocks the whole proposal.

For a single clause of the form `per case always next.points >= prior`, the development build tries to prove the floor using one lower bound per saved frame. The report shows `method` equal to `running floor` on success. In this example `states` is 2 and `maxCreditBound` is 40. This is the largest lower bound used in the proof. Actual payments and accumulated balances are unchanged. The [checker](../../../../../Fox/Migration/Entitlement/Potential.lean) checks every individual request, including multiple credits on one overdue call.

If a table cannot establish the promise, the checker tries a capped surplus and exact totals. Ceilings, groups, multiple clauses and other predicates keep their existing checks. A loss must replay with the actual amounts.

For a single running floor, an inconclusive search can trigger one more attempt to explain a late loss. Suppose a member receives 1,000 extra points and then one fewer point on every claim. After 1,000 claims the totals are equal. The next claim breaks the promise. In this example `witness.creditNumber` is 1,002, counting from one and including the initial payment. `witness.violation` gives the two totals at that credit. A turn can contain several credits, so read the comparisons inside `witness.steps` in order. A later credit can repair the balance within that same turn.

The search starts at the member’s saved age. It tries immediate delivery and the first overdue millisecond, with up to 512 timed states and 32,768 attempted moves. It compares routes to the same saved frame, stack and age. Of two equally long routes, the one with less surplus can expose a loss sooner. The search examines at most 262,144 edges across successive call depths before falling back to one repeated cycle. `witness.pathSearch` shows `edgeVisits` and whether `cycleFallback` was used. Both policies must replay the failure within 4,096 calls. A full history can produce several megabytes of JSON. See the [timed example](../../../../../scientific-guide/uncertainty/boundaries.md#when-can-review-explain-a-late-loss). If neither a proof nor a replay succeeds, review returns `inconclusive` without a replacement.

The checker preserves the remaining fields, port order and multiplicity, answer boundaries, refusal reasons, states, undo stacks and deadlines. Each clause must apply on some feasible continuation of at least one supplied case. The search for such uses starts at the saved ages and stops after 32,768 transitions. Missing evidence gives `inconclusive` and `unexercised` lists the affected clauses. A completed case can remain in the roster.

This option covers ordinary processes with the same layout and a finite input alphabet within the [closure limits](#check-agreement-from-fresh). A journal, linked flow or exhausted search cannot obtain approval through this option. Without `--entitlements` the ordinary check still requires exact agreement. `contractsCompared` describes the two editions' own annotations. It remains false even when `entitlements` reports a separately checked promise. Keep the approved contract with both sources and the snapshot.

## Choose the next question

Suppose a client says “review refunds over fifty dollars”. One interpretation includes exactly $50. Another excludes it. Both versions below pass their own contracts. Run from the repository root with `lake build vowfox` complete.

```sh
tmp=$(mktemp -d)
old=docs/examples/limit.fox
sed 's/< 5000/<= 5000/g;s/>= 5000/> 5000/g' "$old" > "$tmp/over.fox"
.lake/build/bin/vowfox ask --json --input - "$old" "$tmp/over.fox" <<'JSON'
{"request":{"state":"fresh","event":{"port":"Desk.Request","fields":{"amount":4999}}}}
{"request":{"state":"fresh","event":{"port":"Desk.Request","fields":{"amount":5000}}}}
JSON
```

The result selects `inputLine` 2. Ask the client whether exactly $50 should go to review. If they confirm review and no work, put their confirmed answer on that line. This is the entire observation.

```json
{"request":{"state":"fresh","event":{"port":"Desk.Request","fields":{"amount":5000}}},"observed":{"ageMs":0,"answers":[{"decision":"commit","fields":{},"requests":[],"state":"Review"}],"decision":"commit","fields":{},"requests":[],"stack":[],"state":"Review","wakeInMs":null}}
```

Rerun with that line and the first request. Only `limit.fox` survives. Use a complete raw reply from `run` or `possibleReplies[].reply` after confirmation. A CLI envelope, a partial log, or a proposed answer copied without approval can mislead the comparison. A `diff` result’s `probe` is itself one unobserved panel line.

### Generate examples and record partial answers

With the two files above you can start without a panel. The first call finds 5000 and asks which state to enter. The second records just the client's answer and a separate requirement that still needs a rule.

```sh
.lake/build/bin/vowfox ask --auto --json "$old" "$tmp/over.fox"
.lake/build/bin/vowfox ask --auto --json --input - "$old" "$tmp/over.fox" <<'JSON'
{"request":{"state":"fresh","event":{"port":"Desk.Request","fields":{"amount":5000}}},"confirmed":{"state":"Review"},"provenance":{"kind":"client","ref":"meeting 2, 14m"}}
{"requirement":"Reviewers must disclose conflicts.","provenance":{"kind":"client","ref":"meeting 2, 18m"}}
JSON
```

`confirmed` accepts `decision`, `reason`, `state`, `finished` and `wakeInMs` when applicable. `requestPorts` gives the exact ordered sequence of port names, including repetitions. An empty array confirms no requests. `hasRequest` names one required port and leaves all others open. Neither constrains payloads. Omit unknown facts. A partially answered request can come up again.

Use `provenance.kind` of `client` for an intended rule or `log` for something observed, with a nonempty `ref` for each. Full `observed` replies can also carry provenance. Read `conflictLines` against `evidence` to locate a disagreement. A separate `requirement` stays in `unverifiedRequirements`, even when only one policy survives. It has no effect on candidate selection.

`--auto` looks for a common request for each surviving pair still tied. It replays every suggestion on all supplied candidates. Inspect `generatedBy` for the pair, method and, when available, the sequence of inputs from fresh. A hypothetical frame can be unreachable from fresh. `generated` contains proposals only. `unresolvedPairs` records missed searches and the panel limit. A missing question cannot establish equivalence. Retain the original requests and attributed answers between rounds. Keep sensitive records out of shared interview transcripts.

If `suggestedFact` is set, that single fact separates the same groups as complete replies to this request. A client can still give an answer outside the choices. The depth bound assumes complete replies or equally informative facts and applies only to the assembled panel. Partial answers can require more rounds.

Use 2 to 8 distinct file paths, each with full coverage, and at most 128 nonblank JSON lines including generated questions. Without `--auto` supply at least one request. Each request describes a separate experiment in the ordinary, journal or flow format. For journals and flows include the full committed `history` and omit `scope` and `checkpoint`. Source fingerprints would distinguish even two policies with identical replies. Every candidate must accept every request as input. A business refusal is an answer. A malformed request or an ambiguous clock stops the comparison. Keep the candidate sources and log edition fixed across rounds.

| Status | Meaning |
| --- | --- |
| `ask` (0) | Ask the returned question. `worstCaseQuestions` counts it and minimises the worst remaining depth needed to distinguish the different answer vectors on this panel. Ties use the first input line. |
| `one_remaining` (0) | One supplied policy matches the observations. It may still be wrong elsewhere. |
| `indistinguishable` (3) | No available question can separate the survivors. Even an `ask` result can list inseparable groups in `indistinguishable`. Add a new case or ask about the obligation itself. |
| `contradiction` (1) | No supplied policy matches all observations. Removing any one of the returned `conflictLines` from that subset makes it consistent. Other conflicts may remain in the full file. |

The comparison assumes truthful full replies and a correct alternative in the list. It never certifies a rule. Two versions can make identical decisions while giving different guarantees. Review `diff` and the independent requirements before choosing one. Use [replay](replay.md) for a chronological log.

### Trace evidence across a policy change

Put the existing policy first and rerun the same panel with each proposed edit. The first file is a comparison point. It gets no preference when selecting survivors. For example, an owner asks for manual review at exactly $50 and a production log shows automatic approval. Use the two files from the refund example above.

```sh
.lake/build/bin/vowfox ask --json --input - "$old" "$tmp/over.fox" <<'JSON'
{"request":{"state":"fresh","event":{"port":"Desk.Request","fields":{"amount":5000}}},"confirmed":{"decision":"commit","state":"Review"},"provenance":{"kind":"client","ref":"meeting 2, 14m"}}
{"request":{"state":"fresh","event":{"port":"Desk.Request","fields":{"amount":5000}}},"confirmed":{"state":"Auto"},"provenance":{"kind":"log","ref":"run 77"}}
JSON
```

The command exits with 1 because the observations conflict. Read `evidenceComparison.changes` even on a contradiction. The proposed edit stops matching `state` on line 1 and starts matching it on line 2. Both versions still commit. Matching the log tells you what the system did. Ask the owner which outcome the rule requires.

Each entry names the candidate, input line and provenance. `lost` and `gained` list the facts that changed from true to false or vice versa. A complete raw reply counts as one fact called `observed`. Its provenance is `null` if omitted. `matchedBefore` and `matchedAfter` concern the whole observation on that line. Both can be false when one fact improves and another worsens. Look up the line in `evidence` to see the request and expected values.

Read `evidenceComparison.bySource` to review all answers from one meeting or log. Each group lists its original input lines and every candidate, starting with the baseline. `unmatchedLines` includes any answer for which at least one fact fails. `lostLines` and `gainedLines` record changes relative to the baseline. A single answer can appear in both when a candidate gains one fact and loses another. Two candidates can also disagree with the same answer and show no change.

The group key uses both `kind` and `ref`. A log and a client can use the same reference without becoming one source. Each unattributed observation stands on its own.

All alternatives are compared, including those already eliminated. An empty change list means the supplied facts kept their truth values. They may still be false. Unanswered questions, generated hypotheses and unverified requirements contribute no facts. This comparison says nothing about changes outside the panel.

## Choose what to save

Give `check` and `prove` one or more process or flow files. Keep each file's dependencies in the same directory. With `--out`, the compiler keeps a review, the queries for Z3 and, for `prove`, the Lean certificate. Without it, the proof is checked in a temporary directory.

Add `--verbose` to `check` or `prove` to see the solver counts and how many event sequences the compiler explored. For flows, it lists the external inputs and the number of reachable configurations or [clock zone control states](../flow-checks/shared.md#how-do-several-timers-interact). When the compiler can check a large population with a few cases, it also shows [which slots represent which cases](../flow-checks/shared.md#what-if-many-cases-share-an-agent).

```sh
./vowfox check --verbose examples/refund.fox
```

The compiler writes results to standard output and errors to standard error. Redirected errors use plain text. Set `NO_COLOR=1` to turn off highlighting in the terminal.

## Recheck a certificate

For the refund example, open `/tmp/shop/Shop_Returns.review.md`. To repeat either part of the check, run the following commands.

```sh
z3 /tmp/shop/Shop_Returns.smt2
lake env lean /tmp/shop/Shop_Returns.lean
```

The first command asks Z3 the individual questions again. A satisfying assignment is good news when a rule needs an example and bad news when the question asks whether a contract can fail. The second command rechecks the proof against the source saved in the certificate. To compare that snapshot with the files on disk, run the following command.

```sh
./vowfox verify examples/refund.fox /tmp/shop/Shop_Returns.lean
```

`verify` reads [saved answers](../../../../../Fox/Certificate/Replay.lean) from the first line of each process certificate. It rebuilds the questions from the current Fox files, checks each witness against its question and asks Lean to prove each exclusion. For a flow, keep the participant certificates beside the flow proof. Vowfox reconstructs the flow and rechecks the assertions too.

Vowfox runs Lean only on files it writes in a temporary directory. It compares all the saved Lean files with those files byte for byte. Editing a comment, an import, a participant or a generated library can invalidate a proof. Use the same toolchain for both runs.

To issue a new proof using old solver answers, run `./vowfox recertify --out fresh examples/limit.fox old/Shop_Limit.lean`. This requires identical source and dependency bytes, readable evidence, full coverage and a successful Lean check. Keep flow participants next to the old flow certificate. Vowfox treats the old proof text as untrusted and checks a new certificate. Verify the old artefact separately with its original toolchain if you need that assurance. If the evidence format or questions differ, run `prove` from scratch.

When you use `--out`, Vowfox tracks the files it published for that input in a hidden `.vowfox-*` index. A new check or proof clears the previous report and evidence for the same path before reading the input. A failed Lean-only generation clears its earlier application pair. Use separate directories for independent runs that share module names. Keep the index with the files.

[See what Lean checks](../lean/certificates.md) or [check whether a support ticket can stay open forever](progress.md).
