# What the compiler checks

A refund passes inspection at the shop's limit. Does it go to a manager? Could approving it twice request a second payment? Has the bank paid?

Each question needs different evidence.

| Question | Where to look |
| --- | --- |
| Who reviews a refund at the limit? | [RequireReview](../examples/refund.vow) covers every amount at or above the saved limit. |
| Can a claim ever reach that situation? | The `AtLimit` cover asks for a sequence starting with a fresh claim. |
| What if a manager approves twice? | The `RepeatedApproval` example replays those particular events. |
| Could any sequence request payment twice? | The `OnePayment` contract counts payment requests across the whole case. |
| Has the bank paid? | The refund file stops at the payment request. [Credit](../examples/credit.vow) also records a matching bank receipt. |

## Run a check

Run these commands in the extracted Linux archive. From a [source checkout](../docs/content/get-started.md#build-from-source), use `lake exe vow` in place of `./vow`. The commands that call Z3 or Lean directly use the source checkout and its development tools.

```sh
./vow --version
./vow parse examples/refund.vow
./vow check --out /tmp/shop examples/refund.vow
./vow prove --out /tmp/shop examples/refund.vow
```

| Command | What a successful run tells you |
| --- | --- |
| `parse` | The file follows the grammar. You can parse a library or a proposed language feature. |
| `check` | The declarations, rules, contracts and supplied examples passed their checks. Vowfox also explored the required histories or flow. |
| `prove` | Lean checked a certificate for the supplied files and the obligations derived from them. |
| `replay` | The mapped observations agree on every included case. Check how many were excluded. |
| `migrate` | Two checked processes differ only by the specified state renames. |
| `generate` | Vowfox recovered the rules from the generated library and Lean checked the library's decisions. |
| `extract` | The library fits the supported format. Add `--against` to compare it with a particular source. |

Give `check` and `prove` one or more process or flow files. Keep each file's dependencies in the same directory. With `--out`, the compiler keeps a review, the queries for Z3 and, for `prove`, the Lean certificate. Without it, the proof is checked in a temporary directory.

For the refund example, open `/tmp/shop/Shop_Returns.review.md`. To repeat either part of the check, run the following commands.

```sh
z3 /tmp/shop/Shop_Returns.smt2
lake env lean /tmp/shop/Shop_Returns.lean
```

The first command asks Z3 the individual questions again. A satisfying assignment is good news when a rule needs an example and bad news when the question asks whether a contract can fail. The second command rechecks the proof against the source saved in the certificate. Run `prove` again to check an edited source file.

## Where does proof time go?

After `lake build`, compare `time lake exe vow check examples/refund.vow` with `time lake exe vow prove --out /tmp/shop examples/refund.vow`. To measure Lean alone, replay the saved certificate from the repository root.

```sh
lake env lean --profile -j1 -DElab.async=false /tmp/shop/Shop_Returns.lean
lake env lean -j1 -DElab.async=false -Dtrace.profiler=true \
  -Dtrace.profiler.output.pp=true -Dtrace.profiler.output=/tmp/shop/profile.json \
  /tmp/shop/Shop_Returns.lean
```

The first command reports time spent elaborating definitions, executing tactics and checking proofs. The second saves a trace for [Firefox Profiler](https://profiler.firefox.com/). It can contain source text and example data. Keep private traces local. One thread and sequential elaboration make it easier to attribute costs. Use ordinary `prove` runs for end-to-end comparisons.

For a process, look for `sourceAccepted` and `checked` in the trace. The first checks the parse trees against the grammar and the bytes verified by `exactInput`. The second checks each state and event pair against the local rules and postconditions.

For a flow, profile the participant certificates and the file ending in `-Flow.lean` separately. In the latter, `graphChecked` verifies the successors and `flowChecked` checks the temporal assertions. A slow proof of either claim can dominate a run even when Z3 answers quickly.

## Read the result

Try changing `amount < limit` to `amount <= limit` in a copy of the [refund file](../examples/refund.vow). Leave the contract alone.

The compiler can report a claim for one cent with a one-cent limit. Find `Pending / Inspector.Passed` and `RequireReview` in the output. The shop should keep the amount for review. The altered rule would request payment. The report points to the rule and contract so you can decide which one needs to change.

A process check considers **every record that fits the types**. A shop may still have claims open under earlier rules. A reported record might be impossible to create from a fresh claim today. Use a cover to look for a way to reach it.

A review row shows the prior record, input, condition, decision, requests in order, applicable contracts and source lines. The compiler splits a row when different contracts apply to different inputs. Check the protection column even after a successful run.

| Protection | What to review |
| --- | --- |
| Exact | The required reason or the complete record and request list. Check the requirement with the policy owner. |
| Partial | An applicable contract leaves some part of the answer open. Could a different amount or an extra request still pass? |
| Missing | No step contract applies. Is a refusal intentional? |

One pair of state and event can have both partial and missing inputs. The report gives examples of each gap. `contracts complete` makes gaps fail the check. Review tables and optional coverage probes help you inspect a result. The proof covers required obligations, including completeness when declared.

| Exit status | Meaning |
| --- | --- |
| 0 | The selected command succeeded. |
| 1 | The compiler rejected the input or found a failed obligation. |
| 2 | The command or its arguments were invalid. |
| 3 | The question remains open. Check for unsupported features, exhausted search, solver failure or an unsuccessful proof. |

For multiple files the command returns the highest status. A failed search for a proof can leave a claim open even when the rules are correct.

## Replay recorded work

The [shipping process](../examples/replay/orders.vow) requests one shipment per order. The [event map](../examples/replay/orders.json) says a payment should commit. The [log](../examples/replay/orders.jsonl) contains one retry and one second payment.

```sh
./vow replay --out /tmp/recorded examples/replay/orders.vow examples/replay/orders.json examples/replay/orders.jsonl
./vow check /tmp/recorded/Orders_Shipping.replay.vow
```

The first command exits with status 1. Order O1 repeats the same delivery. Order O2 has a new delivery ID and the process refuses it. Replay groups the first disagreement in each case by stage, port and outcome, with a shortest observed prefix for each group. The output file contains only distinct matching examples. Choose a new directory for another run.

Supply one JSON object per line. Give each case a unique `key` and an `events` array in time order. Each event needs a `name`, a nonnegative `atMs` and the port's named `fields` if any. Use strings for keys and integers for amounts and instants. An optional positive `weight` counts equivalent cases. The [loan](../examples/replay/loans.jsonl) and [invoice](../examples/replay/invoices.jsonl) fixtures use aggregate counts, synthetic keys and relative times.

In the map, give each label a port. Use `wake` for a timer observation. The optional `expect` is `commit` by default, a destination state, `reject Reason`, or `idle` for a wake. Choose `ties` as `ordered` to trust the supplied order or `exclude` to skip tied cases. Choose `missing` as `error` or `exclude` for incomplete, unmapped or out-of-order observations. Exclusions have separate counts and reasons. If no case can be compared the result is inconclusive.

The host owns one durable record per case key. Set `caseField` to a fixed key such as `order` to check the routing of events carrying that field. Keep the same `delivery` ID within a case on a transport retry. Reusing an ID with changed content is a disagreement. A new business attempt gets a new identity and passes through the process rules. Use an [exchange](../examples/retry.vow) to refuse stale replies. Replay compares the recorded decision, not actual external delivery. It does not import journals or undo commands.

## Rename a live state

```sh
./vow migrate examples/upgrade/before.vow examples/upgrade/map.vow examples/upgrade/after.vow
```

The [map](../examples/upgrade/map.vow) changes `Waiting` to `Submitted`. Omitted states keep their names. Both processes must pass their checks. After resolving imports, the declarations, fields, rules, deadlines and annotations must match under a one-to-one rename. Changes to ports or payloads need a separate migration.

Apply the reported rename to the current record and saved records together. Preserve the entry time, attempt IDs, delivery IDs, pending work and journal receipts. Do not replay an opening request. The [Lean transport](../Fox/Migration.lean) proves that an inverse rename restores the saved data. The command checks compatibility and leaves storage untouched.

## Will a customer get an answer?

```sh
./vow prove --out /tmp/support examples/support.vow examples/countdown.vow
```

In [Support](../examples/support.vow) the first promise is to stop waiting for the agent. It depends on timer delivery. The second is to request a reply. It also depends on a person answering the ticket. Neither promise establishes that the customer received the message.

A fair event must eventually commit if it stays continuously available. The checker looks for an eligible payload using saved fields and values at the ends of the declared ranges. In [Countdown](../examples/countdown.vow) a tick carrying 3 is refused, while 5 works. The proof must cover every accepted value. It also checks that the assumptions allow a continuation.

A countdown can start at 100,000 and pause indefinitely between ticks. Vowfox can prove progress without trying every starting value. It checks that pauses never increase the budget and every accepted tick either finishes the case or reduces the budget. A nonnegative budget cannot decrease forever.

For cycles the checker looks for a common fair event throughout a group of stages or a fair timer in one stage. A timer can interrupt the availability of an ordinary event. Where necessary the checker tries the sum of integer fields as a decreasing quantity. To bound requests it computes an allowance for each stage and checks how every decision spends it.

Undo can increase a counter. The proof for edited histories therefore uses a separate argument. It allows valid adjustments within a stage and restoration across reversible decisions, preserving the accumulated work. This covers more changes than a real stack or journal permits. The checker can return inconclusive when it needs a tighter description. Covers and progress sources still need a witness without edits.

When a cover needs a witness, the search can keep one path per identical symbolic state and condition at the same depth. Exhaustive checks retain the different histories. The alternative search stops at depth 16 or a budget of 2,000 prefixes and candidates. It can compare several actual attempt keys. The inductive uniqueness check currently requires at most one send of the exchange per case.

## What does a flow check cover?

```sh
./vow prove --out /tmp/shipping examples/dispatch/flow.vow
lake env lean /tmp/shipping/Dispatch-Flow.lean
```

Open `/tmp/shipping/Dispatch-Flow.review.md`. The [dispatch flow](../examples/dispatch/flow.vow) has separate checks for one and two cases. Each row describes a reachable arrangement of the participants, a shortest way to get there and the possible next steps. A two-case check makes no claim about three cases.

One successful batch is one step. The host processes internal deliveries in order. A refused internal delivery or a forbidden arrangement fails the check. Exceeding capacity blocks a batch. A blocked expiry is an error. When several timers are due, the earliest takes priority and declaration order breaks ties. A successful expiry remains visible even if the following ordinary input is refused.

A refused external event, a blocked attempt and an idle wake-up add no step. A successful decision that saves the same state does. With no successor the last arrangement repeats indefinitely. An unfinished arrangement with no successor is a deadlock. Flow assertions assume no fairness.

| Assertion | Question |
| --- | --- |
| `possible(P)` or `EF(P)` | Can some path reach P? |
| `always(P)` or `AG(P)` | Does P hold throughout every path? |
| `eventually(P)` or `AF(P)` | Must every path reach P? |
| `EG(P)` | Can P hold forever on some path? |
| `AX(P)` or `EX(P)` | Does P hold at every next step or at some next step? |
| `AU(P,Q)` or `EU(P,Q)` | Must every path, or can some path, reach Q with P holding at every earlier step? |

Use `Pack.Waiting[2]` to select the second case. `finished` covers the population and `finished[2]` covers one case. A participant can finish only where no ordinary commit, timer, commitment or exchange remains pending.

The search has limits of 64 cases, 2,000 configurations, 100,000 batch attempts per graph, 256 deliveries per batch, 2,048 payload combinations per accepted endpoint and a 2,048 ms sampling horizon for multiple clocks. A single five-minute timer needs only the current and expiry samples. A timed role with no input, offer or incoming link cannot start and does not count towards this limit. Two independently driven clocks still require sampling their relative ages. An unrestricted instant input exceeds the payload budget. An `offer` fixes a payload and narrows the claim. Participants with private undo stacks or journals cannot yet join a flow.

To distinguish search limits from proof time, consider a single accepted amount that the process saves in its final state. A range of 1 through 315 gives 316 configurations and 99,540 attempts. One more value gives 100,172 attempts, above the search limit. Extending a solver timeout cannot change this result.

The [successor check](../Fox/Host.lean) can rule out all inputs to a finished participant together. Lean still checks each possible opening. The [graph checker](../Fox/Graph.lean) compares destinations in traversal order when possible. If several inputs reach the same destination, it checks membership in both directions.

## Generate and recover a decision

Use a self-contained process without imports, undo or a journal. The generated library is a pure Lean function. Your application looks up the current record and supplies the next event.

```sh
./vow generate --out /tmp/shop examples/refund.vow
lake env lean /tmp/shop/App_Shop_Returns.proof.lean
./vow extract --against examples/refund.vow /tmp/shop/App_Shop_Returns.lean > /tmp/Recovered.vow
./vow check /tmp/Recovered.vow
```

Keep `App_Shop_Returns.lean` and `App_Shop_Returns.proof.lean` together. The proof includes the emitted definitions and compares the adjacent file with the saved text on replay. To try the decision, append the following examples to a separate copy of the library.

```lean
open App_Shop_Returns
example : runCase (.S_Pending 4999 5000) .E_Inspector_Passed =
    some (.commit .S_Requested [.W_Refunds_Pay 4999]) := by rfl
example : runCase (.S_Pending 5000 5000) .E_Inspector_Passed =
    some (.commit (.S_Review 5000) []) := by rfl
example : runCase .S_fresh (.E_Desk_Open 0 5000) = none := by rfl
```

`runCase` returns `none` for a field outside its range. A valid input returns either a refusal with its reason or a commitment with the saved record and ordered requests. Constructor arguments follow declaration order, with fixed fields first. The host must preserve the identity of keys and supply each field in the correct position.

For a timed process, generate [Support](../examples/support.vow) and call `runTimed state ageMs input`. Supply elapsed milliseconds since stage entry. Use `none` for a wake and `some event` for an external message. The host can schedule the first overdue millisecond using `delayMs`.

```lean
open App_Support_Triage
example : runTimed (.S_WaitingForAI 1) 300000 none = some [] := by rfl
example : runTimed (.S_WaitingForAI 1) 300001 (some (.E_Agent_Confident 2)) =
    some [.commit (.S_WaitingForHuman 1) [.W_ReviewQueue_Assign 1],
          .reject "OutOfOrder"] := by rfl
```

Persist the ordered results together. A late refusal leaves the earlier escalation in effect. Keep the entry time on a same-stage update. A new stage starts at the time of the turn. An invalid input or an injected expiry returns `none`.

The [reader](../Fox/Extract.lean) imports only Lean's standard library. It reads constructors, range tests, matching, guards, answers and work from the executable code. Comments retain declarations such as contracts and examples. Extraction never executes the input file. The [driver](../Fox/Application.lean) checks that the result regenerates the same library. Arbitrary edits and reformatting can invalidate the target format.

Try changing the payment comparison in a copy of the library. `extract` prints the changed rule. With `--against`, it reports the difference. Comparison ignores comments, layout, redundant parentheses and local binding names. It expands shared handlers and names arguments in field order. It retains expression structure, clause order, refusal reasons and every request, including duplicates. Generation checks this round trip for each file.

## What does Lean prove?

The compiler generates the proof. A person still has to decide whether the contracts describe the right policy.

`check` sends integer constraints to [Z3](../Fox/Solver.lean), then evaluates returned assignments against the actual formulas. It relies on Z3 to rule out violations. Identical formulas in one batch share a solver query. A five-second timeout can therefore affect several named claims. The report lists each one. The saved script and certificate retain every obligation. With `prove`, Lean checks the witnesses and proves the exclusions. A saved certificate needs the matching Vowfox library and Lean toolchain. It needs no running solver.

The table lists the main results to inspect in a certificate. Process results are in the `Generated` namespace.

| Result | What it establishes |
| --- | --- |
| `exactInput`, `sourceDerived`, `bound` | The embedded UTF-8 lines agree with the byte snapshot. The [parse trees](../Fox/Derivation.lean) consume those tokens under the checked grammar. [Binding](../Fox/Source.lean) reconstructs the process, history policy and extension queries. |
| `sameQueries`, `evidence`, `verified` | The evidence covers the reconstructed [obligations](../Fox/Obligations.lean). The [soundness theorem](../Fox/Soundness.lean) gives one enabled answer on each admitted input, with field bounds, invariants and step contracts checked. |
| `sourceDecision`, `execution` | The separately interpreted handlers agree with the checked decisions. The [interpreter](../Fox/Replay.lean) returns the answer of the typed program. |
| `extensionsVerified`, `journalVerified` | [Extension checks](../Fox/ExtensionProof.lean) cover exchanges, commitments and legal journal adjustments. For a journal, replay checks the supplied histories, entry IDs, revisions and accounting. |
| `historyVerified`, `editsVerified` | [History proofs](../Fox/Cycles.lean) establish covers, request limits, attempt keys and progress under the stated assumptions. [Edit proofs](../Fox/HistoryProjection.lean) relate accepted posts and restorations to that history model. |
| `graphExact`, `assertionsVerified`, `hostVerified` | The [flow graph](../Fox/Flow.lean) covers the specified successful batches. The assertions hold for the declared populations under the host model with its key and time representations. |
| `delayAgrees`, `timedAgrees` | The timer table matches the source and a [timed turn](../Fox/Timed.lean) processes expiry before a late message. |
| `acceptsExactly`, `runAgrees` | The emitted library accepts precisely the typed inputs. On every such input its answer agrees with the source, including fields, reasons and ordered work. |

The checks depend on choosing the right files and on the definitions of the grammar, types and binding. A successful proof does not establish that the written rules reflect a real agreement. The host must authenticate sources, order events for each case, persist the record and work together, deliver requests and wake waiting cases. Checking a receipt cannot establish that the bank sent it.
