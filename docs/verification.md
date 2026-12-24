# Compiler guide

Run Vowfox locally to keep your rules on your machine. The examples below use the [refund process](../examples/refund.vow). See [how verification works](semantics.md) for the formulas behind the checks.

## Install Vowfox

The [latest Linux x86-64 release](https://github.com/HardMax71/vowfox/releases/latest) includes the example files in its archive. Run the commands in this guide from the extracted directory.

```sh
curl -fsSL https://github.com/HardMax71/vowfox/releases/latest/download/vow-linux-x86_64.tar.gz | tar xz
cd vow-linux-x86_64
./vow check examples/refund.vow
```

If the archive contains `bin/fox`, you have the original alpha. For proofs and code generation, install [Elan](https://lean-lang.org/install/) and run `elan toolchain install "$(cat lean-toolchain)"` in the extracted directory.

For a standalone executable, download the `vow-linux-x86_64` artifact from a recent [Vowfox build](https://github.com/HardMax71/vowfox/actions/workflows/ci.yml). Extract the ZIP and run the following commands there.

```sh
sha256sum --check vow-linux-x86_64.sha256
mv vow-linux-x86_64 vow
chmod +x vow
./vow --version
```

You can move `vow` anywhere. It includes Lean and Z3. On first use it unpacks about 2.2 GB into your local data directory. Later runs reuse those files. The [examples](https://github.com/HardMax71/vowfox/tree/main/examples) are also available in the repository.

## Build from source

Install [Lean with Elan](https://lean-lang.org/install/) and [Z3](https://github.com/Z3Prover/z3/releases). Put the `z3` executable on your PATH. From the repository root, run the following commands. Elan reads the [pinned Lean version](https://github.com/HardMax71/vowfox/blob/main/lean-toolchain).

```sh
lake build
lake exe vow check --out /tmp/refund examples/refund.vow
```

Open `/tmp/refund/Shop_Returns.review.md` to see each decision alongside its requests and the contract that applies. In a copy of the refund process, change `amount < limit` to `amount <= limit` and run the check again.

Z3 looks for inputs that exercise or break a rule. To get a proof that Lean can check independently, use `prove`. The second command rechecks the saved proof without running Z3.

```sh
lake exe vow prove --out /tmp/refund examples/refund.vow
lake env lean /tmp/refund/Shop_Returns.lean
```

`lake test` checks the examples, reproduces rule mistakes and asks Lean to reject altered proofs. It also checks replay and delivery retries with in-memory inputs.

## Run a check

From a [source checkout](#build-from-source), use `lake exe vow` in place of `./vow`. The commands that call Z3 or Lean directly use the source checkout and its development tools.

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
| `verify` | The saved certificate and any companion libraries match a fresh proof of the current inputs. |
| `replay` | The mapped observations agree on every included case. Check how many were excluded. |
| `migrate` | Two checked processes differ only by the specified state renames. |
| `generate` | Vowfox recovered the rules from the generated library and Lean checked the library's decisions. |
| `extract` | The library fits the supported format. Add `--against` to compare it with a particular source. |

Give `check` and `prove` one or more process or flow files. Keep each file's dependencies in the same directory. With `--out`, the compiler keeps a review, the queries for Z3 and, for `prove`, the Lean certificate. Without it, the proof is checked in a temporary directory.

Add `--verbose` to `check` or `prove` to see the solver counts and how many event sequences the compiler explored. For flows, it lists the external inputs and the number of reachable configurations for each case count.

```sh
./vow check --verbose examples/refund.vow
```

The compiler writes results to standard output and errors to standard error. Redirected errors use plain text. Set `NO_COLOR=1` to turn off highlighting in the terminal.

For the refund example, open `/tmp/shop/Shop_Returns.review.md`. To repeat either part of the check, run the following commands.

```sh
z3 /tmp/shop/Shop_Returns.smt2
lake env lean /tmp/shop/Shop_Returns.lean
```

The first command asks Z3 the individual questions again. A satisfying assignment is good news when a rule needs an example and bad news when the question asks whether a contract can fail. The second command rechecks the proof against the source saved in the certificate. To compare that snapshot with the files on disk, run the following command.

```sh
./vow verify examples/refund.vow /tmp/shop/Shop_Returns.lean
```

`verify` rebuilds the proof in a temporary directory, runs Lean on the new files and compares the saved Lean files byte for byte. It never runs the file you supply. A change to a comment, an imported file, a participant or the compiler's output can require a new certificate. Use the same toolchain for both runs.

When you use `--out`, Vowfox tracks the files it published for that input in a hidden `.vow-*` index. A new check or proof clears the previous report and evidence for the same path before reading the input. A failed generation clears its earlier application pair. Use separate directories for independent runs that share module names. Keep the index with the files.

## Read the result

<span id="what-the-compiler-checks"></span>
These examples show the current [source build](#build-from-source). Older releases print more solver details by default.

With the original refund file, `./vow check examples/refund.vow` prints one line.

```text
ok  examples/refund.vow  (25/25 routes fully covered, 1 example passed)
```

A route pairs a stage with an event. Here, five stages including a fresh claim and five events give 25 routes. Each has a contract that specifies the full decision. The example checks one sequence of events.

The refund file checks several claims about the same payment.

| Question | Where to look |
| --- | --- |
| Who reviews a refund at the limit? | [RequireReview](../examples/refund.vow) covers every amount at or above the saved limit. |
| Can a claim ever reach that situation? | The `AtLimit` cover asks for a sequence starting with a fresh claim. |
| What if a manager approves twice? | The `RepeatedApproval` example replays those particular events. |
| Could any sequence request payment twice? | The `OnePayment` contract counts payment requests across the whole case. |
| Has the bank paid? | The refund file stops at the payment request. [Credit](../examples/credit.vow) also records a matching bank receipt. |

### When a rule breaks a contract

[Open the faulty rule in the playground](../docs/content/playground.md?bug=refunds) or change `amount < limit` to `amount <= limit` in a copy of the [refund file](../examples/refund.vow). Leave the contract alone.

One possible result is a one-cent claim with a one-cent limit.

```text
error[contract]: rule violates `RequireReview`
  --> examples/refund.vow:16:7
   |
16 |       when amount <= limit -> Requested emit Refunds.Pay(amount)
   |       ^^^^^^^^^^^^^^^^^^^^
   = input: Pending(amount = 1, limit = 1) + Inspector.Passed
   = expected: Review(amount = 1), no requests
   =    found: Requested, request Refunds.Pay(amount = 1)
   = contract: examples/refund.vow:35
   = help: check which branch should handle equality. `<=` includes it.
   = note: this check starts from any record with valid field values
```

Start at line 16, column 7. The underlined condition includes the exact limit, so the shop would request payment. The contract on line 35 requires review. If the contract matches the shop's policy, change `<=` back to `<`.

A process check considers every record that fits the types. A shop may still have claims open under earlier rules. A reported record might be impossible to create from a fresh claim today. Use a cover to look for a way to reach it.

### Why a passing check can have warnings

Run `./vow check --out /tmp/shop examples/credit.vow`. The [bank transfer](../examples/credit.vow) passes its checks, but the contracts leave some decisions open.

```text
ok  examples/credit.vow  (1/6 routes fully covered, 1 example passed)
warning: contracts leave some decisions open on 4 routes
warning: some inputs have no contract on 1 route
```

Open `/tmp/shop/Billing_Credits.review.md` and look at the protection column. For example, what should happen if the bank reports a payment before the desk approves a transfer? The rule refuses it with `OutOfOrder`. No step contract requires that refusal.

Each row lists the prior record, input, condition, decision, requests in order, applicable contracts and source lines. The compiler splits a row when different contracts apply to different inputs.

| Protection | What to review |
| --- | --- |
| Exact | The required reason or the complete record and request list. Check the requirement with the policy owner. |
| Partial | An applicable contract leaves some part of the answer open. Could a different amount or an extra request still pass? |
| Missing | No step contract applies. Is a refusal intentional? |

One pair of state and event can have both partial and missing inputs. The report gives examples of each gap. `contracts complete` makes gaps fail the check. The proof covers the obligations the process declares. Optional coverage probes in the report can expose gaps even when the file passes.

### Can the process reach this rule?

A route can have an exact contract even when nothing leads into its stage. The [reachability check](../Fox/Check/Reachability.lean) starts at `fresh` and follows enabled commits. It warns about unreachable states, explicit branches and named step contracts. With `--verbose` you can also see reachable stages without outgoing commits. A completed order often belongs on that list.

The search stops after 2,000 probes or when a [symbolic expression grows too large](#will-a-customer-get-an-answer). Disconnected stages can still be ruled out. When the search runs out of room or may need journal adjustments, unresolved cases get an inconclusive warning. These diagnostics leave the exit status unchanged. Add a [cover](language.md#can-this-case-happen) and run `prove` to require a witness in the certificate.

### Exit status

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

Supply one JSON object per line. Give each case a unique `key` and an `events` array in time order. Each event needs a `name`, a nonnegative `atMs` and the port's named `fields` if any. Use strings for keys and choice labels, JSON booleans for flags, and integers for whole amounts and instants. Supply a decimal with the declared number of fractional digits. A pricing input can use `{"price":100.00,"tier":"Regular"}`. Keep that precision when exporting JSON. An optional positive `weight` counts equivalent cases. The [loan](../examples/replay/loans.jsonl) and [invoice](../examples/replay/invoices.jsonl) fixtures use aggregate counts, synthetic keys and relative times.

In the map, give each label a port. Use `wake` for a timer observation. The optional `expect` is `commit` by default, a destination state, `reject Reason`, or `idle` for a wake. Choose `ties` as `ordered` to trust the supplied order or `exclude` to skip tied cases. Choose `missing` as `error` or `exclude` for incomplete, unmapped or out-of-order observations. Exclusions have separate counts and reasons. If no case can be compared the result is inconclusive.

The host owns one durable record per case key. Set `caseField` to a fixed key such as `order` to check the routing of events carrying that field. Keep the same `delivery` ID within a case on a transport retry. Reusing an ID with changed content is a disagreement. A new business attempt gets a new identity and passes through the process rules. Use an [exchange](../examples/retry.vow) to refuse stale replies. Replay compares the recorded decision, not actual external delivery. It does not import journals or undo commands.

## Rename a live state

```sh
./vow migrate examples/upgrade/before.vow examples/upgrade/map.vow examples/upgrade/after.vow
```

The [map](../examples/upgrade/map.vow) changes `Waiting` to `Submitted`. Omitted states keep their names. Both processes must pass their checks. After resolving imports, the declarations, fields, rules, deadlines and annotations must match under a one-to-one rename. A field can change names if its value, type and position stay the same.

```sh
./vow migrate examples/rates/before.vow examples/rates/upgrade.vow examples/rates/after.vow
```

The [pricing map](../examples/rates/upgrade.vow) renames `Priced(lane, price)` to `Quoted(service = lane, price)`. An explicit payload map copies every field once in declaration order. Rename shared fields consistently across states. The checker rejects a change to the threshold, choice order, price scale or public message shape.

Apply the reported rename to the current record and saved records together. Preserve the entry time, attempt IDs, delivery IDs, pending work and journal receipts. Do not replay an opening request. The [Lean transport](../Fox/Migration.lean) proves that an inverse rename restores the saved data. The command checks compatibility and leaves storage untouched.

## Will a customer get an answer?

```sh
./vow prove --out /tmp/support examples/support.vow examples/countdown.vow
```

In [Support](../examples/support.vow) the first promise is to stop waiting for the agent. It depends on timer delivery. The second is to request a reply. It also depends on a person answering the ticket. Neither promise establishes that the customer received the message.

A fair event must eventually commit if it stays continuously available. The checker looks for an eligible payload using saved fields and values at the ends of the declared ranges. In [Countdown](../examples/countdown.vow) a tick carrying 3 is refused, while 5 works. The proof must cover every accepted value. It also checks that the assumptions allow a continuation.

A countdown can start at 100,000 and pause indefinitely between ticks. Vowfox can prove progress without trying every starting value. It checks that pauses never increase the budget and every accepted tick either finishes the case or reduces the budget. A nonnegative budget cannot decrease forever.

For cycles the checker looks for a common fair event throughout a group of stages or a fair timer in one stage. A timer can interrupt the availability of an ordinary event. Where necessary the checker tries the sum of integer fields as a decreasing quantity. To bound requests it computes an allowance for each stage and checks how every decision spends it.

Undo can increase a counter. The proof for edited histories therefore uses a separate argument. It allows valid adjustments within a stage and restoration across reversible decisions. Neither operation retracts work already requested. This covers more changes than a real stack or journal permits. The checker can return inconclusive when it needs a tighter description. Covers and progress sources still need a witness without edits.

A cover needs one witness. If a counter starts at zero and the only way to close a case is to count up to 85, the checker can follow all 85 increments. It evaluates each known sum as it goes. At a given depth the checker can keep one copy of each identical symbolic record and condition.

Suppose the opening amount is zero or one and each step doubles it. After thirteen steps the amount is \(8192x\), where \(x\) is the opening amount. The checker stores the multiplier once. A step that can only leave the record unchanged still counts as a witness to that decision. Repeating it opens no new choices, so the search can stop following the zero branch.

For a conditional update such as `n + (if n == 0 then 1 else n)`, copying the previous expression into each occurrence of `n` can triple its size at every step. The witness search gives large saved values a name and adds an equation defining each one. [Lean checks](../Fox/History/Model.lean) that a satisfying assignment reconstructs the same record.

Checks that count work across all histories keep repeated visits. The search allows 2,000 prefixes and candidates. A path condition or saved field can grow to 4,096 expression nodes. The equations count towards this limit. Running out of either budget gives an inconclusive result. Direct search can compare several actual attempt keys. The inductive uniqueness check currently requires at most one send of the exchange per case.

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

The search allows 64 cases, 2,000 configurations, 100,000 batch attempts per graph and 256 deliveries per batch. Going over a search limit gives an inconclusive result.

Each accepted endpoint has a budget of 2,048 distinct payloads per configuration. For keys, what matters is which values are equal. With no saved keys or fixed offers, five key fields have 52 possible equality patterns. Eight have 4,140 and exceed the budget. The checker keeps every numeric value in range. An unrestricted instant also exceeds the budget. An `offer` fixes a payload and narrows the claim.

A single five-minute timer needs two samples, now and the first millisecond after the deadline. In [Parallel](../examples/parallel.vow), two AI reviews can start independently. Suppose the first timer will expire in \(d\) milliseconds and a new one would run for \(p\) milliseconds. Starting the second timer at \(d-p\) makes them tie. Starting it one millisecond later changes their order. The [clock proof](../Fox/Flow/Reduction.lean) checks that the samples preserve these comparisons for every possible delay.

This reduction covers two participants whose timers start only on leaving the fresh state. Staying in the same stage keeps its age. Timers that can restart and larger groups can require sampling every millisecond, with a 2,048 ms limit. Simultaneous deadlines still need only two samples when no ordinary input can commit.

[Flow edits](language.md#can-someone-change-a-decision) are separate steps. Each participant keeps its own undo stack, up to 256 saved records. A reversible commit saves the previous record and an irreversible commit clears the stack. The checker refuses to mark a stage as finished while an exposed undo is available.

For journals, the [participant](../Fox/Flow/Participant.lean) keeps the amounts on live receipts in order. Receipt 1 is the newest live receipt in that revision. Equal amounts still have separate positions. The graph considers fresh, authorized submissions at the current revision. The host must map positions to actual receipt IDs and authenticate the actor. To check IDs, revisions and retries in an actual log, use `Audit.replayJournal`.

Consider two participants. The first can save any amount from 1 through 316 and finish. The second can accept one fixed offer and finish. Either can go first. There are 634 configurations, including the fresh case. Once the first participant finishes, the [successor check](../Fox/Flow/Host.lean) rules out all 316 further inputs to it together, even while the second participant is still active. The host can still receive and refuse those inputs.

The [graph checker](../Fox/Flow/Graph.lean) compares destinations in traversal order when possible. If several inputs reach the same destination, it checks membership in both directions.

## Generate and recover a decision

The compiler generates a Lean library and a companion proof. Keep imported libraries next to the process. Recovery expands the selected declarations under their local names. The recovered file uses integer minor units, zero-based choice labels, inlined policies and expanded collection fields. Comments retain the original scale, label order and policy definitions. Use `--against` to check those declarations against the original source.

```sh
./vow generate --out /tmp/shop examples/refund.vow
./vow verify examples/refund.vow /tmp/shop/App_Shop_Returns.proof.lean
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

### Save a decision and its work together

Start with `initial`. Call `post store id revision now input` with a delivery ID, the current revision, a monotonic time in milliseconds and `.event e`, `.wake` or `.undo`. The [runtime](../Fox/Application/Runtime.lean) applies a due expiry first. An undo restores the last reversible record. Publication in [Budget](../examples/budget.vow) clears the undo stack.

On success the result contains the answers and the next store. Save the whole store only if the previous revision still matches. Every processed delivery consumes its ID, including an ordinary refusal or an early wake. A retry of that ID returns `Duplicate`. The outbox retains the requests in order, including repeated identical requests. The theorem `Runtime.posts_sound` proves that this order survives any number of turns and that a processed ID stays blocked after later posts. Use the case key and position in that list to identify each request. The host must persist the store, schedule wake-ups and handle delivery retries.

[Printing](../examples/printing.vow) uses `postJournal book id revision command`. Begin with an empty `Journal.Book`. An ordinary command carries a record with its fields in declaration order. Adjustments supply the operation, actor, receipt and amount. Authenticate the actor before submission. Only accepted journal entries advance the revision. Save the returned book and any work together.

To replay a process, pass the ordered list of `Runtime.Command` values to `Runtime.replay machine initial`. The result includes the final store and the requests from each turn. Use `Delivery.requests encode batches` to number those requests and [compare the receiver's receipts](semantics.md#delivery-after-a-crash) with the replay. Use the same payload encoding as the sender.

If several requests were in flight, call `Delivery.resume model key encode save update start batches ack sent rows`. The sender supplies the numbers acknowledged and sent. The receiver supplies its ordered receipts. On success, persist the restored inbox and acknowledgement count together, then send the pending requests in order. Use `Delivery.identify model key` to recover each request ID.

`Runtime.nextWake machine store` gives the first millisecond when the timer is overdue. For journals and flows, [`Audit.replayJournal` and `Audit.replayFlow`](../Fox/Application/Audit.lean) check the commands supplied by the host.

### Generate a flow

```sh
./vow generate --out /tmp/dispatch examples/dispatch/flow.vow
./vow verify examples/dispatch/flow.vow /tmp/dispatch/App_Dispatch_Flow.proof.lean
./vow extract --against examples/dispatch/flow.vow /tmp/dispatch/App_Dispatch_Flow.lean
```

`start n` opens a checked population size. Pick an attempt from `available population` and call `dispatch population attempt`. The choices use the graph's representative keys and delays. A successful batch returns the new population and outward work. A refusal or blocked batch returns `none`. Keep the participant certificates alongside the flow proof. Extraction prints the flow file and `--against` compares the participants and their imports as well.

### Compare recovered rules

The [reader](../Fox/Application/Extract.lean) imports only Lean's standard library. It reads constructors, range tests, matching, guards, answers and work from the executable code. Comments retain declarations such as contracts and examples. Extraction never executes the input file. The [driver](../Fox/Application.lean) checks that the result regenerates the same library. Arbitrary edits and reformatting can invalidate the target format.

Try changing the payment comparison in a copy of the library. `extract` prints the changed rule. With `--against`, it reports the difference. Comparison ignores comments, layout, redundant parentheses and local binding names. It expands shared handlers and names arguments in field order. It retains expression structure, clause order, refusal reasons and every request, including duplicates. The [roundtrip theorem](../Fox/Application.lean) establishes successful independent recovery of the normalized process whenever generation succeeds. The [flow theorem](../Fox/Application/Flow.lean) covers the exact source and its dependencies. A contract describes intent and can change without altering a handler. Use `--against` to detect such changes, or `verify` for the exact snapshot.

## What does Lean prove?

The compiler generates the proof. A person still has to decide whether the contracts describe the right policy.

`check` evaluates batches of history formulas directly when every value is known. It sends symbolic integer constraints to [Z3](../Fox/Check/Solver.lean), then evaluates returned assignments against the actual formulas. It relies on Z3 to rule out violations. Identical formulas in one batch share a solver query. A five-second timeout can therefore affect several named claims. The report lists each one. The saved script and certificate retain every obligation. With `prove`, Lean checks the witnesses and proves the exclusions. A saved certificate needs the matching Vowfox library and Lean toolchain. It needs no running solver.

Open the saved certificate and look for the theorem you want to check. Process theorems are in the `Generated` namespace. The [certificate generator](../Fox/Certificate/Generate.lean) writes the proof for your file. The links below lead to the general results it uses.

| Result | What it establishes |
| --- | --- |
| `exactInput`, `sourceDerived`, `bound` | The embedded UTF-8 lines agree with the byte snapshot. The [parse trees](../Fox/Syntax/Derivation.lean) consume those tokens under the checked grammar. [Binding](../Fox/Certificate/Source.lean) reconstructs the process, history policy and extension queries. |
| `sameQueries`, `evidence`, `verified` | The evidence covers the reconstructed [obligations](../Fox/Decision/Obligations.lean). The [soundness theorem](../Fox/Decision/Soundness.lean) gives one enabled answer on each admitted input, with field bounds, invariants and step contracts checked. |
| `sourceDecision`, `execution` | The separately interpreted handlers agree with the checked decisions. The [interpreter](../Fox/Decision/Replay.lean) returns the answer of the typed program. |
| `extensionsVerified`, `journalVerified` | [Extension checks](../Fox/ExtensionProof.lean) cover [exchanges](../Fox/Extension/Exchange.lean), [commitments](../Fox/Extension/Commitment.lean) and [journal adjustments](../Fox/Extension/JournalProof.lean). For a journal, replay checks the supplied histories, entry IDs, revisions and accounting. |
| `historyVerified`, `editsVerified` | [Search](../Fox/History/Soundness.lean) and [induction](../Fox/History/Cycle/Induction.lean) establish covers, request limits, attempt key uniqueness and progress under the stated assumptions. [Edit proofs](../Fox/History/Cycle/Projection.lean) relate accepted posts and restorations to that history model. |
| `graphExact`, `assertionsVerified`, `hostVerified` | The [flow graph](../Fox/Flow.lean) covers the specified successful batches. The [transfer proof](../Fox/Flow/Transfer.lean) carries the assertions over to the host model for the declared populations. |
| `payloadCoverage` | Every valid input has a [representative](../Fox/Flow/Dispatch.lean) that preserves numeric values, fixed keys and all key comparisons with other fields and saved keys. |
| `delayAgrees`, `timedAgrees`, `storedTimer` | The timer table matches the source and a [timed turn](../Fox/Timed.lean) processes expiry before a late message. |
| `examplesVerified` | Lean replays every declared example from its specified starting record. |
| `runEncoded` | Encoding the generated answer gives exactly the result of `decideStep` on the bound program. |
| `postVerified`, `postJournalVerified` | Process turns preserve reachability, invariants and outbox order. Journal submissions preserve consistency from a consistent book. |
| `replayVerified` | Replaying an accepted command log from the initial store yields a reachable, valid record, the exact ordered requests and distinct processed IDs. |
| `deliveryVerified` | After a successful replay and receipt check, the receiver state follows from applying the recorded prefix of the outbox in order. The last acknowledgement may still be in flight. |
| `resumeVerified` | The recovered receipts and pending requests account for the entire replayed outbox. Retrying a recorded delivery leaves the restored inbox unchanged. |
| `clockCoverage`, `schedulerExact` | The sampled delays preserve expiry and priority, including ties with a second timer that can start during the wait. |
| `dispatchStep` | A successful call to the flow adapter is a permitted host step. |
| `acceptsExactly`, `runAgrees` | The emitted library accepts precisely the typed inputs. On every such input its answer agrees with the source, including fields, reasons and ordered work. |

The checks depend on choosing the right files and on the definitions of the grammar, types and binding. A successful proof does not establish that the written rules reflect a real agreement. The host must authenticate sources, order events for each case, persist the record and work together, deliver requests and wake waiting cases. Checking a receipt cannot establish that the bank sent it.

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
