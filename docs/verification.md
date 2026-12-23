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

Run these commands from the repository root after [installation](../website/content/get-started.md#build-from-source). On systems without a POSIX shell, use `lake exe fox` in place of `./vow`.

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
| `generate` | Vowfox recovered the rules from the generated library and Lean checked the library's decisions. |
| `extract` | The library fits the supported format. Add `--against` to compare it with a particular source. |

Give `check` and `prove` one or more process or flow files. Keep each file's dependencies in the same directory. With `--out`, the compiler keeps a review, the queries for Z3 and, for `prove`, the Lean certificate. Without it, the proof is checked in a temporary directory.

For the refund example, open `/tmp/shop/Shop_Returns.review.md`. To repeat either part of the check, run the following commands.

```sh
z3 /tmp/shop/Shop_Returns.smt2
lake env lean /tmp/shop/Shop_Returns.lean
```

The first command asks Z3 the individual questions again. A satisfying assignment is good news when a rule needs an example and bad news when the question asks whether a contract can fail. The second command rechecks the proof against the source saved in the certificate. Run `prove` again to check an edited source file.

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

## Will a customer get an answer?

```sh
./vow prove --out /tmp/support examples/support.vow examples/countdown.vow
```

In [Support](../examples/support.vow) the first promise is to stop waiting for the agent. It depends on timer delivery. The second is to request a reply. It also depends on a person answering the ticket. Neither promise establishes that the customer received the message.

A fair event must eventually commit if it stays continuously available. The checker looks for an eligible payload using saved fields and values at the ends of the declared ranges. In [Countdown](../examples/countdown.vow) a tick carrying 3 is refused, while 5 works. The proof must cover every accepted value. It also checks that the assumptions allow a continuation.

A countdown can start at 100,000 and pause indefinitely between ticks. Vowfox can prove progress without trying every starting value. It checks that pauses never increase the budget and every accepted tick either finishes the case or reduces the budget. A nonnegative budget cannot decrease forever.

For cycles the checker looks for a common fair event throughout a group of stages or a fair timer in one stage. A timer can interrupt the availability of an ordinary event. Where necessary the checker tries the sum of integer fields as a decreasing quantity. To bound requests it computes an allowance for each stage and checks how every decision spends it.

Undo can increase a counter. The proof for edited histories therefore uses a separate argument. It allows valid adjustments within a stage and restoration across reversible decisions, preserving the accumulated work. This covers more changes than a real stack or journal permits. The checker can return inconclusive when it needs a tighter description. Covers and progress sources still need a witness without edits.

The alternative search stops at depth 16 or a budget of 2,000 prefixes and candidates. It can compare several actual attempt keys. The inductive uniqueness check currently requires at most one send of the exchange per case.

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

The search has limits of 64 cases, 2,000 configurations, 100,000 batch attempts per graph, 256 deliveries per batch, 2,048 payload combinations per accepted endpoint and a 2,048 ms sampling horizon for multiple clocks. A single five-minute timer does not require checking every millisecond. An unrestricted instant input exceeds the payload budget. An `offer` fixes a payload and narrows the claim. Participants with private undo stacks or journals cannot yet join a flow.

## Generate and recover a decision

Use a self-contained process without imports, expiry handlers, undo or a journal. The generated library is a pure Lean function. Your application looks up the current record and supplies the next event.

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

The [reader](../Fox/Extract.lean) imports only Lean's standard library. It reads constructors, range tests, matching, guards, answers and work from the executable code. Comments retain declarations such as contracts and examples. Extraction never executes the input file. The [driver](../Fox/Application.lean) checks that the result regenerates the same library. Arbitrary edits and reformatting can invalidate the target format.

Try changing the payment comparison in a copy of the library. `extract` prints the changed rule. With `--against`, it reports the difference. Comparison ignores comments, layout, redundant parentheses and local binding names. It expands shared handlers and names arguments in field order. It retains expression structure, clause order, refusal reasons and every request, including duplicates. Generation checks this round trip for each file.

## What does Lean prove?

The compiler generates the proof. A person still has to decide whether the contracts describe the right policy.

`check` sends integer constraints to [Z3](../Fox/Solver.lean), then evaluates returned assignments against the actual formulas. It relies on Z3 to rule out violations. With `prove`, Lean checks the witnesses and proves the exclusions. A saved certificate needs the matching Vowfox library and Lean toolchain. It needs no running solver.

The table lists the main results to inspect in a certificate. Process results are in the `Generated` namespace.

| Result | What it establishes |
| --- | --- |
| `exactInput`, `sourceDerived`, `bound` | The embedded UTF-8 lines agree with the byte snapshot. The [parse trees](../Fox/Derivation.lean) consume those tokens under the checked grammar. [Binding](../Fox/Source.lean) reconstructs the process, history policy and extension queries. |
| `sameQueries`, `evidence`, `verified` | The evidence covers the reconstructed [obligations](../Fox/Obligations.lean). The [soundness theorem](../Fox/Soundness.lean) gives one enabled answer on each admitted input, with field bounds, invariants and step contracts checked. |
| `sourceDecision`, `execution` | The separately interpreted handlers agree with the checked decisions. The [interpreter](../Fox/Replay.lean) returns the answer of the typed program. |
| `extensionsVerified`, `journalVerified` | [Extension checks](../Fox/ExtensionProof.lean) cover exchanges, commitments and legal journal adjustments. For a journal, replay checks the supplied histories, entry IDs, revisions and accounting. |
| `historyVerified`, `editsVerified` | [History proofs](../Fox/Cycles.lean) establish covers, request limits, attempt keys and progress under the stated assumptions. [Edit proofs](../Fox/HistoryProjection.lean) relate accepted posts and restorations to that history model. |
| `graphExact`, `assertionsVerified`, `hostVerified` | The [flow graph](../Fox/Flow.lean) covers the specified successful batches. The assertions hold for the declared populations under the host model with its key and time representations. |
| `acceptsExactly`, `runAgrees` | The emitted library accepts precisely the typed inputs. On every such input its answer agrees with the source, including fields, reasons and ordered work. |

The checks depend on choosing the right files and on the definitions of the grammar, types and binding. A successful proof does not establish that the written rules reflect a real agreement. The host must authenticate sources, order events for each case, persist the record and work together, deliver requests and wake waiting cases. Checking a receipt cannot establish that the bank sent it.
