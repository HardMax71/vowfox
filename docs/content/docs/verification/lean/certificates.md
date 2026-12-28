---
title: Read a Lean certificate
sidebar:
  label: Find a theorem
  order: 1
---

A manager sends two approvals for one [refund](../../../../examples/refund.fox). The shop wants to rule out two payment requests on **any** sequence of events. Run `./vowfox prove --out /tmp/shop examples/refund.fox` and open `/tmp/shop/Shop_Returns.lean`. Look for `examplesVerified` for the recorded approvals and `historyVerified` for the claim across histories.

## What does Lean prove?

The compiler generates the proof. A person still has to decide whether the contracts describe the right policy.

`check` evaluates batches of history formulas directly when every value is known. It sends symbolic integer constraints to [Z3](../../../../../Fox/Check/Solver.lean), then evaluates returned assignments against the actual formulas. It relies on Z3 to rule out violations. Identical formulas in one batch share a solver query. A five-second timeout can therefore affect several named claims. The report lists each one. The saved script and certificate retain every obligation. With `prove`, Lean checks the witnesses and proves the exclusions. A saved certificate needs the matching Vowfox library and Lean toolchain. It needs no running solver.

Open the saved certificate and look for the theorem you want to check. Process theorems are in the `Generated` namespace. The [certificate generator](../../../../../Fox/Certificate/Generate.lean) writes the proof for your file. The links below lead to the general results it uses.

## Process rules and histories

| Result | What it establishes |
| --- | --- |
| `exactInput`, `sourceDerived`, `bound` | The embedded UTF-8 lines agree with the byte snapshot. The [parse trees](../../../../../Fox/Syntax/Derivation.lean) consume those tokens under the checked grammar. [Binding](../../../../../Fox/Certificate/Source.lean) reconstructs the process, history policy and extension queries. |
| `sameQueries`, `evidence`, `verified` | The evidence covers the reconstructed [obligations](../../../../../Fox/Decision/Obligations.lean). The [soundness theorem](../../../../../Fox/Decision/Soundness.lean) gives one enabled answer on each admitted input, with field bounds, invariants and step contracts checked. |
| `sourceDecision`, `execution` | The separately interpreted handlers agree with the checked decisions. The [interpreter](../../../../../Fox/Decision/Replay.lean) returns the answer of the typed program. |
| `extensionsVerified`, `journalVerified` | [Extension checks](../../../../../Fox/ExtensionProof.lean) cover [exchanges](../../../../../Fox/Extension/Exchange.lean), [commitments](../../../../../Fox/Extension/Commitment.lean) and [journal adjustments](../../../../../Fox/Extension/JournalProof.lean). For a journal, replay checks the supplied histories, entry IDs, revisions and accounting. |
| `historyVerified`, `editsVerified` | [Search](../../../../../Fox/History/Soundness.lean) and [induction](../../../../../Fox/History/Cycle/Induction.lean) establish covers, request limits, attempt key uniqueness and progress under the stated assumptions. [Edit proofs](../../../../../Fox/History/Cycle/Projection.lean) relate accepted posts and restorations to that history model. |
| `delayAgrees`, `timedAgrees`, `storedTimer` | The timer table matches the source and a [timed turn](../../../../../Fox/Timed.lean) processes expiry before a late message. |
| `examplesVerified` | Lean replays every declared example from its specified starting record. |

## Flows and timers

For [dispatch](../../../../examples/dispatch/flow.fox), the proof covers all permitted uses of the packing bench in the declared populations. For [shared support](../../../../examples/shared.fox), it also has to account for elapsed time. For [Release](../../../../examples/review/release.fox), a flow that uses another flow, the certificate holds the text of both files. Lean puts the inner flow in place itself and compares the result with the model it checked.

| Result | What it establishes |
| --- | --- |
| `batchesTotal`, `hostVerified` | Lean transfers batch safety and the assertion results from `searchClaims` to the [declared populations](../../semantics/cutoffs.md#how-many-cases-does-a-check-need). |
| `graphExact`, `assertionsVerified`, `searchVerified` | The [flow graph](../../../../../Fox/Flow/Evidence.lean) covers the specified successful batches. The [transfer proof](../../../../../Fox/Flow/Transfer.lean) carries the assertions over to the host model for the explored populations. |
| `NumericGraph.certified`, `numericVerified` | The [interval proof](../../../../../Fox/Flow/Numeric/Soundness.lean) covers every permitted input. For every combination of saved amounts in the [participant intervals](../flow-checks/limits.md#what-if-a-price-has-99999-possible-values), it supplies a witness for each outgoing edge. The [transfer theorem](../../../../../Fox/Flow/Transfer.lean) preserves the observations, deadlocks and paths of all represented records. |
| `controlsChecked`, `zonesChecked`, `searchVerified` | Lean reconstructs the guards and decisions, checks the assertions and proves that they hold on host paths for each explored population. The proof covers [joint tables](../../../../../Fox/Flow/Zone/Bridge.lean), [symmetry reduction](../../../../../Fox/Flow/Zone/Orbit.lean) and [independent cases](../../../../../Fox/Flow/Zone/Composition.lean). |
| `batchesChecked`, `searchTotal` | The [batch proof](../../../../../Fox/Flow/Zone/Safety.lean) rules out errors on every permitted attempt at every reachable state. A refusal remains a valid result. |
| `payloadCoverage` | Every valid input has a [representative](../../../../../Fox/Flow/Dispatch.lean) that preserves numeric values, fixed keys and all key comparisons with other fields and saved keys. |
| `clockCoverage`, `schedulerExact` | The sampled delays preserve expiry and priority, including ties with a second timer that can start during the wait. |
| `dispatchStep`, `Host.dispatch_eq` | A successful dispatch is a permitted step. The [host proof](../../../../../Fox/Flow/Host.lean) shows that checking the selected attempt gives the same answer as looking it up in the full list. |

## Generated decisions and delivery

| Result | What it establishes |
| --- | --- |
| `runEncoded` | Encoding the generated answer gives exactly the result of `decideStep` on the bound program. |
| `postVerified`, `postJournalVerified` | Process turns preserve reachability, invariants and outbox order. Journal submissions preserve consistency from a consistent book. |
| `replayVerified` | Replaying an accepted command log from the initial store yields a reachable, valid record, the exact ordered requests and distinct processed IDs. |
| `deliveryVerified` | After a successful replay and receipt check, the receiver state follows from applying the recorded prefix of the outbox in order. The last acknowledgement may still be in flight. |
| `resumeVerified` | The recovered receipts and pending requests account for the entire replayed outbox. Retrying a recorded delivery leaves the restored inbox unchanged. |
| `acceptsExactly`, `runAgrees` | The emitted library accepts precisely the typed inputs. On every such input its answer agrees with the source, including fields, reasons and ordered work. |

The checks depend on choosing the right files and on the definitions of the grammar, types and binding. A successful proof does not establish that the written rules reflect a real agreement. The host must authenticate sources, order events for each case, persist the record and work together, deliver requests and wake waiting cases. Checking a receipt cannot establish that the bank sent it.

[Profile a slow certificate](profile.md).
