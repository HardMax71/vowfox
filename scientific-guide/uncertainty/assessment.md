# What remains between a checked rule and a live case?

This assessment uses [v0.3.1](https://github.com/HardMax71/vowfox/releases/tag/v0.3.1) as the baseline. The [companion paper](uncertainty.pdf) gives the mathematical assumptions. The changes here are in the source checkout. The release tag, monograph and archived proof bundle retain their historical contents.

**Keep one decision function.** A business owner should be able to change a refund threshold once, let an investigator compare its meaning with the approved edition, and let every caller execute that same choice. A generated handler in each application would create another decision to maintain. There is still a real integration job. Someone has to decide what an incoming fact means, who may assert it, and which host operations must depend on the result.

## From an interview to an approved change

1. **Write the disputed alternatives.** If the client said “over fifty”, preserve both interpretations. Keep confirmed examples and exact work expectations independently of the edited file. Check each definition in full. An input outside every rule is a question for the client. A default refusal can mask a missing positive rule even with full route coverage.
2. **Compare with the last approved edition.** [The expense example](../../runtime/examples/expenses.fox) still sends every receipt of 5,000 cents or more for review after a director threshold moves from 10,000 to 20,000. The edit removes separate protection over 10,000 through 19,999. A simultaneous change of a shared helper and its check can hide the intended distinction. Ask about the exception that the removed clause used to prohibit.
3. **Separate what happened from what could be allowed.** [The comparison](../../Fox/CLI/Diff/Contracts.lean) checks both directions on the common part of a named clause. It first looks for the permitting handler’s actual answer that would fail the other clause. A real example must replay and satisfy every active clause on its own side. If necessary it tries a hypothetical typed reply and lists any clauses still blocking it. This last search tries selected reply shapes. Its silence cannot prove equal permissions. An exact input interval is printed only after a separate check of the entire proposed union.
4. **Ask a concrete question.** A [probe](../../Fox/CLI/Diff/Probe.lean) supplies a wire request accepted by both ordinary evaluators. Compare the full replies. Use `ask` to select from these and other questions or add independently observed cases. The [worked example](../../docs/content/docs/verification/checks/commands.md#choose-the-next-question) covers the exact cutoff. Store the source edition alongside observations. An agent should translate a question into customer terms, then record only what the owner actually confirmed.
5. **Find a history when possible.** An input of the right type can describe an unreachable frame. [The bounded search](../../Fox/CLI/Diff/Trace.lean) starts at `fresh` and compares ordered work. The five-event [merge example](../../runtime/examples/README.md#can-a-stale-revision-get-merged) still exposes a stale merge. A separate control moves an expense threshold, keeps both explicit branches, and finds different work at an amount absent from the source examples. The search uses up to 128 inputs, 512 product nodes and eight steps per search. It skips records with keys, undo, timers and journals. `work_search` reports unsupported or inconclusive searches. A deadline probe asks about a particular frame instead.
6. **Approve a policy, then bind the exact artefact.** Check the independent examples, negative cases, assumptions, thresholds, work limits, proof and intended edition. [Pack and compare](../../runtime/README.md#bind-a-plan-to-a-source-proof) the actual file that will run. A diff, an interview, a successful replay and a certificate answer different questions. None establishes that an omitted obligation never existed.

### Why the bundle format changed

In a copy of [the review flow](../../docs/examples/review/flow.fox), replace `check possible(finished)` with `check ((always(not Legal.Signed)))`. This deliberately false child assertion should fail after submission and two signatures. Version 0.3.1 proved, verified and packed the parent while explicitly listing the assertion as omitted. Rechecking the same parent and its old certificate now fails at the importing alias. So do `recertify` and `pack --proof --against`.

The worker prepares an already approved source bundle without running a verifier. During this experiment the corrected checker rejected the old proof while the worker still accepted its bundle. The [format check](../../Fox/CLI/Pack.lean) now refuses all version 2 bundles before readiness. Repack from source, including ordinary policies. A version number cannot prevent deliberate replacement. The host still has to protect the exact approved bytes.

### What the question planner guarantees

The [planner](../../Fox/Inquiry/Questions.lean) considers all subsets of the surviving candidate indices. Every informative question leads to proper subsets already evaluated. The objective counts the worst number of remaining questions to identify the complete answer vector on this panel. There is no assumed prior. Earlier rows break ties. At eight candidates and 128 probes there are at most 256 subsets and 32,768 subset/question pairs. This bounds the planning table, not source verification or the length of a history.

One row is one independent hypothetical call. The same saved frame or committed history is supplied to every candidate. A decoding error or inconclusive time is never treated as a policy vote. `observed` is compared by JSON value with the complete raw reply, including the final frame, ordered answers, work and wake. Object member order does not matter. Array order does. An empty survivor set produces an inclusion-minimal conflicting subset by deleting redundant observations. It need not be the shortest possible conflict. No existing reply proves a hypothetical case was reachable, that an agent picked the correct alternatives, or that a historical implementation was authorised.

The two extreme failure modes are important. After a deadline changes, asking only about the final state can miss a newly accepted late signature. Conversely, when an independent prohibition disappears, every executable reply may still agree. Ask who may waive the remaining rule. A larger behavioural test suite alone cannot answer that question.

## What must survive a correction?

The [consulting example](../../runtime/examples/screen.fox) grades each complete report. The pairs (50,90) and (90,50) are both weak. Pair the same marginal values as (50,50) and (90,90) and the evidence now includes a strong report. Keeping just the ranges changes who can decide. Three support flags suffice for the append-only rubric. A borderline recommendation preserves both choices. The principal must resolve competing bands explicitly.

Suppose two named reviewers can withdraw their reports. In one world A reports weak and B strong. In another A reports strong and B weak. Even the band counts agree. Withdraw A and the remaining support is different. For a finite roster of `n` reviewers and `b` independent bands, if each reviewer can be absent or report any band, all `(b+1)^n` assignments can be distinguished. To isolate any one reviewer, withdraw all other names. An absent withdrawal must be harmless in this argument. [Retention.exact_requires_identity](Retention.lean) proves that any sufficient summary is injective on the labelled assignments. The assignments themselves meet the bound. Restricting withdrawals or observations changes the theorem.

The same issue appears in actual journals. [history.py](history.py) supplies two histories with the same job, count and revision but different receipt IDs. One correction commits. The other returns `UnknownReceipt`. A snapshot of the visible business fields would give the wrong answer in one history.

| Prior accepted entries | Compact input bytes | Compact reply bytes |
| ---: | ---: | ---: |
| 1 | 188 | 490 |
| 16 | 1,522 | 2,252 |
| 64 | 5,842 | 7,964 |
| 256 | 23,436 | 31,284 |
| 512 | 46,988 | 62,516 |

The table measures UTF-8 bytes after compact serialisation for one additional press count in [printing.fox](../../docs/examples/printing.fox). It excludes the line delimiter and transport costs. A fixed positive entry width alone forces at least quadratic cumulative traffic if the entire prefix travels on every call. These figures are sizes, with no throughput claim.

A future checkpoint must preserve equality of all future replies for every permitted correction, duplicate, reversal, expiry and continuation. It must bind the exact edition, participant and case. A proof for an append-only summary does not cover withdrawal. Where exact history matters, discarding entries requires either that proof or an explicit business rule closing earlier rights. Keep the current history interface until the replacement meets these conditions.

## Clocks, children and authority

| Pressure | Current evidence and decision |
| --- | --- |
| Uncertain time | [The interval theorem](../../Fox/Application/ClockWindow.lean) applies to an ordinary timed frame. Store the returned age range. When it crosses expiry, retain the previous state and obtain better evidence. Calendar rules, business days, late arrival and retroactive amendments require an authority for occurrence time and a rule about finality. |
| Many deadlines | Each case returns a wake hint. A host may index wake times in one queue and recheck the case when it is polled. A retry in the same stage preserves the origin. A poll cannot reconstruct the arrival time of an earlier request. No database or scheduler belongs in the evaluator. |
| Child checks | The released parent checker omitted a local assertion wrapped in redundant parentheses. The [regression](../../tests/CLITests/Nested.lean) checks both aliases and the three-step counterexample. Carry only the supported local safety form. `possible`, completion, deadlock, nested temporal operators and compound claims can change meaning under composition. Restate intended outer claims. Recheck old certificates against the updated checker. |
| Identity and quorum | A count of two completions cannot distinguish sets {A,B} and {A,C} when B retries. [Parallel.lean](../background/Parallel.lean) treats the membership lower bound. Declare identity, equality across roles, lifetime, revocation and reuse before adding keyed collections. A badge number shared by two departments need not identify one person. |
| Conflicting work | Separate caps on `Advance` and `Pay` can allow both transfers. [payment.fox](../../runtime/examples/payment.fox) models one transfer port with an explicit stage. If an advance is a reservation, that would be the wrong model. The same test applies to approvals and shared physical capacity. |
| Arrival order | Two local permissions can each look safe while jointly spending the last seat. Give a named role the authority to arbitrate. Keep the batch and every issued request in order. A proof of possible completion is weaker than a guarantee that every fair run completes. [Flow checks](../../docs/content/docs/verification/flow-checks/limits.md) describe the population and search limits. |
| Counters | A debt of three and a debt of four look identical after clipping at three. Three recoveries settle only the former. For arbitrary debt, continuing with exactly the smaller debt in recoveries distinguishes every pair. No fixed finite table can implement this exact rule. A referral limit requires a new approved rule. |
| Types and arithmetic | Preserve nominal keys, exact amounts and explicit alternatives. A key, a role and an authenticated person are different facts. A host must retain the decimal scale and avoid rounding large integers. For a new rate operation first specify the unit, intermediate bounds, rounding point and treatment of reversals. No general untyped field or host callback is needed for these examples. |

## Existing applications and new ones

For an existing service start at the last point that can authorise work. Identify every path to that operation, including retries, administrative overrides and recovery jobs. Replay redacted observations or compare shadow replies with effects disabled. Check one deliberately wrong action at the actual boundary. For a new service arrange the same boundary before the first handler is written. In both, a successful integration must consume the **whole** reply. A refusal after expiry can still carry new state and work.

The [execution fixture](../../runtime/examples/README.md#can-a-completed-run-still-beat-a-cancellation) runs 18 turns under each of two policies. A cancellation request can leave completion eligible. Immediate cancellation produces the other winner. The comparison uses recorded fixtures and the local evaluator. It does not inspect a live deployment or prove that a service cannot bypass the call.

The [prepared-machine equality](../../Fox/Application/Prepared.lean) and [ordinary wire equality](../../Fox/Portable/Call.lean) say what the shared Lean path computes. [Delivery proofs](../../Fox/Application/Delivery.lean) make assumptions about identities, matching payloads and audit rows explicit. Host authentication, clock quality, storage freshness, concurrent publication and external execution remain outside those statements. Preserve the verified Lean library route for Lean callers. Keep application-specific generators, arbitrary source extraction and duplicate mapping files retired.

## One edition or no change

The [list boundary](../../Fox/Migration/Rows.lean) checks two batches against the same independent roster, accepts a different row order, and rejects duplicated, missing, stale or unexpected records. A successful result implies the [cohort conditions](../../Fox/Migration/Cohort.lean). The [saved-record theorem](../../Fox/Migration/Population.lean) adds preservation obligations for receipts, pending work, undo, clocks and deliveries. These are Lean interfaces. The CLI remains a conservative compatibility check.

Completeness of the roster, correctness of the local and joint requirements, and future preservation of the old rights are separate premises. [The seat and deadline experiments](editions/) show why. For a particular snapshot, the implementation must retain **all** current records unless the complete target passes. Never infer approval from the percentage of alternative starting populations that passed. Uncertain age, approximate memory and learned policy choices give no licence to discard one customer's entitlement.

## Remaining work in order of evidence

1. **Long histories.** The wire-size experiment justifies investigating checkpoints. Use two histories with identical visible fields and different receipt rights as the first rejection test. Prove a continuation law before changing the interface.
2. **Policy review across time and composition.** A wake probe and a short fresh trace cover different cases. A wider comparison needs an explicit correspondence between states, hidden child inputs, environmental assumptions, clock origins, private history and issuer identities. If there is no correspondence, report the comparison as unresolved. Keep policy dependencies and approved examples visible across multiple edits.
3. **Human validation.** Test whether intended readers can predict a withheld case after seeing a changed obligation, and whether they can distinguish changed permissions from changed behaviour. Record omissions and confident errors separately. The executable experiments measure neither comprehension nor whether every real client requirement was elicited.

The evidence supports changes at the decision boundary and in the questions reviewers can ask. It gives no universal expressibility result for arbitrary organisations, hidden information, unlimited histories or unavailable authority. A defensible sufficiency claim names the process, legal histories, observations, required choices, resource bounds and proof of correspondence.
