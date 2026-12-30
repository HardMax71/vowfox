# What remains between a checked rule and a live case?

This assessment uses [v0.3.1](https://github.com/HardMax71/vowfox/releases/tag/v0.3.1) as the baseline. The [companion paper](uncertainty.pdf) gives the mathematical assumptions. The changes here are in the source checkout. The release tag, monograph and archived proof bundle retain their historical contents.

**Keep one decision function.** A business owner should be able to change a refund threshold once, let an investigator compare its meaning with the approved edition, and let every caller execute that same choice. A generated handler in each application would create another decision to maintain. There is still a real integration job. Someone has to decide what an incoming fact means, who may assert it, and which host operations must depend on the result.

## From an interview to an approved change

1. **Write the disputed alternatives.** If the client said “over fifty”, preserve both interpretations. Keep confirmed examples and exact work expectations independently of the edited file. Check each definition in full. An input outside every rule is a question for the client. A default refusal can mask a missing positive rule even with full route coverage.
2. **Compare with the last approved edition.** [The expense example](../../runtime/examples/expenses.fox) still sends every receipt of 5,000 cents or more for review after a director threshold moves from 10,000 to 20,000. The edit removes separate protection over 10,000 through 19,999. A simultaneous change of a shared helper and its check can hide the intended distinction. Ask about the exception that the removed clause used to prohibit.
3. **Separate what happened from what could be allowed.** [The comparison](../../Fox/CLI/Diff/Contracts.lean) checks both directions on the common part of a named clause. It first looks for the permitting handler’s actual answer that would fail the other clause. A real example must replay and satisfy every active clause on its own side. If necessary it tries a hypothetical typed reply and lists any clauses still blocking it. This last search tries selected reply shapes. Its silence cannot prove equal permissions. An exact input interval is printed only after a separate check of the entire proposed union.
4. **Ask a concrete question.** A [probe](../../Fox/CLI/Diff/Probe.lean) supplies a wire request accepted by both ordinary evaluators. Compare the full replies. Use `ask --auto` to discover questions or add independently observed cases. Record partial facts with their source. A client intention and a log observation may conflict. The [worked example](../../docs/content/docs/verification/checks/commands.md#choose-the-next-question) covers the exact cutoff. Store the source edition alongside observations. An agent should translate a question into customer terms, then record only what the owner actually confirmed.
5. **Find a history when possible.** An input of the right type can describe an unreachable frame. [The bounded search](../../Fox/CLI/Diff/Trace.lean) starts at `fresh` and compares ordered work. The five-event [merge example](../../runtime/examples/README.md#can-a-stale-revision-get-merged) still exposes a stale merge. A separate control moves an expense threshold, keeps both explicit branches, and finds different work at an amount absent from the source examples. The search uses up to 128 inputs, 512 product nodes and eight steps per search. The [paired execution search](#when-do-two-versions-first-disagree) can also follow clocks, saved undo frames, concrete keys and linked participants. A one-step probe can still be useful when neither search finds a path.
6. **Approve a policy, then bind the exact artefact.** Check the independent examples, negative cases, assumptions, thresholds, work limits, proof and intended edition. [Pack and compare](../../runtime/README.md#bind-a-plan-to-a-source-proof) the actual file that will run. A diff, an interview, a successful replay and a certificate answer different questions. None establishes that an omitted obligation never existed.

### When do two versions first disagree?

A deadline change can have three observable consequences at different points. On entry the host sees a new wake time. At expiry it may lose permission to deliver an event first. Once the host has delivered any required wakes, the order may receive different treatment. Each observation answers a different review question.

In the [checkout experiment](../../runtime/examples/README.md#what-does-an-extra-minute-buy), the parent is unchanged. An imported process extends the hold from 30 to 31 minutes. Both versions take the same order. At 1,800,001 ms only the proposal can immediately accept the payment. Calling the old version with the payment first gives a scheduling error. To learn what happens to the customer, send the old version its due wake, then the payment with zero additional delay. Its ordered requests release the stock and ask for reconciliation. The proposal ships.

**What is shared?** Start both versions fresh. Give each the same external event, case index and elapsed time. Each keeps its own records, elapsed ages, undo rights and committed history. For linked flows the roles, public inlets and field types must correspond by name. A hidden delivery is never a separate external choice. For every attempted size both flows must have checked the same number of cases. Delay runs from that case's previous commit. An attempt blocked on both sides adds no history. A disagreement on committing ends this path because the two reference times can now differ.

**What is checked?** The [search](../../Fox/CLI/Diff/Search.lean) suggests a sequence. Before reporting it, [replay](../../Fox/CLI/Diff/Execution.lean) rebuilds the two runs from the beginning with the same `Policy.decide` used by the caller. Lean's `replay_sound` establishes the chain of calls and unequal final results. The separate `availability_sound` establishes that the excluded side can decode the input and replay the history, yet cannot submit the input even for a blocked result. The other side returns a reply. This rules out a malformed payload as evidence of a scheduling difference.

The optional `afterScheduling` comparison starts just before that last attempt. It covers an external arrival at the first due instant. Each reported call carries a Lean equality to the evaluator's successful reply. The [independent replay test](../../runtime/tests/comparison.py) packs the two policies separately, checks the request sequence, replays the calls and compares the accumulated work. These checks cover the reported schedule. They establish neither that a host follows it nor that every legal scheduling choice gives that outcome.

| Edit in the test | Observation from fresh |
| --- | --- |
| Give the help desk six minutes instead of five | At 300,001 ms a wake requests human assistance only under the old rule. |
| Remove the right to undo a reservation | The amount and decision still agree. Only one version retains the previous draft. |
| Permit a second correction amount in a linked print run | After a count and a correction, only the proposal admits the new amount on the same receipt. No timer is involved. |
| Give dispatch a second packing bench | One purchase commits in both. The next case is blocked in one version and commits in the other. |
| Add an audit request inside a nested approval | A public signature now issues external work even though the parent files agree. |
| Extend two deadlines that expire together | The old flow requires both wakes, in order, before blocking the answer. The new flow accepts it immediately. |

**A measured miss.** The final control has one case, one input and nine steps. The first eight replies coincide. The ninth requests publication on one side and review on the other. The default search stops at depth eight and reports `inconclusive`. Independent replay shows the difference on step nine. [Exact comparison](frontiers.md) now finds and replays that ninth input. For any fixed depth, another common stage can move the distinguishing step past it.

The [input sampler](../../Fox/CLI/Diff/Inputs.lean) also limits payloads, clock readings and identities. Joint changes in two fields may be missed even on a short path. The search prunes repeated pairs of visible records and prioritises work and decisions over earlier clock changes. The selected trace need not be the shortest. A missing witness gives no equivalence guarantee. Only identical flow source and dependencies earn `unchanged` in the default comparison. The separate `diff --exact` can return `equivalent` by finite closure, symbolic equality of ordinary machines or equality of the bound models. Ordinary typed route comparisons retain their separate scope. A [journal comparison](../../Fox/CLI/Diff/Journal.lean) keeps a shared concrete command history, including identities and correction targets. Its search can establish a difference. Equal executable journal rules admit a [separate proof](../../Fox/Equivalence/Bound.lean) over arbitrary commands.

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

Even the list of current credits is insufficient. Open a job for 12 copies. With fresh IDs, amend the total to 15 or 16 and then back to 12. Repeat this pair `n` times with the same sequence of IDs in every run. All `2^n` choices yield the same state, revision and empty credit list. At a differing pair, retry its first command with the original ID and revision and amount 15. One answer is `Duplicate`, the other `ConflictingId`. Thus an exact summary with no other history available needs at least `2^n` distinguishable values, or at least `n` bits in the worst case. This construction uses the printing rules. The [executable check](../../runtime/tests/checkpoints.py) enumerates all 32 histories for five pairs and compares the 160 retries with full replay. [`retry_separates`](../../Fox/Portable/Checkpoint.lean) proves the distinguishing step for any well-formed command recorded differently under a common ID.

### Resuming without re-execution

The [journal checkpoint](../../runtime/#resume-a-journal) keeps the record, all accepted IDs and commands in order, and the current amounts including zeroes. A command's position recovers its expected revision. Progress entries identify the receipts in order, since adjustments replace an amount without moving its receipt. A reversal leaves a zero. The wire format also replaces repeated field names with schema order and recovers each authorised adjustment role from the policy.

The [Lean proof](../../Fox/Portable/Checkpoint.lean) first establishes this alignment for every prefix that replay accepts. Expansion then recovers the original book. Induction on an arbitrary future sequence proves `continuation`, even when compacting after every step. Both runs produce the same ordered answers, work and errors, and end with the same book after expansion. A failed attempt retains the previous book. In particular a refusal cannot consume an ID. The corollary `full_replay` compares successive checkpoints directly with restoring the entire accepted prefix before every attempt.

The [codec](../../Fox/Portable/CheckpointJson.lean) checks every output by decoding it and comparing the exact book and key dictionary. [`resume_saved`](../../Fox/Portable/Call.lean) applies that equality to the actual next turn, including input checks and reply formatting. The wire result is conditional on successful encoding. It starts at parsed JSON and establishes neither byte transport nor the provenance or freshness of a supplied checkpoint. Replaying a verified prefix is still available when the host cannot establish these facts. Never manufacture an empty prefix to recover from a failed load.

| Prior commits | Replay request (B) | Resume request (B) | Replay reply (B) | Resume reply (B) |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 188 | 373 | 490 | 572 |
| 16 | 1,522 | 723 | 2,252 | 1,351 |
| 64 | 5,842 | 1,877 | 7,964 | 3,896 |
| 256 | 23,436 | 6,642 | 31,284 | 14,386 |
| 512 | 46,988 | 13,043 | 62,516 | 28,467 |

[The experiment](history.py) submits one additional count to [printing.fox](../../docs/examples/printing.fox). The figures include the scope on resumed requests and all credits in both replies. They count compact UTF-8 JSON, excluding the line delimiter. Checksum lengths can vary with source edits. The script also reports the median of five round trips in one warm worker, alternating which form goes first. This excludes the one-time import. CI compares every business field and checks the byte saving at 512, with no speed threshold.

At 512 prior commits the request shrank by 72% and the reply by 54%. For a single prior commit, scope and format overhead cost more than the saving. Both paths use the [proved set scan](../../Fox/Extension/Journal.lean) for distinct receipt names. Resumption skips old business decisions but still decodes the retained commands, checks the ledger and writes a new checkpoint on each commit. Transporting every retained ID each time still incurs at least quadratic cumulative traffic over a growing run. A constant-size handle would move that information into a host store.

### What can a linked process forget?

At a completed batch boundary the internal delivery queue is empty. The next batch consults the full ordered population. Each participant contributes its concrete record, elapsed age, undo frames and live receipt amounts in position order. The caller retains issued work and delivery identities separately. Unlike a standalone journal, a flow receives fresh authorised commands and addresses receipt slots by position. The [participant theorem](../../Fox/Flow/Participant.lean) explains why that distinction matters.

A selected case alone cannot answer the next request. In [dispatch](../../docs/examples/dispatch/flow.fox), case 2 can be fresh while case 1 either holds the only bench or has released it. The same purchase blocks in one population and commits in the other. Even all stage names together are insufficient. Start two reservations together or one millisecond apart. After the first expiry, the other participant either requires an immediate wake or still has one millisecond left.

The [continuation theorem](../../Fox/Portable/FlowCheckpoint.lean) compares retaining the concrete population with reconstructing the committed prefix before every input. An error keeps the previous population. A blocked attempt returns the unchanged records and no work. A commit installs the whole batch. In each case the ordinary scheduling rule computes priority from exact ages and role order. Induction gives equality of the observations for any finite continuation and equality of the final populations. A separate inverse theorem recovers the spelling of each accepted key, including a key that survives only in an undo frame.

[`load_save` and `same_future`](../../Fox/Portable/FlowCheckpointJson.lean) connect this result to a successful save under a fixed policy and scope. Histories that produce the same checkpoint have identical future observations and final populations under the same subsequent inputs. Their past work may differ. The [contact example](../../runtime/tests/contact/) publishes either the original or replacement contact. Both end with the same checkpoint. Keeping only that value would lose the delivery obligation. The host must persist work alongside it and protect the ordered roster, time references and freshness.

[The experiment](history.py) opens a [budget](../../docs/examples/reservations.fox), repeats a reservation and its undo, then requests one further reservation. At every measured cut the checkpoint equals the opening checkpoint exactly. The same warm-worker measurement and byte convention apply as above.

| Prior commits | Replay request (B) | Resume request (B) | Replay reply (B) | Resume reply (B) |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 182 | 338 | 453 | 521 |
| 17 | 1,182 | 338 | 1,453 | 521 |
| 65 | 4,182 | 338 | 4,453 | 521 |
| 257 | 16,182 | 338 | 16,453 | 521 |
| 513 | 32,182 | 338 | 32,453 | 521 |
| 4,097 | 256,182 | 338 | 256,453 | 521 |

Constant size here follows from returning to the same population. More cases, longer keys, outstanding undo rights or additional live receipts can enlarge the checkpoint. A large roster with little history may be cheaper to replay. Whole-population transport and validation remain costs even when one case changes. [The caller guide](../../runtime/#resume-a-linked-flow) describes import, restart and the host's obligations.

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

The [list boundary](../../Fox/Migration/Rows.lean) checks two batches against the same independent roster, accepts a different row order, and rejects duplicated, missing, stale or unexpected records. A successful result implies the [cohort conditions](../../Fox/Migration/Cohort.lean). The [saved-record theorem](../../Fox/Migration/Population.lean) adds preservation obligations for receipts, pending work, undo, clocks and deliveries. The [live review](../../Fox/Migration/Review.lean) connects the roster check to preservation of future decisions from the supplied roots. `migrate --review` keeps the same representation. For a linked checkpoint the rows must follow the roster order. Pending deliveries and authentic snapshot provenance remain host obligations.

Completeness of the roster, correctness of the local and joint requirements, and future preservation of the old rights are separate premises. [The seat and deadline experiments](editions/) show why. For a particular snapshot, the implementation must retain **all** current records unless the complete target passes. Never infer approval from the percentage of alternative starting populations that passed. Uncertain age, approximate memory and learned policy choices give no licence to discard one customer's entitlement.

## Remaining work in order of evidence

The [experimental reassessment](frontiers.md#reassessment-after-implementation) records which parts now run and the next checks suggested by the counterexamples.

1. **When can two different representations agree?** [The finite checker](frontiers.md) treats the complete typed record as observable. Generalising it to different saved layouts needs an explicit correspondence for public events, outcomes and elapsed times. Require initial correspondence, matching admission in both directions, equal observations and related successors for every related pair and input. For symbolic keys or clocks, separately prove that the joint abstraction represents every common concrete input. Independent local abstractions can give the same identifier different meanings. Track the reviewed dependencies and examples across edits. A relation for fresh runs would still leave migration of live cases to be checked.
2. **Human validation.** Test whether intended readers can predict a withheld case after seeing a changed obligation, and whether they can distinguish changed permissions from changed behaviour. Record omissions and confident errors separately. The executable experiments measure neither comprehension nor whether every real client requirement was elicited.

The evidence supports changes at the decision boundary and in the questions reviewers can ask. It gives no universal expressibility result for arbitrary organisations, hidden information, unlimited histories or unavailable authority. A defensible sufficiency claim names the process, legal histories, observations, required choices, resource bounds and proof of correspondence.
