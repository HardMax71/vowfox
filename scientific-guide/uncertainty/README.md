# Decisions with uncertain clocks, limited memory and incomplete rules

Max Azatian, 30 December 2026

[Read the paper](uncertainty.pdf) · [LaTeX source](uncertainty.tex) · [Engineering assessment](assessment.md) · [Migration experiments](editions/) · [Behavioural equivalence and new case studies](frontiers.md) · [Reusable Lean results](lean-reuse.md) · [One decision interface](decision-interface.md)

This companion to [Information and Decisions in Business Processes](../monograph/monograph.pdf) takes up the three questions in the [conclusion](../monograph/conclusion.tex). The paper uses Vowfox v0.4.0. The engineering notes also cover the subsequent work in this checkout. The published monograph, archive and historical proof dependencies have their own versions.

The follow-up [What must a decision preserve?](preservation.pdf) ([source](preservation.tex), [evidence and reproduction](observations.md)) compares symbolic maps, joint timing constraints and the memory needed to make a decision. It also distinguishes a desk that reads an updated record from one that has to write it.

The [review of remaining limits](boundaries.md) compares counted calls with direct replay and examines why a running payment guarantee can require a different proof. The [path search experiments](boundaries.md#which-path-gets-a-question) vary roster size, port order and payment rates.

## Findings

* **Clock disagreement.** At a single observation, if a reading can lag by up to `a` ticks and lead by up to `b` ticks, the smallest guaranteed slack is `a + b`. This assumes every error in the interval can occur. A bound on simultaneous skew suffices when one office's clock defines elapsed time. It cannot establish the rate of that clock relative to physical time.
* **Memory.** When a question arrives after storage, each message selects a table of answers to possible questions. Equation (2) gives the best one-shot error from the joint weights. A running summary may need more memory. The paper gives a three-bit counterexample.
* **Missing policy choices.** For a finite family of possible rules, every class of policies giving identical replies must admit a common acceptable deployment. If one class fails, no sequence of those questions suffices. The CLI handles the special case of identifying distinct full reply vectors on the supplied panel. A requirement that affects no current answer needs a different kind of question.
* **Joint bound.** Theorem 5.1 considers a permit office where early release is forbidden. When there are four possible deadlines and an upward clock error of zero or one tick, the best worst-case miss counts among ten equally weighted samples are 7, 3 and 1 with zero, one and two questions respectively. This assumes two messages per case. With only one message, eight misses are unavoidable at the worst deadline. This is a calculation for an explicit distribution and loss, with no change to the evaluator’s deterministic rules.

## What was proved or tested?

| Result | Evidence | Scope |
| --- | --- | --- |
| Alarm threshold, necessity for every single-reading predicate, constant turn and exact wake range | [ClockWindow.lean](../../Fox/Application/ClockWindow.lean) | The caller supplies trustworthy bounds. The machine tests expiry once before the input. |
| Memory optimisation | [Budget.lean](Budget.lean) | Lean checks the pointwise encoder argument with integer weights and the distinct-answer capacity bound. Section 3 gives the full finite optimisation argument. |
| Interview | [Questions.lean](../../Fox/Inquiry/Questions.lean) and [Tables.lean](Tables.lean) | Lean checks indistinguishability and constructs a tree from a selector. The recurrence is proved on paper. The dynamic programming code is cross-checked by enumeration. |
| Joint result | [Joint.lean](Joint.lean) | Lean proves the forbidden readings, missed interval, doubled sum and exact interview capacity. The distribution and minimax reduction are justified in Section 5. |
| Withdrawal by name | [Retention.lean](Retention.lean) | Exact answers about remaining support distinguish every labelled report assignment under arbitrary harmless withdrawals. See the [application](assessment.md#what-must-survive-a-correction). |
| Journal editions | [Argument](frontiers.md#when-can-two-journal-editions-share-a-history), [proof](../../Fox/Equivalence/Journals.lean), [tests](../../runtime/tests/journals.py) | A common post preserves the entire book under equivalent rules. A revoked actor makes the original retry impossible in any consistent replacement. |
| Journal checkpoints | [Continuation](../../Fox/Portable/Checkpoint.lean), [wire check](../../Fox/Portable/CheckpointJson.lean), [experiment](history.py) | Every typed continuation agrees after compaction. Each emitted checkpoint reloads exactly. The [measurements](assessment.md#resuming-without-re-execution) include an additional commit at five history lengths. |
| Changing journal representations | [Batch reissue](../../Fox/Migration/Reissue.lean), [CSLib experiment](cslib/) | After approval, every successful batch preserves the supplied roster and each scoped book. The two representations agree after every finite sequence of posts from a restored history. Revoking a past correction breaks agreement on retry. |
| Independent timed histories | [Clock evidence](../../Fox/Application/Evidence.lean), [search](../../Fox/Application/Exhaustion.lean), [elapsed time](../../Fox/Application/Elapsed.lean), [classification](../../Fox/CLI/History.lean), [tests](../../runtime/tests/histories.py) | The possible outcomes agree with actual elapsed replay over the supplied schedules. |
| Long runs of the same input | [Guard refinement](../../Fox/Migration/Iteration.lean), [experiment](../../runtime/tests/acceleration.py) | A later difference can require hundreds of calls. Search is bounded and every witness replays. |
| Time between repeated calls | [Live case](instalments/call-gap.json), [proof](../../Fox/Migration/Timing.lean), [replay](../../runtime/tests/gaps.py) | [Timing](boundaries.md#how-much-time-can-a-run-consume) can rule out a diagnostic path. Both editions must replay the same delays, including wake and undo. |
| From a timed path to its public requests | [Clock constraints](../../Fox/Migration/Timing/Constraints.lean), [report proof](../../Fox/CLI/LiveTrace/Proof.lean), [two filings](../../tests/ProofTests/LiveTrace.lean) | [Exact replay](boundaries.md#does-the-printed-history-match-the-checked-path) recovers the deliveries with both decoders and ties each reply to its prepared policy. The proof starts with parsed objects. |
| Which clause produced each undo record? | [Allocation](allocation/map.fox), [record proof](../../Fox/CLI/LiveFrames.lean), [tests](../../tests/ProofTests/Decoded.lean) | [The same map](boundaries.md#which-rule-produced-the-saved-record) selects a unique result per record, preserves future decisions and recovers the ordered stack. |
| What does `eligible` mean? | [Gate](../../Fox/CLI/LiveReview/Gate.lean), [proof](../../Fox/CLI/LiveLayout/Proof.lean), [tests](../../tests/ProofTests/Approval.lean) | [The printed replacement](boundaries.md#what-does-an-eligible-review-establish) comes from a successful review of the supplied roster. Even a stop that claims success cannot return it. |
| Can the caller send the same event after migration? | [Decoder](../../Fox/Recorded/Fields/Proof.lean), [next call](../../Fox/CLI/LiveLayout/Public.lean), [tests](../../runtime/tests/decoder.py) | [The same JSON event at an exact age](boundaries.md#can-the-caller-send-the-same-event-after-migration) gives a common decoding error or a common input with corresponding turns. Each policy renders its own reply. |
| Can the caller reuse a reply? | [Renderer](../../Fox/CLI/Decision/Reply.lean), [continuation](../../Fox/CLI/LiveLayout/Resume.lean), [tests](../../runtime/tests/resubmit.py) | [Reload](boundaries.md#which-parts-of-a-reply-can-be-used-again) preserves the typed frame, undo order and clock under explicit field conditions. |
| Minimum surplus | [Criterion](Potential.lean), [credit cycles](entitlements/cycles.py) | The [live checker](../../Fox/Migration/Entitlement/Potential.lean) verifies one running floor from paired turns. [Timed counterexamples](boundaries.md#when-can-review-explain-a-late-loss) include a first loss at credit 1,002 and a later payment that conceals an earlier shortfall. [Alternate routes](entitlements/routes.py) reach a debit with different balances. |
| Finding earlier inputs | [Consulting fees](invoices/README.md), [symbolic comparison](../../Fox/Migration/Preimage.lean), [replay](../../Fox/Migration/Distinguish.lean) | A later invoice reveals which two earlier amounts distinguish the policies. |
| Guarded changes | [Instalments](instalments/README.md), [recovery](../../Fox/Migration/Guarded.lean), [partition](../../Fox/Migration/Partition.lean), [branches](../../Fox/Migration/Branches.lean), [tests](../../runtime/tests/branching.py) | A fresh case may enter either round. Each commit and undo must preserve the clock reset. |
| Linked checkpoints | [Continuation](../../Fox/Portable/FlowCheckpoint.lean), [wire check](../../Fox/Portable/FlowCheckpointJson.lean), [experiments](../../runtime/tests/flow_checkpoints.py) | A saved population preserves future observations. [Repeated undo](assessment.md#what-can-a-linked-process-forget) shows when the saved value can stay small. |
| Comparing executions | [Replay and admission proofs](../../Fox/CLI/Diff/Execution.lean), [independent bundle replay](../../runtime/tests/comparison.py) | A reported trace ends in unequal evaluator results. The [nine-step control](assessment.md#when-do-two-versions-first-disagree) demonstrates a real difference outside the search bound. |
| Finite agreement | [Ordinary](../../Fox/Equivalence/Ordinary.lean), [linked](../../Fox/Equivalence/Linked.lean), [input coverage](../../Fox/Equivalence/Alphabet.lean), [controls](ClosureTests.lean) | A checked closed set covers unbounded continuations on its typed interface. The [case studies](frontiers.py) separate fresh agreement from release decisions. |
| Actual replies and finite searches | [study.py](study.py), [questions.py](../../runtime/tests/questions.py), [migration experiments](editions/) | Finite checks, including negative controls and complete searches on small instances. |
| Symbolic and structural agreement | [Guards](../../Fox/Equivalence/Guards.lean), [outputs](../../Fox/Equivalence/Outputs.lean), [machines](../../Fox/Equivalence/Symbolic.lean), [bound models](../../Fox/Equivalence/Bound.lean) | Joint guard partitions cover ordinary inputs. Equal bound models support arbitrary future delays or retries. |
| Integer comparison | [Argument](frontiers.md#when-can-we-avoid-enumerating-inputs), [partitions](../../Fox/Equivalence/Arithmetic.lean), [joint bounds](../../Fox/Equivalence/Relations.lean), [controls](ArithmeticTests.lean), [replay](../../runtime/tests/arithmetic.py) | Every admissible valuation survives. A single exceptional claim remains observable after an earlier limit change. |
| Child substitution | [Caller assumptions](frontiers.md#when-can-a-parent-reuse-a-child-proof), [proof](../../Fox/Equivalence/Composition.lean), [dispatch](substitution/flow.fox), [tests](../../runtime/tests/composition.py) | Ordered blocks preserve paired deliveries. [Case closure](frontiers.md#what-if-two-messages-carry-the-same-parcel) handles a relay before shared admission. |
| Timed participants | [Clock experiment](frontiers.md#what-can-change-while-a-clock-is-running), [proof](../../Fox/Equivalence/Timed.lean), [tests](../../runtime/tests/timed.py) | A change of guard and contract spelling preserves every delay. Swapping the priority of tied timers changes the order of work. |
| Interview evidence | [Questions](../../Fox/CLI/Ask.lean), [tests](../../runtime/tests/interviews.py), [reader pilot](reader-pilot.md) | Compare matched facts and unresolved disagreements by source. An unanswered question imposes no facts. Human comprehension remains unmeasured. |
| Live continuations | [Review](../../Fox/Migration/Review.lean), [wakes](../../Fox/Equivalence/AfterWake.lean), [orders](admission.md#which-orders-still-need-the-old-rule) | Every saved root needs evidence. Fixed offers can remain after an overdue wake. A result for existing orders need not cover new orders. |
| Private layout changes | [Conversion](../../Fox/Migration/Conversion.lean), [tests](../../runtime/tests/live_layout.py) | An ordinary case can change its representation, retaining exact ages, undo rights and public work. Reversible changes can still fail on the next step. |
| Offline proposals | [Recheck](../../Fox/CLI/ReviewCertificate.lean), [journal proof](../../Fox/Migration/JournalCheck.lean) | Independent plans and a complete snapshot allow a reviewer to reproduce exact ordinary, journal and linked replacements. |
| Approved changes | [Promises](frontiers.md#when-equality-breaks-a-promise), [credits](paired-credits.md), [tests](../../runtime/tests/entitlements.py) | Compare each credit, completed groups or every cumulative prefix. A single missed obligation withholds the whole proposal. |
| Full release | [Rows.lean](../../Fox/Migration/Rows.lean) and [Extensions.lean](../../tests/ProofTests/Extensions.lean) | A supplied batch must match an independent roster, the reviewed batch and the single whole-population proposal. |

## Release review experiments after v0.5.0

| Question | Experiment | Evidence |
| --- | --- | --- |
| Can a rewrite delete both a requirement and its implementation? | [Late settlement](settlement/) | [Protected obligations](../../Fox/Decision/Baseline.lean) |
| Could a new job ever reach the old prices? | [Quote, revision and limit](quotes/) | [Inductive field equalities](../../Fox/Equivalence/Invariant.lean) |
| Did the export preserve the original values? | [Lossy export](quotes/lossy.json) | [Independent source comparison](../../Fox/Migration/Source.lean) |
| Can a relay be checked independently of eight desks? | [Linked components](substitution/) | [Agreement of every supplied schedule](../../Fox/Equivalence/Components.lean) |
| What if both deadlines have already passed? | [Ordinary deadlines](../../tests/ProofTests/Overdue.lean) | [First turn and later ages](../../Fox/Equivalence/Overdue.lean) |
| Is the reminder still due after the first two wakes? | [Tied deadlines](followup/) | [Follow-up timer closure](../../Fox/Equivalence/Followup.lean) |
| Does rewriting the fee change rounding? | [Three payment modes](../../runtime/tests/arithmetic.py) | [Ratio and exact integral comparisons](../../Fox/Equivalence/Affine.lean) |
| How can a team test a proposed policy on real records? | [Purchasing replay](replay/) | [Reproducible counts](replay/purchasing.json) |

## Reproduce from the repository root

Use the repository's Lean toolchain, Z3 and Python 3.11 or later. The experiments use the Python standard library. Run with assertions enabled.

```sh
lake build vowfox
lake test -- extensions
bash scientific-guide/uncertainty/check.sh
python3 runtime/tests .lake/build/bin/vowfox
```

The first experiment checks 8,320 alarm thresholds. The encoder and decoder enumerations agree on 6,560 nonempty weight tables at each of two memory budgets. The tree search counts 8, 392, 3,504 and 192 binary panels at depths 0 through 3. The joint search checks 180 combinations of candidate count, uncertainty, memory and interview depth. These checks do not estimate the frequency of any event in production.

To typeset the paper with pdfLaTeX, run the following command twice from this directory.

```sh
pdflatex -halt-on-error uncertainty.tex
```

The paper and explanatory text are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The [repository licence](../../LICENSE) covers the code, proofs and examples.
