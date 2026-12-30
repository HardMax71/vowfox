# Can an edition change the representation of a journal?

Yes, for the change studied here. The old evaluator retains a full book. The new one rebuilds the book from a compact checkpoint before each post and compacts the result again. When the journal comparison succeeds and the original book satisfies the two reconstruction invariants, the runs agree on every finite list of typed posts. They return the same sequence of answers and end with the same decoded book. The [Lean experiment](Receipts.lean) connects this result to a successful replacement of an entire live roster.

## What must survive

A book stores the case record, the accepted commands with their IDs and revisions, and the receipt amounts with their names. The [compact representation](../../../Fox/Portable/Checkpoint.lean) stores the record, commands with IDs, and amounts. Positions reconstruct revisions. Progress commands reconstruct receipt names. A reversal leaves a zero amount in its original position.

The distinction matters on a retry. Suppose a press corrected a count under ID `fix`. A later edition gives the desk sole authority to correct counts. Both books might show eight copies left, yet retrying `fix` must return `Duplicate` under the first edition. A consistent book under the second edition cannot preserve that answer. Retaining the ID with a different actor gives a conflict. Dropping the ID leaves a revision or authority failure. The theorem `revoked` uses [`Journals.lostRetry`](../../../Fox/Equivalence/Journals.lean) to rule out **any** simulation relating those two starting states under the specified observations.

## The proof

Let $b$ denote the full book and $c$ the compact checkpoint. The relation requires a consistent source book, alignment of its credits with its progress commands and $\operatorname{expand}_{new}(c)=b$. Only the progress tag affects the reconstruction of receipt names. The checked journal comparison preserves that tag.

| Obligation | Evidence |
| --- | --- |
| Every post has a transition | `total` records the input, the complete checked answer and the decoded successor. A refusal and a validation error each take one step. Neither ends the trace. |
| A transition preserves the relation | `simulation` uses `Journals.posted`, `maintain` and `expand_checkpoint`. Ordered requests and repeats remain inside the answer. |
| The whole trace matches | CSLib's [`IsSimulation.sim_trace`](https://raw.githubusercontent.com/leanprover/cslib/v4.37.1/Cslib/Foundations/Semantics/LTS/Simulation.lean) transfers the labels and relates the final states. `read` recovers the actual Vowfox `turns` result from either trace. |
| All cases move together | [`Reissue.complete`](../../../Fox/Migration/Reissue.lean) supplies a scoped reload for each approved key. `afterBatch` applies the transfer at every such book, assuming the source invariants. [`Reissue.blocked`](../../../Fox/Migration/Reissue.lean) rules out a successful batch when one required save fails. |

The full book in a transition label is proof data. No command sends these traces to callers. One-way simulation suffices here because both step functions are deterministic and return an observation for every post. With nondeterminism, the destination could admit extra replies. That would require a reverse simulation or a deliberate refinement policy.

## Where the proof ends

The [CLI](../../../Fox/CLI/LiveReview.lean) checks the source roster against a current snapshot. Its replacement function operates on those rows in order. A successful save reloads the same book and key dictionary using the target scope. `afterBatch` then reasons about typed posts and repeated **in-memory** compaction. It assumes source consistency and receipt alignment. Both follow from a successfully restored history. A checksum alone cannot establish either premise.

The model does not prove that the host supplied every real case, published the result atomically, decoded arbitrary future JSON correctly or delivered external work. Standalone journals exclude timers and undo. This experiment makes no claim about clock migration or general schema conversion.

## Should Vowfox depend on CSLib?

[`Journals.compacted`](../../../Fox/Equivalence/Journals.lean) and [`fromSimulation`](Receipts.lean) prove the same predicate `Journals.Preserved` under identical hypotheses. The direct proof reuses [`fromBook`](../../../Fox/Portable/Checkpoint.lean), which needs only consistency and receipt alignment. Moving those premises out of the history proof eliminated a second induction. Both proofs now apply even when the caller has discarded the history. Given a history, `fromHistory` derives the two premises from a successful restore.

CSLib takes care of trace transfer. Its adapter still needs to construct a trace and recover the evaluator's result. The optional build used 673 cached dependency files and about 1.2 GiB in CSLib's package directory on the test machine. The ordinary build uses the shorter direct proof. For a representation change without an existing continuation theorem, start with the explicit relation and try to refute it with a single retry.

## Reproduce

Use the repository's [Lean toolchain](../../../lean-toolchain) and a separate checkout of [CSLib v4.37.1](https://github.com/leanprover/cslib/tree/96d264a41f1584f752bfc3f1542e13349eed8526). From the Vowfox root, run

```sh
lib=$(mktemp -d)/cslib
git clone --depth 1 --branch v4.37.1 https://github.com/leanprover/cslib.git "$lib"
bash scientific-guide/uncertainty/cslib/check.sh "$lib"
```

The first build may download dependencies or compile Mathlib locally. To use the same targeted Mathlib cache as the experiment, run the following in the cloned checkout before the check.

```sh
lake exe cache get Mathlib.Data.Set.Finite.Basic Mathlib.Order.SetNotation \
  Mathlib.Data.Finset.Image Mathlib.Data.Finset.Insert Mathlib.Data.Finset.SDiff \
  Mathlib.Tactic.Linter.Style Mathlib.Tactic.AdaptationNote Mathlib.Tactic.Common \
  Mathlib.Tactic.Lemma Mathlib.Tactic.TypeStar
```

The [runner](check.sh) builds the two imports separately and combines their module paths for the experiment. No external package enters Vowfox's Lake manifest. Lean reports no axioms for `IsSimulation.sim_trace` and only `propext`, `Classical.choice` and `Quot.sound` for the five audited application results.
