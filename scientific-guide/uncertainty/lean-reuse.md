# Which Lean proofs can Vowfox reuse?

The quickest route for comparing two loaded policies was to use the arithmetic inside Lean's proof tools. The CLI runs a pure function on two syntax trees. A theorem about that function applies to every pair the CLI loads. An interactive tactic instead starts with a Lean goal, which makes it useful while proving the adapter or checking a generated certificate.

## Used by the checker

These results compile with the project's [Lean 4.37.1 toolchain](../../lean-toolchain). No new Lake package is required.

| Proof we need | Library result | What Vowfox still proves |
| --- | --- | --- |
| A zero normalised difference implies equality | [`Int.Internal.Linear.eq_eq_true`](https://lean-lang.org/doc/api/Init/Data/Int/Linear.html#Int.Internal.Linear.eq_eq_true) | [`Affine.sound`](../../Fox/Equivalence/Affine.lean) translates each expression and relates its interpretation to `Expr.val`. |
| One variable number has one meaning | [`Lean.RArray.get_ofFn`](https://lean-lang.org/doc/api/Lean/Data/RArray.html#Lean.RArray.get_ofFn) | Number the union of both expressions' atoms. Interpret the slot for a term by evaluating that term in the original environment. The context occurs only in the proof. |
| An exact quotient survives a rounding bias | [`Int.mul_add_ediv_right` and `Int.ediv_eq_zero_of_lt`](https://lean-lang.org/doc/api/Init/Data/Int/DivMod/Lemmas.html#Int.mul_add_ediv_right) | [`round_exact`](../../Fox/Decision/Rounding.lean) proves that each signed rounding bias is in the interval from zero up to the divisor, excluding the divisor. |
| Two ordered lists agree at every position | [`List.isEqv_eq_true_iff_getElem`](https://lean-lang.org/doc/api/Init/Data/List/Nat/Basic.html#List.isEqv_eq_true_iff_getElem) and `List.ext_getElem` | [`Outputs.sound`](../../Fox/Equivalence/Outputs.lean) applies a single argument to fields, requests and selected arms. A missing duplicate changes the length. |

One other saving came from the project itself. The [clock matrix](../../Fox/Flow/Zone/Matrix.lean) already had a theorem about inconsistent integer differences. [`Relations.forced_value`](../../Fox/Equivalence/Relations.lean) asks whether assuming unequal outputs contradicts the current guard values and required bounds. This avoids a second solver and a second proof of closure.

The `Internal` namespace is a maintenance risk. Only `Affine.lean` imports the integer normaliser directly. On a Lean upgrade check its executable and its theorem together. The public Vowfox lemma says only that acceptance implies equality under any assignment.

## Experiments with the pinned compiler

[Reuse.lean](Reuse.lean) compiles independently of the application. In the first experiment the executable [`Lean.Grind.CommRing.Expr.toPoly`](https://lean-lang.org/doc/api/Init/Grind/Ring/CommSolver.html#Lean.Grind.CommRing.Expr.toPoly) recognises the difference of two squares. Its [denotation theorem](https://lean-lang.org/doc/api/Init/Grind/Ring/CommSolver.html#Lean.Grind.CommRing.Expr.denote_toPoly) gives equality for every integer context. A changed product fails the comparison. The [checked term grammar](../../Fox/Decision/Denotation.lean) currently allows literal scaling. General polynomial expansion would add cost without a corresponding language feature. If that changes, measure the growth of products of sums first.

The second experiment proves that the two signed halves, one rounded down and one rounded up, sum to the original integer. Lean's `omega` finishes after unfolding the two rules and splitting on the sign. Both downward roundings instead give two at three and minus two at minus three. The [comparator](../../Fox/Equivalence/Affine.lean) now rewrites upward and half-up division by two as the numerator minus the downward half. It reuses the same opaque atom for identical downward halves, so the existing linear proof handles reordered sums. The [general result](../../Fox/Equivalence/Fractions.lean) reuses `Int.mul_tdiv_mul_of_pos_left` to compare equivalent fractions, `Int.ediv_mul_add_emod` to separate a whole multiple and the original signed mirror lemma to handle the complementary share. The [tests](../../tests/ProofTests/Outputs.lean) vary the numerator, divisor and mode independently.

**Verification conditions for the actual evaluator.** [StepProof.lean](StepProof.lean) imports the production [`decideStep`](../../Fox/Decision/Replay.lean). Four [`Std.WP.Triple`](https://lean-lang.org/doc/api/Std/WP/Triple/Basic.html) statements cover a missing route, an invalid domain, a non-singleton selection and the one selected answer. Each proof has the same body.

```lean
vcgen [decideStep, Program.route] <;> grind
```

The exception postconditions specify the diagnostic. A business refusal is an ordinary result of evaluating the selected arm. [`vcgen`](https://lean-lang.org/doc/reference/latest/releases/v4.37.0/) handles branching, binds and throws. The author still supplies the four contracts. It does not derive the meaning of the field expressions or the comparison of two policies. Try this first when a proof spends most of its lines unfolding `Except.bind`. The pinned compiler flags `vcgen` as experimental. Only this experiment opts in.

## Where a larger library would help

**Migration between different representations.** [CSLib v4.37.1](https://raw.githubusercontent.com/leanprover/cslib/v4.37.1/lean-toolchain) matches the compiler here and [depends on Mathlib](https://raw.githubusercontent.com/leanprover/cslib/v4.37.1/lakefile.toml). Its [`IsSimulation.sim_trace`](https://raw.githubusercontent.com/leanprover/cslib/v4.37.1/Cslib/Foundations/Semantics/LTS/Simulation.lean) turns a one-step simulation into a matching finite trace ending in related states. [`IsBisimulation.isSimulation_iff`](https://raw.githubusercontent.com/leanprover/cslib/v4.37.1/Cslib/Foundations/Semantics/LTS/Bisimulation.lean) gives both directions. [`MTr.append_iff`](https://raw.githubusercontent.com/leanprover/cslib/v4.37.1/Cslib/Foundations/Semantics/LTS/Basic.lean) splits a trace at a migration boundary.

The [checked experiment](cslib/) compares a full journal with a compact checkpoint that reconstructs revisions and receipt names after every post. [`Journals.compacted`](../../Fox/Equivalence/Journals.lean) and [`fromSimulation`](cslib/Receipts.lean) establish `Journals.Preserved` under the same hypotheses. The direct proof reuses the continuation argument after extracting its two premises, consistency and receipt alignment. CSLib takes over the trace induction once we relate the two state types and prove that every typed post produces a transition. This last step prevents a vacuous match when both models omit an input. The labels preserve refusals, validation errors and the complete ordered work. Retrying a correction after revoking its actor rules out every simulation with these observations and a consistent destination.

Use the direct route where a continuation theorem already exists. Consider CSLib when the two representations require a new relation preserved at each step. Either route still needs the [roster and reload proof](../../Fox/Migration/Reissue.lean). A simulation of one case says nothing about a missing case or a stale snapshot. A timed extension would also have to relate pending deadlines and label elapsed time. The journal experiment has no clock.

[CSLib's sequential transducers](https://raw.githubusercontent.com/leanprover/cslib/v4.37.1/Cslib/Computability/Automata/DA/Transducer.lean) give a more direct model for total decisions. A transition emits a word. Use one complete reply per input symbol to preserve call boundaries. Flattening the requests alone equates `[[a,b],[]]` with `[[a],[b]]`. [Englib's Mealy equivalence checker](https://github.com/englib-community/Englib/blob/main/docs/kinds/mealy-equivalence.md) checks an explicit relation on finite transition tables and distinguishes equivalence from conformance. It is a candidate for an independent oracle on small enumerated models. It would need a separate justification of any abstraction of unbounded receipt histories or integer domains.

| Other need | Starting point | First question to settle |
| --- | --- | --- |
| Reachability or acceptance | Mathlib [relations](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Logic/Relation.html), [state transitions](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Computability/StateTransition.html) and [DFA](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Computability/DFA.html) | Does the property depend on intermediate replies, or only on the final state? |
| Progress over time | [LeanLTL](https://arxiv.org/abs/2507.01780) for finite and infinite traces, [Lentil](https://github.com/verse-lab/Lentil) for an LTL proof mode and [Veil](https://veil.dev/) for transition-system verification | What counts as a step and what fairness condition supplies time or an external event? Equal finite replies alone do not ensure eventual delivery. |
| Timed automata | [MUNTA](https://github.com/wimmers/munta) | Its proofs live in Isabelle/HOL. Use it as a reference for clock abstractions. Check deadline equality, elapsed-time granularity and tie-breaking before comparing results. |
| Algebraic goals in a proof | Mathlib [`ring_nf`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/Ring/RingNF.html) | Is a Lean goal already available? For loaded expressions, the two executable normalisers above avoid elaborating a goal at run time. |
| Solver proof replay | [lean-smt](https://github.com/ufmg-smite/lean-smt) | Its cvc5 replay can return residual Lean goals. Reject unfinished proofs. Adopting it would also require checking the translation from Vowfox and the change from Z3. |

For the agent workflow, [Plausible](https://github.com/leanprover-community/plausible) provides generated counterexample testing and shrinking. Try a generator that preserves the opening post and receipt references when shrinking histories. [Formal](https://github.com/yamafaktory/formal) compares agent-written models against implementations. [EMC](https://github.com/jwilger/emc) records review evidence against event-model artefacts. A useful test for either workflow is to change only the ledger quantity and require the agent to show both calls and both replies. A passing sample cannot replace the universal comparison.

We compiled CSLib and checked the adapter [in isolation](cslib/). The other external projects were reviewed from their source or documentation. Vowfox's ordinary build has no new dependencies.

## Reproduce the checks

From the repository root with the pinned compiler and Z3 available, run

```sh
lake build vowfox tests
lake test -- outputs
lake env lean -DwarningAsError=true scientific-guide/uncertainty/Reuse.lean
lake env lean -DwarningAsError=true scientific-guide/uncertainty/StepProof.lean
python3 runtime/tests/arithmetic.py .lake/build/bin/vowfox
python3 runtime/tests/journals.py .lake/build/bin/vowfox
```

For the next result, search the pinned Lean sources under `$(lean --print-prefix)/src/lean` and check the statement with `#check`. [Loogle](https://loogle.lean-lang.org/) searches by type pattern and [LeanSearch](https://leansearch.net/) accepts informal descriptions. A hit from a different release is a lead. Compile a small example with the target imports, then use `#print axioms` on the theorem that actually reaches the application.

## Reuse in release reviews

* [Field equalities](../../Fox/Equivalence/Invariant.lean) use `List.find?_map` and `List.find?_some` to preserve route selection on a restricted domain. `History.Cycle.commitsOf` supplies effects and `suffix_independent` excludes accidental reads of old fields. `Symbolic.sound` proves equality on the restricted machines. `continuationOn` generalises the existing finite argument to any preserved predicate. Candidate elimination follows [Houdini](https://cormacflanagan.com/papers/fme01.pdf). An incomplete conjecture cannot authorise a migration.
* [Protected contracts](../../Fox/Decision/Baseline.lean) use `execution_meets` for an arbitrary returned answer and transport the result across the projected route. [Source agreement](../../Fox/Migration/Source.lean) applies `Rows.read_iff` twice and `List.find?_eq_none` to rule out a differing value anywhere on a fixed roster.
* [Grouping](../../Fox/Equivalence/Components.lean) reuses the bounded graph search and `Composition.Agreement.stable` to transfer a local queue comparison to the full dispatcher. [Forced wakes](../../Fox/Equivalence/Followup.lean) rely on the zone dispatcher's decomposition of records and ages. [The ordinary first turn](../../Fox/Equivalence/Overdue.lean) reuses `Ordinary.transport` and `allAgesFrom` on all successors.
* [Rounded expressions](../../Fox/Equivalence/Affine.lean) use `Int.Internal.Linear` for cross-products by constants. The pinned standard library already has `Int.mul_ediv_mul_of_pos_left` and `Int.mul_tdiv_mul_of_pos_left`. The signed rounding step also needs `round_mirror`, `round_exact` and `Fractions.cancelNearest`. The proof covers all integer numerators under the stated positivity checks. A pair of rounded terms cannot in general be replaced by their rounded sum.
* [Record conversion](../../Fox/Migration/Representation.lean) composes two templates and checks the result with `Outputs.record_sound`. `Transport.agrees` uses `Symbolic.selected` and the existing runtime simulation. [Guard alignment](../../Fox/Equivalence/Aligned.lean) asks `Affine.sound` about the signed difference of the operands. The integer normalisation also handles reversed operands and a unit shift between strict and inclusive cuts. Existing successful cell comparisons keep their original diagnostics. The one-call search tries `Diff.Execution.savedEvents` in both representations and replays each candidate.
* [Live stages](../../Fox/Migration/LiveStages.lean) uses `History.Cycle.commitsOf` for discovery and `Invariant.turn_eq` on both programs. `FrameMap.structural` then proves agreement within the two restrictions. A timer that reopens a published budget shows why expiry destinations belong to the check.
* [Placement](../../Fox/Application/Placement.lean) uses `List.cons_perm_iff_perm_erase` to select a head, `Zone.close_iff` to check feasibility, `Zone.inside_sound` for containment and `ClockWindow.turn_retime` to compare an entire decision within one clock region. [Schedules](../../Fox/Application/Schedules.lean) lifts these facts to arbitrary remaining calls by `all_iff`, `samples` and `reuse`. [The counterexample](../../runtime/tests/histories.py) with two wakes and a later reply would be lost if the cache kept only the saved fields.
* [Online memory](Cover.lean) extends the [filing argument](../proofs/Tradeoff.lean) to a countdown in which either answer is allowed before the last two periods. The lower bound follows from the same observation after a common suffix. The separate rotation example uses overlapping sets of situations.
* [Self-contained records](Realisation.lean) use `Result.after`, `Simulation.answer` and `Runtime.turn`. The [controller proof](../proofs/Controller.lean) supplies the reachable-pair argument. A desk cannot select away an independently determined result or keep a new bit on a refusal.

The distinguishing examples and proof entry points are in the [experiment index](README.md#release-review-experiments-after-v050). Each trusted result concerns the typed inputs to that checker. It does not authenticate the roster, the approved revision or the current age.
