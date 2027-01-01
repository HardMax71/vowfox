# Contributing to Vowfox

## Start a verification change by looking for a theorem

`lean-toolchain` pins Lean and `lakefile.toml` pins Mathlib. Run `lake exe cache get Mathlib.Data.Rat.Floor` to fetch the precompiled rounding module and its imports before the first build. See the [rounding and typing examples](scientific-guide/uncertainty/lean-reuse.md#used-by-the-checker).

Write down the two observations that must agree, the assumptions on the inputs and one example that would refute a weaker claim. For example, two journal editions can agree on the balance while answering a retry differently. Comparing balances would miss the requirement.

1. **Look in Vowfox first.** Find the executable function and search for theorems about its result. Follow its callers to the evidence used by the CLI. A theorem about a single checkpoint might supply the missing step in a population proof.
2. **Check the pinned Lean sources.** Look for a lemma about the types and operations in the goal. Try `exact?` or `apply?` on a small example with the same imports. [Loogle](https://loogle.lean-lang.org/) searches by type and [LeanSearch](https://leansearch.net/) by description. Verify any match against the project's toolchain.
3. **Test a larger library separately.** First compare two proofs of the same statement with the same hypotheses. Count the adapters and the dependencies. Check whether a tactic solves a goal in Lean or a proved function can compare two policies loaded by the CLI. The [library guide](scientific-guide/uncertainty/lean-reuse.md) records candidates and worked examples.
4. **Prove the remaining connection.** Link the executable decision to the reused result. Exercise the counterexample at the application boundary and audit the final theorem with `#print axioms`. State which trust assumptions remain. Keep the rationale next to the proof or in the existing guide.

Here is the search and check for the [journal replacement](Fox/Migration/Reissue.lean). Run it from the repository root.

```sh
rg 'theorem (approved|journal|load_save|installed_iff)' Fox
rg 'theorem (mapM_cons|lookup_cons)' "$(lean --print-prefix)/src/lean/Init/Data/List"
lake build Fox.Migration.Reissue
lake env lean -DwarningAsError=true --stdin <<'LEAN'
import Fox.Migration.Reissue
#check Fox.Migration.Review.approved
#check Fox.Portable.Receipts.load_save
#check Fox.Portable.Receipts.fromBook
#print axioms Fox.Equivalence.Journals.compacted
#print axioms Fox.Migration.Reissue.complete
#print axioms Fox.Migration.Reissue.blocked
LEAN
lake test -- reissue
```

`Review.approved` supplies a fact for every case. `load_save` applies to one successful save. The missing argument connects the actual traversal of all rows to the checked cases. For repeated compaction, the old continuation theorem required a history. Its proof used only consistency and receipt alignment, so we extracted [`fromBook`](Fox/Portable/Checkpoint.lean) and reused it for both callers. [The CSLib experiment](scientific-guide/uncertainty/cslib/) checks the same claim with a simulation.

## Reviewing proof reuse

The [proof workflow](.github/workflows/proofs.yml) runs [lean-linter](https://github.com/keithadler/lean-linter) on compiled declarations. Independently proved copies of the same or reversed statement fail the check. Keep a useful domain name by proving it directly from the shared theorem. The report on similar proofs, definitions and instances is advisory. Two callers of the same lemmas can legitimately have different obligations.

Lean's `leanchecker` replays the compiled `Fox` modules. On pull requests [LeanProofAudit](https://github.com/zianyan233/lean-proof-audit) compares selected public decision, flow and migration contracts with the base commit. It also checks their reachable axioms. The workflow lists the modules that define these contracts. For example, `Fox.Flow.Zone` defines `System.check_iff`. Importing it through `Fox.Flow` alone would leave the theorem out of the comparison.

When adding a public proof contract, include its defining module in `MODULES` once it exists on both sides of the comparison. When adding an independent import tree, include its entry point in the linter's `ROOTS`. The playground and CLI each define `main`, so they load separately.

The Mathlib migration from `5fd480e` has one reviewed exception. The strict comparison reports 64 changes to compiler-generated names, six references to the renamed `fieldVars` function, one local name and the tactic options printed in flow certificates. The workflow accepts only the complete reviewed report for that base commit. Inspect the `proof-interface` artifact to see both expressions for each change. Remove the exception after the migration lands.

See [Running and adding tests](tests/README.md) for test discovery, runtime replay and packaging.
