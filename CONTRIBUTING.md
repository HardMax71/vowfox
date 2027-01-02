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

Run `lake query -q Fox:modules` to see the modules selected by [Lake](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/). The `Fox.+` glob includes new modules even before another file imports them. CI uses this inventory for the linter and audit. Lean's declaration index identifies each executable's `main`, so the linter loads one entry point at a time with the shared library. `leanchecker Fox` replays compiled proofs in Lean's kernel.

For each pull request, [LeanProofAudit](https://github.com/zianyan233/lean-proof-audit) checks reachable axioms in every proposed module. A module that declares a public theorem in the base revision also gets an interface comparison. CI matches the base compiler's source locations to the exported declarations to identify these modules. This keeps a contract in scope even when a change removes its last theorem.

The comparison covers the whole public interface of each selected module, including the values of public definitions. Each module has its own report in the `proof-interface` artifact because separate modules can generate identically named helper lemmas. New modules have no earlier interface, so CI checks their axioms immediately and compares their public contracts from the next pull request onwards.

See [Running and adding tests](tests/README.md) for test discovery, runtime replay and packaging.
