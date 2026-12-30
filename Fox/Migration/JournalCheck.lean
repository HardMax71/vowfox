import Fox.Migration.Reissue

/- Recheck a proposed batch without running discovery, replay search or
   a solver. Only the complete roster and the executable agreement matter.
   The host supplies the approved editions and an independent snapshot. -/
namespace Fox.Migration.JournalCheck
open Fox.Equivalence Cohort Fox.Migration.Review Portable.Receipts

abbrev Batch := Rows.Batch (Row SavedBook)
abbrev Output := Table Reissue.Snapshot

def Valid (ids : List String) (m : Program) (j : Journal.Spec)
    (n : CLI.DecisionPolicy) (l : Journal.Spec) (target : Edition)
    (prior current : Batch) (rows : Output) : Prop :=
  ∃ (distinct : ids.Nodup) (out : Live {id // id ∈ ids} (Row SavedBook)),
    Rows.Matches (Rows.roster ids distinct) Subtype.val prior out ∧
    Rows.Matches (Rows.roster ids distinct) Subtype.val current out ∧
    prior.edition.number < target.number ∧
    (rows.map Prod.fst).Perm ids ∧
    ∀ k, ∃ saved, rows.lookup k.val = some ⟨(out.records k).revision,saved⟩ ∧
      load n l (Reissue.scope target k.val) saved = .ok (out.records k).root ∧
      ∀ xs, turns (attempt m j) (out.records k).root.1 xs =
        turns (attempt n.program l) (out.records k).root.1 xs

-- Reconstruct the evidence at every root. A deduplicated CLI summary
-- is neither an input to this check nor a premise of the theorem.
def check (ids : List String) (m : Program) (j : Journal.Spec)
    (n : CLI.DecisionPolicy) (l : Journal.Spec) (target : Edition)
    (prior current : Batch) : Check {rows : Output // Valid ids m j n l target prior current rows} := do
  if ids.isEmpty || ids.any (·.trimAscii.isEmpty) then throw "Empty journal roster or case ID."
  if distinct : ids.Nodup then
    if ok : Journals.check m n.program j l then
      let roster := Rows.roster ids distinct
      let evidence : List (Evidence (fun _ : SavedBook => Journals.check m n.program j l = true)) :=
        current.rows.map fun p => ⟨p.2.root,ok⟩
      let change := proposal prior.edition target evidence (K := {id // id ∈ ids})
      match h : Rows.install roster Subtype.val prior current change with
      | .unchanged _ => throw "The supplied journal population failed review."
      | .installed out =>
        match saved : Reissue.batch n l target current with
        | .error msg => throw msg
        | .ok rows =>
          return ⟨rows,by
            obtain ⟨a,b,_,later,_⟩ := approved h
            obtain ⟨keys,get⟩ := Reissue.complete h saved
            refine ⟨distinct,{out with edition := prior.edition},a,b,later,?_,?_⟩
            · simpa [roster,Rows.roster] using keys
            intro k
            obtain ⟨bytes,found,loaded,same,_⟩ := get k
            exact ⟨bytes,found,loaded,same⟩⟩
    else throw "No journal decision agreement."
  else throw "Duplicate journal owner."

end Fox.Migration.JournalCheck
