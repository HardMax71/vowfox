import Fox.CLI.LiveFrames

namespace Fox.CLI.LiveLayout
open Lean (toJson Json)
open Recorded Fox.Migration

-- Read the public replacement with the same accessors as a new export.
-- Keep the rows as a list, since lookup alone would hide duplicates.
private def snapshot (entry : Json) : Check (String × Reissue.Snapshot) := do
  return (← readAs entry "caseId",⟨← readAs entry "revision",← entry.getObjVal? "saved"⟩)

def replacement (raw : Json) : Check (Nat × Table Reissue.Snapshot) := do
  let edition ← readAs raw "edition"
  let rows ← (← raw.getObjVal? "rows").getArr?
  return (edition,← rows.toList.mapM snapshot)

theorem replacement_exact (edition : Nat) (rows : Table Reissue.Snapshot) :
    replacement (LiveReview.replacementRows edition rows) = .ok (edition,rows) := by
  let emit : String × Reissue.Snapshot → Json := fun (id,item) =>
    Json.mkObj [("caseId",toJson id),("revision",toJson item.revision),("saved",item.saved)]
  have entries : snapshot ∘ emit = fun x => pure (id x) := by
    funext x
    rfl
  change (do
    let items ← ((rows.map emit).toArray.map id).toList.mapM snapshot
    return (edition,items) : Check _) = _
  rw [Array.map_id,List.toList_toArray,List.mapM_map,entries,List.mapM_pure,List.map_id]
  rfl

end Fox.CLI.LiveLayout
