import Fox.CLI.LiveFrames

namespace Fox.CLI.LiveLayout
open Lean (toJson Json)
open Recorded Fox.Migration

-- Read the public replacement with the same accessors as a new export.
-- Keep the rows as a list, since lookup alone would hide duplicates.
private def snapshot (entry : Json) : Check (String × Json) := do
  return (← readAs entry "caseId",← entry.getObjVal? "saved")

def replacement (raw : Json) : Check (Table Json) := do
  let rows ← (← raw.getObjVal? "rows").getArr?
  rows.toList.mapM snapshot

theorem replacement_exact (rows : Table Json) :
    replacement (LiveReview.replacementRows rows) = .ok rows := by
  let emit : String × Json → Json := fun (id,item) =>
    Json.mkObj [("caseId",toJson id),("saved",item)]
  have entries : snapshot ∘ emit = fun x => pure (id x) := by
    funext x
    rfl
  change ((rows.map emit).toArray.map id).toList.mapM snapshot = _
  rw [Array.map_id,List.toList_toArray,List.mapM_map,entries,List.mapM_pure,List.map_id]
  rfl

end Fox.CLI.LiveLayout
