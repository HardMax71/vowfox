import Fox.Decision.Language

namespace Fox.Migration

/-- Recover the current record and the complete ordered undo stack. -/
theorem restore_records {f g : Record → Record} {current : Record} {stack : List Record}
    (each : ∀ r ∈ current :: stack, g (f r) = r) :
    g (f current) = current ∧ (stack.map f).map g = stack := by
  have all : ((current :: stack).map f).map g = current :: stack := by
    rw [List.map_map]
    exact (List.map_congr_left (g := id) each).trans (List.map_id _)
  exact List.cons.inj all

end Fox.Migration
