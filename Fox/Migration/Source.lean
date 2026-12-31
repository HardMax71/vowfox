import Fox.Migration.Rows

/- Comparing two equal exports cannot expose a value both lost.
   Use the same key universe to compare an independently supplied source
   and the current export, before converting any row. -/
namespace Fox.Migration.Source
open Cohort Rows

inductive Difference (K : Type) where
  | sourceKeys
  | currentKeys
  | edition
  | value (key : K)

variable {K A : Type} [DecidableEq A] (r : Roster K) (name : K → String)

def difference (source current : Batch A) : Option (Difference K) :=
  match read r name source, read r name current with
  | none, _ => some .sourceKeys
  | _, none => some .currentKeys
  | some a, some b =>
    if a.edition = b.edition then
      (r.keys.find? fun k => decide (a.records k ≠ b.records k)).map .value
    else some .edition

theorem agreed {source current : Batch A}
    (ok : difference r name source current = none) :
    ∃ s, Matches r name source s ∧ Matches r name current s := by
  unfold difference at ok
  cases a : read r name source with
  | none => rw [a] at ok; contradiction
  | some x =>
    cases b : read r name current with
    | none => rw [a,b] at ok; contradiction
    | some y =>
      simp only [a,b] at ok
      split at ok
      · rename_i same
        simp [List.find?_eq_none] at ok
        have eq : x = y := by
          cases x
          cases y
          exact Live.mk.injEq .. |>.mpr ⟨same,funext fun k => ok k (r.complete k)⟩
        rw [← eq] at b
        exact ⟨x,(read_iff ..).mp a,(read_iff ..).mp b⟩
      · contradiction

end Fox.Migration.Source
