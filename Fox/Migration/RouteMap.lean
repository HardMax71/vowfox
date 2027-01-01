import Fox.Application.Prepared
import Fox.Migration.Simulation

/- Check whether renaming state tags preserves all stored turns.
   The contract checker independently establishes the source requirements. -/
namespace Fox.Migration.RouteMap
open Prepared (Entry project findEntry select execute reverse_flag)

def retag (f : String → String) (s : Record) : Record := {s with tag := f s.tag}

def renameRule (f : String → String) (r : Rule) : Rule :=
  {r with result := Simulation.answer (retag f) r.result}

def renameRow (f : String → String) (r : Entry) : Entry :=
  {r with state := f r.state, rules := r.rules.map (renameRule f)}

def renameTimer (f : String → String) (t : String × Nat) := (f t.1,t.2)

/-- A sufficient structural test. Preserve first-match order and every
    compiled guard and result. Equality also retains rule line metadata. -/
abbrev Compatible (f : String → String) (m n : Program) :=
  n.routes.map project = (m.routes.map project).map (renameRow f) ∧
  n.timers = m.timers.map (renameTimer f) ∧ n.runtime.canUndo = m.runtime.canUndo

theorem eq_tag {f : String → String} (inj : Function.Injective f) (s t : String) :
    (f s == f t) = (s == t) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, inj.eq_iff]

variable {f : String → String} {m n : Program}

theorem lookup (inj : Function.Injective f) (ok : Compatible f m n) (s e : String) :
    findEntry (n.routes.map project) (f s) e =
      (findEntry (m.routes.map project) s e).map (renameRow f) := by
  unfold findEntry
  rw [ok.1,List.find?_map]
  simp only [Function.comp_def,renameRow,eq_tag inj]

theorem clocks (inj : Function.Injective f) (ts : Table Nat) (s : String) :
    (ts.map (renameTimer f)).lookup (f s) = ts.lookup s := by
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    obtain ⟨t,d⟩ := a
    simp only [List.map_cons,renameTimer,List.lookup_cons,eq_tag inj,ih]

private theorem evaluate (ρ : Assignment) (a : Answer) :
    evaluateAnswer ρ (Simulation.answer (retag f) a) =
      Simulation.answer (retag f) (evaluateAnswer ρ a) := by
  cases a <;> rfl

private theorem selection (ρ : Assignment) (r : Entry) :
    select ρ (renameRow f r) = (select ρ r).map (Simulation.answer (retag f)) := by
  unfold select
  simp only [renameRow,List.filter_map,Function.comp_def,renameRule]
  split
  · cases r.rules.filter (·.enabled.holds ρ) with
    | nil => rfl
    | cons a tail =>
      cases tail with
      | nil => exact congrArg some (evaluate ρ a.result)
      | cons => rfl
  · rfl

/-- An injective extension preserves stage equality even on raw records
    whose tags do not belong to the old schema. -/
theorem agrees (inj : Function.Injective f) (ok : Compatible f m n) :
    Simulation.Agrees m.runtime n.runtime (retag f) id where
  run s e := by
    rw [execute,execute]
    change (findEntry (n.routes.map project) (f s.tag) e.tag).bind
      (select (s.assignment "state" ++ e.assignment "event")) = _
    rw [lookup inj ok]
    cases findEntry (m.routes.map project) s.tag e.tag with
    | none => rfl
    | some r => exact selection _ r
  reversible s e := by
    rw [reverse_flag,reverse_flag]
    change ((findEntry (n.routes.map project) (f s.tag) e.tag).map Entry.reversible).getD false = _
    rw [lookup inj ok]
    cases findEntry (m.routes.map project) s.tag e.tag <;> rfl
  stage s t := eq_tag inj s.tag t.tag
  canUndo := ok.2.2
  delay s := by
    change n.timers.lookup (f s.tag) = m.timers.lookup s.tag
    rw [ok.2.1,clocks inj]
  internal _ := rfl
  expiry := rfl

end Fox.Migration.RouteMap
