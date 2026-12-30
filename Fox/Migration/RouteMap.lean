import Fox.Application.Interpret
import Fox.Migration.Simulation

/- Check whether renaming state tags preserves all stored turns.
   The contract checker independently establishes the source requirements. -/
namespace Fox.Migration.RouteMap

def retag (f : String → String) (s : Record) : Record := {s with tag := f s.tag}

structure Row where
  state : String
  event : String
  domain : Expr
  rules : List Rule
  reversible : Bool
  deriving DecidableEq

def project (r : Route) : Row := ⟨r.state,r.event,r.domain,r.rules,r.reversible⟩

def renameRule (f : String → String) (r : Rule) : Rule :=
  {r with result := Simulation.answer (retag f) r.result}

def renameRow (f : String → String) (r : Row) : Row :=
  {r with state := f r.state, rules := r.rules.map (renameRule f)}

def renameTimer (f : String → String) (t : String × Nat) := (f t.1,t.2)

/-- A sufficient structural test. Preserve first-match order and every
    compiled guard and result. Equality also retains rule line metadata. -/
abbrev Compatible (f : String → String) (m n : Program) :=
  n.routes.map project = (m.routes.map project).map (renameRow f) ∧
  n.timers = m.timers.map (renameTimer f) ∧ n.runtime.canUndo = m.runtime.canUndo

private theorem eq_tag {f : String → String} (inj : Function.Injective f) (s t : String) :
    (f s == f t) = (s == t) := by
  rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]
  exact ⟨fun h => inj h,congrArg f⟩

private theorem find (m : Program) (s e : String) :
    (m.routes.map project).find? (fun r => r.state == s && r.event == e) =
      (m.route s e).toOption.map project := by
  rw [List.find?_map]
  unfold Program.route
  change (m.routes.find? (fun r => r.state == s && r.event == e)).map _ = _
  cases m.routes.find? (fun r => r.state == s && r.event == e) <;> rfl

variable {f : String → String} {m n : Program}

theorem lookup (inj : Function.Injective f) (ok : Compatible f m n) (s e : String) :
    (n.route (f s) e).toOption.map project =
      ((m.route s e).toOption.map project).map (renameRow f) := by
  rw [← find,← find,ok.1,List.find?_map]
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

-- No assumption that the requested tag exists, belongs to a domain, or
-- enables exactly one rule. Every undefined branch is transported too.
def select (ρ : Assignment) (r : Row) : Option Answer := do
  unless r.domain.holds ρ do none
  let [arm] := r.rules.filter (·.enabled.holds ρ) | none
  return evaluateAnswer ρ arm.result

private theorem selection (ρ : Assignment) (r : Row) :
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

theorem execute (p : Program) (s e : Record) :
    p.runtime.run s e =
      ((p.route s.tag e.tag).toOption.map project).bind
        (select (s.assignment "state" ++ e.assignment "event")) := by
  change (decideStep p s e).toOption = _
  unfold decideStep
  cases p.route s.tag e.tag with
  | error => rfl
  | ok r =>
    simp only [project,select,Bind.bind,Except.bind,Option.bind,
      show (Except.ok r : Check Route).toOption = some r from rfl,Option.map_some,Pure.pure,Except.pure]
    split
    · cases r.rules.filter (·.enabled.holds (s.assignment "state" ++ e.assignment "event")) with
      | nil => rfl
      | cons _ rest => cases rest <;> rfl
    · rfl

private theorem reverse_flag (p : Program) (s e : Record) :
    p.runtime.reversible s e =
      (((p.route s.tag e.tag).toOption.map project).map Row.reversible).getD false := by
  change (((p.route s.tag e.tag).toOption.map Route.reversible).getD false) = _
  cases p.route s.tag e.tag <;> rfl

/-- An injective extension preserves stage equality even on raw records
    whose tags do not belong to the old schema. -/
theorem agrees (inj : Function.Injective f) (ok : Compatible f m n) :
    Simulation.Agrees m.runtime n.runtime (retag f) id where
  run s e := by
    rw [execute,execute]
    change ((n.route (f s.tag) e.tag).toOption.map project).bind
      (select (s.assignment "state" ++ e.assignment "event")) = _
    rw [lookup inj ok]
    cases (m.route s.tag e.tag).toOption.map project with
    | none => rfl
    | some r => exact selection _ r
  reversible s e := by
    rw [reverse_flag,reverse_flag]
    change (((n.route (f s.tag) e.tag).toOption.map project).map Row.reversible).getD false = _
    rw [lookup inj ok]
    cases (m.route s.tag e.tag).toOption.map project <;> rfl
  stage s t := eq_tag inj s.tag t.tag
  canUndo := ok.2.2
  delay s := by
    change n.timers.lookup (f s.tag) = m.timers.lookup s.tag
    rw [ok.2.1,clocks inj]
  internal _ := rfl
  expiry := rfl

end Fox.Migration.RouteMap
