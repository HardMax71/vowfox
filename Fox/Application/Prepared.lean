import Fox.Application.Interpret

/- Prepare each decision program once per caller. The index is private to
   the program and retains the first route, even for hand-built inputs with
   duplicate keys. The reference semantics stay in Program.runtime. -/
namespace Fox.Prepared

structure Entry where
  state : String
  event : String
  domain : Expr
  rules : List Rule
  reversible : Bool

private def entry (r : Route) : Entry := ⟨r.state,r.event,r.domain,r.rules,r.reversible⟩

/-- This is the entire decision policy for already decoded records. The
    boundary codec additionally needs names, types and state invariants. -/
structure Policy where
  routes : List Entry
  timers : Table Nat
  canUndo : Bool

def lower (m : Program) : Policy := ⟨m.routes.map entry,m.timers,m.runtime.canUndo⟩

private abbrev Index := Std.HashMap (String × String) Entry

private def index (rs : List Entry) : Index :=
  rs.foldr (fun r xs => xs.insert (r.state,r.event) r) ∅

private theorem lookup (rs : List Route) (s e : String) :
    (index (rs.map entry))[(s,e)]? =
      (rs.find? (fun r => r.state == s && r.event == e)).map entry := by
  induction rs with
  | nil => simp [index]
  | cons r rs ih =>
    change ((index (rs.map entry)).insert (r.state,r.event) (entry r))[(s,e)]? = _
    rw [Std.HashMap.getElem?_insert, List.find?_cons, ih]
    by_cases h : r.state = s ∧ r.event = e
    · simp [h.1,h.2]
    · have off : (r.state == s && r.event == e) = false := by simpa using h
      simp [off,h]

private def run (i : Index) (s e : Record) : Option Answer := do
  let r ← i[(s.tag,e.tag)]?
  let vals := s.assignment "state" ++ e.assignment "event"
  unless r.domain.holds vals do none
  let [arm] := r.rules.filter (·.enabled.holds vals) | none
  return evaluateAnswer vals arm.result

private theorem decision (m : Program) (s e : Record) :
    run (index (m.routes.map entry)) s e = (decideStep m s e).toOption := by
  unfold run decideStep Program.route
  rw [lookup]
  cases found : m.routes.find? (fun r => r.state == s.tag && r.event == e.tag) with
  | none => rfl
  | some r =>
    simp only [Option.map_some,entry,Bind.bind,Except.bind,Option.bind,Pure.pure,Except.pure]
    split
    · cases r.rules.filter (·.enabled.holds (s.assignment "state" ++ e.assignment "event")) with
      | nil => rfl
      | cons _ rest => cases rest <;> rfl
    · rfl

private theorem reversible (m : Program) (s e : Record) :
    (((index (m.routes.map entry))[(s.tag,e.tag)]?).map Entry.reversible).getD false =
      m.runtime.reversible s e := by
  rw [lookup]
  simp only [Program.runtime,Program.route]
  cases m.routes.find? (fun r => r.state == s.tag && r.event == e.tag) <;> rfl

def Policy.machine (p : Policy) : Runtime.Machine Record Record Record :=
  let i := index p.routes
  { run := run i
    reversible := fun s e => (i[(s.tag,e.tag)]?.map Entry.reversible).getD false
    sameStage := fun s t => s.tag == t.tag
    canUndo := p.canUndo
    delay := fun s => p.timers.lookup s.tag
    internal := fun e => e.tag == "after"
    expiry := some {tag := "after"} }

def machine (m : Program) := (lower m).machine

/-- Equality of machines includes both refusals and undefined inputs,
    undo, elapsed time and expiry. It imposes no reachability assumption. -/
theorem correct (m : Program) : machine m = m.runtime := by
  have a : run (index (m.routes.map entry)) = m.runtime.run := funext fun s => funext (decision m s)
  have b : (fun s e : Record =>
      ((index (m.routes.map entry))[(s.tag,e.tag)]?.map Entry.reversible).getD false) =
      m.runtime.reversible := funext fun s => funext (reversible m s)
  unfold machine Policy.machine lower
  dsimp only
  rw [a,b]
  rfl

end Fox.Prepared
