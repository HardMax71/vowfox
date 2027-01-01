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
  deriving DecidableEq

def project (r : Route) : Entry := ⟨r.state,r.event,r.domain,r.rules,r.reversible⟩

def findEntry (rs : List Entry) (s e : String) :=
  rs.find? fun r => r.state == s && r.event == e

private theorem find_projected (m : Program) (s e : String) :
    findEntry (m.routes.map project) s e = (m.route s e).toOption.map project := by
  rw [findEntry,List.find?_map,Program.route_toOption]
  rfl

-- Refusals are answers. An invalid domain or a non-singleton choice
-- is undefined, even when two enabled rules have the same result.
def select (ρ : Assignment) (r : Entry) : Option Answer :=
  if r.domain.holds ρ then
    match r.rules.filter (·.enabled.holds ρ) with
    | [arm] => some (evaluateAnswer ρ arm.result)
    | _ => none
  else none

theorem execute (p : Program) (s e : Record) :
    p.runtime.run s e =
      (findEntry (p.routes.map project) s.tag e.tag).bind
        (select (s.assignment "state" ++ e.assignment "event")) := by
  rw [find_projected]
  change (decideStep p s e).toOption = _
  unfold decideStep
  cases p.route s.tag e.tag with
  | error => rfl
  | ok r =>
    simp only [project,select,Bind.bind,Except.bind,Option.bind,
      show (Except.ok r : Check Route).toOption = some r from rfl,Option.map_some,Pure.pure,Except.pure]
    split
    · generalize r.rules.filter (·.enabled.holds (s.assignment "state" ++ e.assignment "event")) = enabled
      match enabled with
      | [] | [_] | _::_::_ => rfl
    · rfl

theorem reverse_flag (p : Program) (s e : Record) :
    p.runtime.reversible s e =
      ((findEntry (p.routes.map project) s.tag e.tag).map Entry.reversible).getD false := by
  rw [find_projected]
  change (((p.route s.tag e.tag).toOption.map Route.reversible).getD false) = _
  cases p.route s.tag e.tag <;> rfl

/-- This is the entire decision policy for already decoded records. The
    boundary codec additionally needs names, types and state invariants. -/
structure Policy where
  routes : List Entry
  timers : Table Nat
  canUndo : Bool

def lower (m : Program) : Policy := ⟨m.routes.map project,m.timers,m.runtime.canUndo⟩

private abbrev Index := Std.HashMap (String × String) Entry

private def index (rs : List Entry) : Index :=
  rs.foldr (fun r xs => xs.insert (r.state,r.event) r) ∅

private theorem lookup (rs : List Entry) (s e : String) :
    (index rs)[(s,e)]? = findEntry rs s e := by
  unfold findEntry
  induction rs with
  | nil => simp [index]
  | cons r rs ih =>
    change ((index rs).insert (r.state,r.event) r)[(s,e)]? = _
    rw [Std.HashMap.getElem?_insert, List.find?_cons, ih]
    by_cases h : r.state = s ∧ r.event = e
    · simp [h.1,h.2]
    · have off : (r.state == s && r.event == e) = false := by simpa using h
      simp [off,h]

private def run (i : Index) (s e : Record) : Option Answer :=
  i[(s.tag,e.tag)]?.bind (select (s.assignment "state" ++ e.assignment "event"))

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
  have a : run (index (m.routes.map project)) = m.runtime.run := by
    funext s e
    rw [run,lookup,execute]
  have b : (fun s e : Record =>
      ((index (m.routes.map project))[(s.tag,e.tag)]?.map Entry.reversible).getD false) =
      m.runtime.reversible := by
    funext s e
    rw [lookup,reverse_flag]
  unfold machine Policy.machine lower
  dsimp only
  rw [a,b]
  rfl

end Fox.Prepared
