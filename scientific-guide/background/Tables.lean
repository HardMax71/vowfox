import Fox.Decision.Replay

/- A constructive lower bound on expressive power. Templates have no fields.
   The table ranges over strings in two supplied finite lists. -/
namespace Tables
open Fox

inductive Reply where
  | refuse (why : String)
  | accept (next : String) (ordered : List String)

def bare (name : String) : Record := ⟨name,[]⟩
def template (name : String) : Core.Template := ⟨name,[]⟩
def action : Reply → Core.Action
  | .refuse why => .reject why
  | .accept next ws => .commit (template next) (ws.map template)
def answer : Reply → Answer
  | .refuse why => .reject why
  | .accept next ws => .commit (bare next) (ws.map bare)
def after (s : String) : Reply → String
  | .refuse _ => s
  | .accept next _ => next

abbrev TableFn := String → String → Reply

def claim : Reply → Claim
  | .refuse why => { label := "cell", condition := .yes, reason := why }
  | .accept next ws =>
    { label := "cell", condition := .yes, target := next, fields := some [], work := some (ws.map bare) }

def cell (f : TableFn) (s e : String) : Route :=
  { state := s, event := e, domain := .yes, handler := .direct 0 (action (f s e)),
    explicit := true, reversible := false, claims := [claim (f s e)] }

def program (ss es ws : List String) (f : TableFn) : Program :=
  { name := "Table", complete := true, states := ss.map (·,[]), events := es.map (·,[]),
    sinks := ws.map (·,[]), routes := ss.flatMap fun s => es.map (cell f s) }

theorem lookup (ss es ws : List String) (f : TableFn) (s e : String)
    (hs : s ∈ ss) (he : e ∈ es) :
    (program ss es ws f).route s e = .ok (cell f s e) := by
  let rs := (program ss es ws f).routes
  let p := fun r : Route => r.state == s && r.event == e
  have present : cell f s e ∈ rs :=
    List.mem_flatMap.mpr ⟨s,hs,List.mem_map.mpr ⟨e,he,rfl⟩⟩
  have find : rs.find? p = some (cell f s e) := by
    cases h : rs.find? p with
    | none =>
      have bad := List.find?_eq_none.mp h (cell f s e) present
      simp [p,cell] at bad
    | some r =>
      have mem : r ∈ rs := List.mem_of_find?_eq_some h
      have sat : p r = true := List.find?_some h
      obtain ⟨t,_,hr⟩ := List.mem_flatMap.mp mem
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hr
      simp [p,cell] at sat
      rw [sat.1,sat.2]
  unfold Program.route
  change (program ss es ws f).routes.find? (fun r => r.state == s && r.event == e) = _ at find
  simp [find, Pure.pure, Except.pure]

theorem single (ss es ws : List String) (f : TableFn) (s e : String)
    (hs : s ∈ ss) (he : e ∈ es) :
    decideStep (program ss es ws f) (bare s) (bare e) = .ok (answer (f s e)) := by
  have pick := lookup ss es ws f s e hs he
  simp [bare, decideStep, pick, Bind.bind, Except.bind, Pure.pure, Except.pure]
  cases h : f s e with
  | refuse reason => simp [cell, Route.rules, Core.Decision.direct, Core.Decision.compile, Core.Guard.compile, Expr.conj, Expr.holds, Expr.yes, Expr.val, h, action, answer, Core.compileAction, evaluateAnswer]
  | accept next requests =>
    simp [cell, Route.rules, Core.Decision.direct, Core.Decision.compile, Core.Guard.compile,
          Expr.conj, Expr.holds, Expr.yes, Expr.val, h, action, answer,
          Core.compileAction, evaluateAnswer, List.map_map, Function.comp_def,
          Core.Template.compile, Record.evaluate, bare, template]

def reference (f : TableFn) (s : String) : List String → List Answer
  | [] => []
  | e :: tail => answer (f s e) :: reference f (after s (f s e)) tail

def run (m : Program) (s : Record) : List String → Check (List Answer)
  | [] => .ok []
  | e :: tail => do
    let a ← decideStep m s (bare e)
    return a :: (← run m (a.after s) tail)

theorem all_traces (ss es ws : List String) (f : TableFn)
    (closed : ∀ t ∈ ss, ∀ e ∈ es, after t (f t e) ∈ ss)
    (s : String) (hs : s ∈ ss) (events : List String) (legal : ∀ e ∈ events, e ∈ es) :
    run (program ss es ws f) (bare s) events = .ok (reference f s events) := by
  induction events generalizing s with
  | nil => rfl
  | cons e tail ih =>
    have he := legal e (by simp)
    have step := single ss es ws f s e hs he
    have next : (answer (f s e)).after (bare s) = bare (after s (f s e)) := by
      cases f s e <;> rfl
    have rest := ih _ (closed s hs e he) (fun u hu => legal u (by simp [hu]))
    simp [run,step,next,rest,reference,Bind.bind,Except.bind,Pure.pure,Except.pure]

#print axioms all_traces
end Tables
