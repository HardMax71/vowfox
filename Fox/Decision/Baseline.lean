import Fox.Decision.Replay
import Fox.Decision.Resolve
import Fox.Syntax.Projection

namespace Fox.Baseline
local instance : BEq Expr := instBEqOfDecidableEq

-- Keep route identity, domain, explicitness, undo and the ordered claims.
def project (r : Route) : Route := { r with handler := default }

def matchesCore (m n : Program) : Bool :=
  m.toSchemaSet == n.toSchemaSet && m.invs == n.invs && m.timers == n.timers &&
  m.complete == n.complete && m.routes.map project == n.routes.map project

private theorem found (m : Program) (s e : String) :
    (m.routes.map project).find? (fun r => r.state == s && r.event == e) =
      (m.route s e).toOption.map project := by
  rw [List.find?_map]
  change (m.routes.find? (fun r => r.state == s && r.event == e)).map project = _
  unfold Program.route
  cases (m.routes.find? (fun r => r.state == s && r.event == e)) <;> rfl

theorem execution {m n : Program} (same : matchesCore m n) (ok : Correct n)
    {s e : Record} {a : Answer} (returned : decideStep n s e = .ok a) :
    ∃ r, m.route s.tag e.tag = .ok r ∧ Meets m r (s.assignment "state" ++ e.assignment "event") a := by
  simp only [matchesCore, Bool.and_eq_true, beq_iff_eq] at same
  obtain ⟨⟨⟨⟨schema,hinv⟩,timers⟩,_⟩,routes⟩ := same
  obtain ⟨r,hr,h⟩ := execution_meets ok returned
  have eq := found m s.tag e.tag
  rw [routes, found, hr] at eq
  cases hmr : m.route s.tag e.tag with
  | error msg => rw [hmr] at eq; contradiction
  | ok r' =>
    refine ⟨r',rfl,?_⟩
    rw [hmr] at eq
    have sameR := Option.some.inj (show some (project r) = some (project r') from eq)
    have cs := congrArg Route.claims sameR
    have st := congrArg Route.state sameR
    have rv := congrArg Route.reversible sameR
    simp only [project] at cs st rv
    cases a <;> simp only [Meets,Program.WellTyped,Program.Fits,Program.inv,VC.changesTimer,
      schema,hinv,timers,cs,st,rv] at h ⊢ <;> exact h

private def title (node : Node) : String :=
  let n := if node.kind == "annotation" then node.arg 0 else node
  if ["policy","contract","invariant","cover","progress","exchange","commitment",
      "example","history","journal","process","declaration"].contains n.kind then
    n.kind ++ " " ++ n.word 1
  else n.kind

-- Return only names and source lines. Obligations can contain client data.
private def edit (name : String) (xs ys : List Node) : Option String := Id.run do
  for x in xs, y in ys do
    if Node.spelling x != Node.spelling y then
      return some s!"{name} first difference at {title x} (approved L{x.line}, candidate L{y.line})"
  if let some x := xs[ys.length]? then return some s!"{name} lost {title x} (approved L{x.line})"
  if let some y := ys[xs.length]? then return some s!"{name} added {title y} (candidate L{y.line})"
  return none

-- Preserve every declaration, including helper policies and original imports,
-- plus selected library declarations. Route facts come from the typed side.
structure UnitView where
  fixed : List Node
  program : Program

def view (doc : Node) (libs : List Node) : Check UnitView := do
  let (unit,_) ← surfaceTrees doc libs
  let parts := unit.parts.toList.map fun n =>
    if n.kind == "process" then
      Node.mk n.kind n.line (n.parts.filter fun x => x.kind != "start" && x.kind != "block")
    else n
  return ⟨doc.all "include" ++ parts, ← compile (← resolveTrees doc libs).1⟩

def processChange (x y : UnitView) : Option String :=
  match edit x.program.name x.fixed y.fixed with
  | some detail => some detail
  | none => if matchesCore x.program y.program then none
    else some s!"{x.program.name} route, invariant or timer changed"

/-- A candidate satisfying its core obligations meets the approved process
    obligations on every returned step, even after a rewrite of the handler. -/
theorem accepted {x y : UnitView} (same : processChange x y = none) (ok : Correct y.program)
    {s e : Record} {a : Answer} (returned : decideStep y.program s e = .ok a) :
    ∃ r, x.program.route s.tag e.tag = .ok r ∧
      Meets x.program r (s.assignment "state" ++ e.assignment "event") a := by
  apply execution _ ok returned
  unfold processChange at same
  split at same
  · contradiction
  · split at same
    · assumption
    · contradiction

private def documents (s : Snapshot) : Check (Table Node × List Node) := do
  let (root,deps) ← s.trees
  let (libs,other) := deps.partition (·.kind == "library")
  return (("root",root) :: other.map (fun d => ((d.arg 1).text,d)),libs)

-- Both snapshots must have passed strict checks, including dependency resolution.
def difference (a b : Snapshot) : Check (Option String) := do
  let (xs,ls) ← documents a
  let (ys,rs) ← documents b
  unless xs.map Prod.fst == ys.map Prod.fst do return some "participant or nested flow list"
  for (name,x) in xs, (_,y) in ys do
    unless x.kind == y.kind do return some s!"{name} kind changed"
    let issue ← if x.kind == "flow" then
      pure (edit ("flow " ++ x.word 1) x.parts.toList y.parts.toList)
    else do
      pure (processChange (← view x ls) (← view y rs))
    if issue.isSome then return issue
  return none

end Fox.Baseline
