import Fox.Application.Interpret
import Fox.Check.Solver
import Fox.Codegen.Model

/- Replay inputs with the same interpreter as vowfox decide. The test printers
   receive concrete values only and never run the target decision tree. -/
namespace Fox.Codegen

structure Turn where
  now : Nat
  input : Runtime.Input Record
  answers : List Answer
  saved : Runtime.Store Record Record
  wake : Option Nat

structure Probe where
  state : Record
  event : Record
  result : Check Turn

structure Scenario where
  name : String
  initial : Record
  turns : List Turn
  keys : List (Int × String) := []
  probes : List Probe := []

private def turn (m : Program) (store : Runtime.Store Record Record) (now : Nat)
    (input : Runtime.Input Record) : Check Turn := do
  let rev := store.revision
  let (answers,saved) ← Runtime.post m.runtime store (toString rev) rev now input
  return ⟨now,input,answers,saved,Runtime.nextWake m.runtime saved⟩

private def valid (m : Program) (state : Record) :=
  (m.inv state.tag).holds (state.assignment "state")

/-- The interpreter trusts the saved state, while the generated code checks its invariants. -/
def probe (m : Program) (state event : Record) : Probe :=
  let result := if valid m state then turn m {frame := ⟨state,[]⟩} 0 (.event event)
    else .error "InvalidInput"
  ⟨state,event,result⟩

private def keysOf (m : Program) (schema : Schema) (r : Record) : List Int :=
  let fields := (schema.lookup r.tag).getD []
  r.fields.filterMap fun (name,e) =>
    if (fields.lookup name).any (isKey m) then some (e.val []) else none

/-- Rules only copy keys, so naming the ones that go in names the ones that come out. -/
private def nameKeys (m : Program) (states events : List Record) (keys : List (Int × String)) :
    List (Int × String) :=
  let used := states.flatMap (keysOf m m.states) ++ events.flatMap (keysOf m m.events)
  keys ++ (used.eraseDups.filter fun x => (keys.lookup x).isNone).map fun x => (x, s!"\"key{x}\"")

def scenario (m : Program) (name : String) (initial : Record)
    (inputs : List (Nat × Runtime.Input Record)) (keys : List (Int × String) := [])
    (probes : List Probe := []) : Check Scenario := do
  unless valid m initial do
    throw s!"cannot generate test {name}: initial state violates an invariant of {initial.tag}"
  let mut store : Runtime.Store Record Record := {frame := ⟨initial,[]⟩}
  let mut turns := []
  for (now,input) in inputs do
    let next ← turn m store now input
    turns := next :: turns
    store := next.saved
  let events := inputs.filterMap fun (_,input) => match input with | .event e => some e | _ => none
  let keys := nameKeys m (initial :: probes.map (·.state)) (events ++ probes.map (·.event)) keys
  return {name, initial, turns := turns.reverse, keys, probes}

private def fromExample (m : Program) (n : Node) : Check Scenario := do
  replay m n
  let (env,initial) ← exampleStart m n
  let mut now := 0
  let mut inputs := []
  for step in n.all "step" do
    now := ((step.find? "duration").map duration).getD now
    let input ← if step.has "wake" then pure Runtime.Input.wake
      else if step.has "undo" then pure .undo
      else do pure (.event (← sample m env m.events (step.one "request")))
    inputs := (now,input) :: inputs
  -- Quoted keys are already restricted to the Fox key alphabet. Keep given
  -- names distinct even when a literal happens to spell the same name.
  let mut keys := Node.fold (fun token _ parts =>
    if token.startsWith "\"" then [(keyValue token,token)] else parts.flatten) n
  for (name,value,_) in env do
    let mut label := name
    for _ in [:keys.length+1] do
      if !keys.any (·.2 == "\"" ++ label ++ "\"") then break
      label := label ++ "_"
    keys := (value.val [],"\"" ++ label ++ "\"") :: keys
  scenario m (n.word 1) initial inputs.reverse keys

def testQueries (m : Program) : List Query :=
  m.states.map (VC.inhabited m) ++
    (m.routes.filter (fun r => r.explicit && r.event != "after")).flatMap fun r =>
      r.rules.map (VC.feasible r)

private def witness (fs : Array Finding) (q : Query) : Check Assignment := do
  let some f := fs.find? (·.query == q) | throw s!"missing test witness for {q.label}"
  unless f.sat && q.formula.holds f.values do throw s!"invalid test witness for {q.label}"
  return f.values

private def endpoint (m : Program) (fields : Fields) (upper : Bool) : Assignment :=
  fields.filterMap fun (f,ty) =>
    if isKey m ty then none else
      let (lo,hi) := bounds m ty
      some ("event_" ++ f, Int.ofNat (if upper then hi else lo))

-- Feasibility is checked on the whole input domain, including states the
-- host would reject. Try the checked inhabitant with the same event, then
-- the domain endpoints. Recheck the entire branch before using a candidate.
private def branchInput (m : Program) (fs : Array Finding) (r : Route) (b : Rule) :
    Check (Option Assignment) := do
  let q := VC.feasible r b
  let env ← witness fs q
  if (m.inv r.state).holds env then return some env
  let fields := (m.states.lookup r.state).get!
  let valid ← witness fs (VC.inhabited m (r.state, fields))
  let event := (m.events.lookup r.event).get!
  let base := valid ++ env.filter (fun (v,_) => v.startsWith "event_")
  return [base, endpoint m event false ++ base, endpoint m event true ++ base].find? (q.formula.holds ·)

private def edges (m : Program) (side tag : String) (fields : Fields) (base : Assignment) : List Record :=
  (fields.filter fun (_,ty) => !isKey m ty).flatMap fun (f,ty) =>
    let (lo,hi) := bounds m ty
    [(lo : Int) - 1, lo, hi, hi + 1].map fun x =>
      (Record.mk tag (variables side fields)).evaluate ((side ++ "_" ++ f, x) :: base)

private def ranges (m : Program) (fs : Array Finding) : Check (List Scenario) := do
  let lowest := fun (tag,fields) =>
    (Record.mk tag (variables "event" fields)).evaluate (endpoint m fields false)
  let fresh := Record.mk "fresh" []
  let mut cases := []
  for (tag,fields) in m.events do
    let probes := (edges m "event" tag fields (endpoint m fields false)).map (probe m fresh)
    if probes.isEmpty then continue
    cases := (← scenario m (tag ++ " range") fresh [(0,.event (lowest (tag,fields)))] [] probes) :: cases
  let some event := m.events.head?.map lowest | return cases.reverse
  for (tag,fields) in m.states do
    let env ← witness fs (VC.inhabited m (tag,fields))
    let probes := (edges m "state" tag fields env).map (probe m · event)
    if probes.isEmpty then continue
    let state := (Record.mk tag (variables "state" fields)).evaluate env
    cases := (← scenario m (tag ++ " range") state [(0,.event event)] [] probes) :: cases
  return cases.reverse

def scenarios (m : Program) (fs : Array Finding) : Check (List Scenario) := do
  let examples ← (m.annotations.filter (·.kind == "example")).mapM (fromExample m)
  let mut cases := []
  for (tag,fields) in m.states do
    let some ms := m.timers.lookup tag | continue
    let env ← witness fs (VC.inhabited m (tag,fields))
    let state := (Record.mk tag (variables "state" fields)).evaluate env
    cases := (← scenario m ("deadline " ++ tag) state [(ms,.wake),(ms+1,.wake)]) :: cases
  for r in m.routes do
    if !r.explicit || r.event == "after" then continue
    for (b,i) in r.rules.zipIdx do
      let some env ← branchInput m fs r b | continue
      let state := (Record.mk r.state (variables "state" (m.states.lookup r.state).get!)).evaluate env
      let event := (Record.mk r.event (variables "event" (m.events.lookup r.event).get!)).evaluate env
      let name := s!"{r.state} on {r.event} branch {i+1}"
      cases := (← scenario m name state [(0,.event event)]) :: cases
  return examples ++ cases.reverse ++ (← ranges m fs)

end Fox.Codegen
