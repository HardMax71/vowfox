import Fox.CLI.Diff.Trace
import Fox.CLI.Diff.Execution
import Fox.Equivalence.Arithmetic

/- A small alphabet for finding witnesses. Inputs always pass through both
   decoders. No finite set of samples is a proof of behavioural equality. -/
namespace Fox.CLI.Diff.Execution
open Lean (toJson Json)
open Portable

def eventLimit := 128
def caseLimit := 32

-- Only public endpoints participate. A link into a nested child is not
-- permission to submit that child's internal messages from the outside.
private def ports (p : Linked.Policy) :=
  (p.model.accepts ++ p.model.offers.map (fun d : Flow.Delivery => (d.1,d.2.tag))).eraseDups

private def publicShape (p : Linked.Policy) := Id.run do
  let mut shape := []
  for (a,name) in ports p do
    let r := (p.model.roles.lookup a).get!
    let types := (p.types.lookup a).get!
    let sig := ((r.program.events.lookup name).getD []).map fun (f,t) =>
      (f,t,r.origins.lookup t,r.program.types.lookup t,(types.lookup t).map Node.text)
    shape := (a ++ "." ++ name,sig) :: shape
  for e in p.model.edits do
    shape := (e.role ++ "." ++ e.kind,[]) :: shape
  return shape.eraseDups.mergeSort (fun a b => a.1 ≤ b.1)

def compatible (a b : Linked.Policy) : Check Unit := do
  let roles := fun p : Linked.Policy => (p.model.roles.map Prod.fst).mergeSort
  unless roles a == roles b do throw "Participant aliases differ. No role correspondence was assumed."
  unless publicShape a == publicShape b do
    throw "Public inlets or field types differ. No input conversion was assumed."

private def literals : Expr → List Int
  | .num x => [x]
  | .op _ x y => literals x ++ literals y
  | .choose p x y => literals p ++ literals x ++ literals y
  | _ => []

private def boundary (e : Expr) : List (String × Int) :=
  let p := Equivalence.Arithmetic.describe e
  match p.axis.left,p.axis.right with
  | .var name,.num 0 => p.test.cuts.map (name,·)
  | _,_ => []

-- A later rule may test a field supplied by an earlier call. Trace a
-- threshold back through one write, including a constant adjustment.
private abbrev Thresholds := Std.HashMap (String × String) (List Int)

private def recordCut (cuts : Thresholds) (k : String × String) (n : Int) :=
  let ns := cuts.getD k []
  if ns.length ≥ 16 || ns.contains n then cuts else cuts.insert k (n :: ns)

private def writes (m : Program) : Thresholds := Id.run do
  let mut cuts : Thresholds := {}
  for r in m.routes do
    for arm in r.rules do
      for e in (Equivalence.Guards.lower arm.enabled).atoms do
        for (field,n) in boundary e do
          if field.startsWith "state_" then cuts := recordCut cuts (r.state,field) n
  if cuts.isEmpty then return {}
  let mut rows : Thresholds := {}
  for r in m.routes do
    for arm in r.rules do
      let .commit t _ := arm.result | continue
      for (field,value) in t.fields do
        let (.var name,k) := Equivalence.Arithmetic.shift value | continue
        if !name.startsWith "event_" then continue
        for n in cuts.getD (t.tag,"state_" ++ field) [] do
          rows := recordCut rows (r.event,name) (n-k)
  return rows

private def domainValues (d : Domain) (cuts : List Int) : List Int :=
  let nearby := cuts.flatMap fun x => [x,x-1,x+1]
  match d with
  | .key => [keyValue "\"K1\"",keyValue "\"K2\""]
  | .instant => ((0 :: 1 :: nearby.filter fun x => 0 ≤ x && x < 2^63).eraseDups).take 12
  | .number lo hi =>
    let values := [(lo : Int),hi,lo+1] ++ nearby
    ((values.filter fun x : Int => lo ≤ x && x ≤ hi).eraseDups).take 12

-- Try actual event thresholds as well as literals. For example, neither
-- literal in amount + 73 < 5073 gives the distinguishing input 5000.
private def samples (m : Program) (port : String) (saved : Option Record := none)
    (prior : Thresholds := {}) :
    List Record := Id.run do
  let some schema := m.events.lookup port | return []
  let guards := (m.routes.filter fun r => r.event == port && saved.all (·.tag == r.state)).flatMap fun r =>
    r.rules.map (·.enabled)
  let direct := guards.flatMap fun g =>
    let atoms := (Equivalence.Guards.lower g).atoms
    match saved with
    | none => atoms.flatMap boundary
    | some s => atoms.flatMap fun e =>
      let specialised := replaceFields "state" s.fields e
      if specialised = e then [] else boundary specialised
  -- Saved values only suggest the event field they actually constrain.
  if saved.isSome && direct.isEmpty then return []
  let raw := if saved.isSome then [] else (guards.flatMap literals).eraseDups.take 16
  let choices := schema.map fun (f,t) =>
    let cuts := direct.filterMap fun (p : String × Int) => if p.1 == "event_" ++ f then some p.2 else none
    let copied := prior.getD (port,"event_" ++ f) []
    (f,domainValues (m.types.lookup t).get! ((cuts ++ raw ++ copied).eraseDups.take 16))
  let base := choices.map fun (f,vs) => (f,Expr.num vs.head!)
  let mut rows : List Record := if saved.isSome then [] else [⟨port,base⟩]
  for (name,vs) in choices do
    if saved.isSome && !direct.any (fun p => p.1 == "event_" ++ name) then continue
    for v in (if saved.isSome then vs else vs.drop 1) do
      let fs := base.map fun (f,x) => (f,if f == name then Expr.num v else x)
      rows := ⟨port,fs⟩ :: rows
      if rows.length == eventLimit then return rows.reverse
  return rows.reverse

def message (m : Program) (types : Table Node) (aliasName : String) (e : Record) :
    Option Json := do
  let key := fun v : Int =>
    if v < 0 then some ("\"K" ++ toString v.natAbs ++ "\"") else Linked.keyName v
  let fields ← (encodeFieldsBy m types m.events key e).toOption
  let port := if aliasName.isEmpty then e.tag else aliasName ++ "." ++ e.tag
  return Json.mkObj [("port",toJson port),("fields",fields)]

private def ordinary (p : DecisionPolicy) : List Json := Id.run do
  let m := p.program
  let prior := writes m
  let events := ((alphabet m).toOption.getD []) ++
    (m.events.filter (·.1 != "after")).flatMap (fun (name,_) => samples m name none prior)
  let rows := events.filterMap (message m p.types "")
  return if p.machine.canUndo then toJson "undo" :: rows else rows

def savedEvents (p : DecisionPolicy) (s : Record) :=
  if s.fields.isEmpty then [] else
    (p.program.events.flatMap fun (name,_) => samples p.program name (some s)).filterMap
      (message p.program p.types "")

def savedDeliveries (p : Linked.Policy) (pop : Flow.Population) : List Json := Id.run do
  let mut rows := #[]
  for c in pop do
    for (k,name) in p.model.accepts do
      let some slot := c.lookup k | continue
      if slot.state.fields.isEmpty then continue
      let r := (p.model.roles.lookup k).get!
      for e in samples r.program name (some slot.state) do
        let some raw := message r.program (p.types.lookup k).get! k e | continue
        if !rows.contains raw then rows := rows.push raw
        if rows.size == eventLimit then return rows.toList
  return rows.toList

private def linked (p : Linked.Policy) : List Json := Id.run do
  let mut rows := []
  for (a,e) in p.model.offers do
    if let some raw := message (p.model.roles.lookup a).get!.program (p.types.lookup a).get! a e then
      rows := raw :: rows
  for e in p.model.edits do
    let name := e.role ++ "." ++ e.kind
    if e.kind == "undo" then rows := toJson name :: rows
    else
      let amounts := if e.kind == "reverse" then [0] else
        (e.amount.map (fun v => [v])).getD [1,2]
      for i in (if e.kind == "amend" then [0] else [1,2] : List Nat) do
        for n in amounts do
          let fields := Json.mkObj [("receipt",toJson i),("amount",toJson n)]
          rows := Json.mkObj [("port",toJson name),("fields",fields)] :: rows
  for (a,r) in p.model.roles do
    let accepts := p.model.accepts.filterMap fun (k,port) => if k == a then some port else none
    if accepts.isEmpty then continue
    let examples := ((alphabet r.program).toOption.getD []).filter fun e => accepts.contains e.tag
    let prior := writes r.program
    let events := examples ++ accepts.flatMap (fun port => samples r.program port none prior)
    for e in events do
      if let some raw := message r.program (p.types.lookup a).get! a e then rows := raw :: rows
  return rows.reverse

def events (p : Policy) : List Json :=
  match p with
  | .ordinary d => ordinary d
  | .flow f => linked f
  | .journal .. => []

-- Probe the last on-time millisecond and the first overdue millisecond
-- relative to the clocks that actually survived on each side.
private def clocks (s : Frame) (index : Nat) : List (Nat × String) := Id.run do
  if s.records.isEmpty then
    return (s.pending.getNat?.toOption.map (·,"wake")).toList
  let .ok obj := s.records[index]!.getObj? | return []
  return obj.toList.filterMap fun (a,r) => do
    let t ← (r.getObjValD "wakeInMs").getNat?.toOption
    return (t,a ++ ".wake")

def inputs (p : Pair) (s : Position) (alphabet : List Json) : List Input := Id.run do
  let mut xs := []
  if p.size > 0 then
    for w in [s.1.pending,s.2.pending] do
      if let .ok i := (w.getObjValD "case").getNat? then
        xs := Input.mk (i-1) 0 (w.getObjValD "event") :: xs
    if !xs.isEmpty then return xs
  for i in [:max 1 p.size] do
    -- Vary the first sampled identity across cases without losing the
    -- possibility that the same key occurs in two different cases.
    let ordered := alphabet.drop i ++ alphabet.take i
    let ticks := (clocks s.1 i ++ clocks s.2 i).eraseDups
    let times := ((ticks.map Prod.fst).eraseDups.mergeSort.flatMap fun t => [t,t-1])
    for dt in (0 :: times).eraseDups do
      for e in ordered do xs := Input.mk i dt e :: xs
      for (t,name) in ticks do
        if t == dt then xs := Input.mk i dt (toJson name) :: xs
  return xs.reverse

end Fox.CLI.Diff.Execution
