import Fox.CLI.Diff.Trace
import Fox.CLI.Diff.Execution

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

private def domainValues (d : Domain) (cuts : List Int) : List Int :=
  match d with
  | .key => [keyValue "\"K1\"",keyValue "\"K2\""]
  | .instant => [0,1]
  | .number lo hi =>
    let values := [(lo : Int),hi,lo+1] ++ cuts.flatMap fun x => [x,x-1,x+1]
    ((values.filter fun x : Int => lo ≤ x && x ≤ hi).eraseDups).take 12

-- Vary one field at a time around each endpoint and guard literal.
private def samples (m : Program) (port : String) : List Record := Id.run do
  let some schema := m.events.lookup port | return []
  let guards := (m.routes.filter (·.event == port)).flatMap fun r =>
    r.rules.flatMap fun rule => literals rule.enabled
  let cuts := guards.eraseDups.take 16
  let choices := schema.map fun (f,t) => (f,domainValues (m.types.lookup t).get! cuts)
  let base := choices.map fun (f,vs) => (f,Expr.num vs.head!)
  let mut rows : List Record := [⟨port,base⟩]
  for (name,vs) in choices do
    for v in vs.drop 1 do
      let fs := base.map fun (f,x) => (f,if f == name then Expr.num v else x)
      rows := ⟨port,fs⟩ :: rows
      if rows.length == eventLimit then return rows.reverse
  return rows.reverse

private def message (m : Program) (types : Table Node) (aliasName : String) (e : Record) :
    Option Json := do
  let key := fun v : Int =>
    if v < 0 then some ("\"K" ++ toString v.natAbs ++ "\"") else Linked.keyName v
  let fields ← (encodeFieldsBy m types m.events key e).toOption
  let port := if aliasName.isEmpty then e.tag else aliasName ++ "." ++ e.tag
  return Json.mkObj [("port",toJson port),("fields",fields)]

private def ordinary (p : DecisionPolicy) : List Json := Id.run do
  let m := p.program
  let events := ((alphabet m).toOption.getD []) ++
    (m.events.filter (·.1 != "after")).flatMap (fun (name,_) => samples m name)
  let rows := events.filterMap (message m p.types "")
  return if p.machine.canUndo then toJson "undo" :: rows else rows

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
    let events := examples ++ accepts.flatMap (samples r.program)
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
