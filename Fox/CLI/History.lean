import Fox.CLI.History.Input
import Fox.CLI.Diff.Execution

/- One branch is a prefix and a set of joint clock assignments. The
   representative only chooses the next decision. Final witnesses replay
   the entire order at a single solution of all accumulated constraints. -/
namespace Fox.CLI.History
open Lean (toJson Json)
open Flow.Zone Placement

private def saved (reply : Json) :=
  Json.mkObj (["state","fields","ageMs","stack"].map fun k => (k,reply.getObjValD k))

private def mismatch (call : Call) (reply : Json) :=
  (call.claims.filter fun c => !c.holds reply).map Ask.Fact.name

-- Extend a contrary prefix. Even on a tie, a named predecessor must
-- occur first. All linked gaps have already been checked by solve.
private def finish (log : Log) (times : Nat → Nat) (left : List Nat) : Check (List Nat) := do
  let mut result := #[]
  let mut todo := left
  for _ in [:left.length] do
    let some i := todo.find? (fun i => ready log.pre todo i &&
        todo.all fun j => times i ≤ times j) | throw "Cyclic precedence links."
    result := result.push i
    todo := todo.erase i
  return result.toList

-- Reconstruct elapsed time independently from successive wire replies.
-- An age copied from a representative branch is never a witness.
private def witness (p : DecisionPolicy) (log : Log) (times : Nat → Nat)
    (ids : List Nat) (expected : Bool) : Check Json := do
  unless ids.mergeSort == log.indices do throw "inconclusive: incomplete schedule"
  let mut last := 0
  let mut seen := []
  let mut frame : Diff.Execution.Frame := {saved := log.initial}
  let mut steps := #[]
  let mut ok := true
  for i in ids do
    let call := log.call i
    unless last ≤ times i && seen.all (fun j => !log.pre i j) do
      throw "inconclusive: conflicting schedule"
    let req := frame.request ⟨0,times i - last,call.event⟩
    let reply ← decide p false req
    let diff := mismatch call reply
    if !diff.isEmpty then ok := false
    steps := steps.push <| Json.mkObj [("id",toJson call.id),("atMs",toJson (times i)),
      ("request",req),("reply",reply),("mismatches",toJson diff)]
    last := times i
    seen := i :: seen
    frame := {saved := saved reply}
  unless ok == expected do throw "inconclusive: schedule changed on replay"
  return .arr steps

private structure Cursor where
  prior : Json
  origin : Origin
  delay : Option Nat
  zone : Matrix
  seen : List Nat := []

-- Only cache prefixes whose observations all matched. The remaining
-- IDs fix which links still apply. The reset coordinate and age offset
-- must agree, even when both branches render the same sampled age.
private abbrev Key := List Nat × String × Nat × Nat × Option Nat

private def Cursor.key (cur : Cursor) (left : List Nat) : Key :=
  (left,cur.prior.compress,cur.origin.index,cur.origin.initial,cur.delay)

private structure Search where
  past : Std.HashMap Key Region := {}
  reused : Nat := 0
  matching : Option Json := none
  contrary : Option Json := none
  regions : Nat := 0
  stop : Option String := none

private def Search.done (s : Search) :=
  s.stop.isSome || (s.matching.isSome && s.contrary.isSome)

private def explore (p : DecisionPolicy) (log : Log) (cur : Cursor)
    (left : List Nat) (s : Search) : Nat → Check Search
  | 0 => throw "inconclusive: incomplete enumeration"
  | fuel+1 => do
    let mut result := s
    for i in left do
      let rest := left.erase i
      unless ready log.pre rest i do continue
      let call := log.call i
      let tests := cuts cur.origin i cur.delay call.age
      for z in Placement.split tests (first i rest ++ cur.zone) do
        if result.done then return result
        if result.regions ≥ regionLimit then
          return {result with stop := some "Region limit reached."}
        result := {result with regions := result.regions+1}
        match Placement.solve log.calls.size z with
        | .empty _ => continue
        | .unknown => return {result with stop := some "No checked clock assignment."}
        | .point times _ _ =>
          let age := cur.origin.age i (fun j => times j)
          let req := (cur.prior.setObjVal! "event" call.event).setObjVal! "ageMs" (toJson age)
          let (reply,t) ← decideTurn p false req
          let path := i :: cur.seen
          if !(mismatch call reply).isEmpty then
            if result.contrary.isNone then
              let order := path.reverse ++ (← finish log times rest)
              result := {result with contrary := some (← witness p log times order false)}
          else if rest.isEmpty then
            if result.matching.isNone then
              result := {result with matching := some (← witness p log times path.reverse true)}
          else
            let origin := if t.entered == 0 then cur.origin else Origin.mk i 0
            let next : Cursor := ⟨saved reply,origin,p.machine.delay t.frame.current,z,path⟩
            let key := next.key rest
            let previous := result.past.getD key []
            if covered log.calls.size z previous then
              result := {result with reused := result.reused+1}
            else
              result ← explore p log next rest result fuel
              if !result.done then
                result := {result with past := result.past.insert key (z :: previous)}
    return result

private def report (s : Search) : Result := Id.run do
  let evidence := Json.mkObj [("regions",toJson s.regions),("reused",toJson s.reused),
    ("regionLimit",toJson regionLimit),
    ("callLimit",toJson callLimit),("matching",toJson s.matching),("contrary",toJson s.contrary)]
  if let some why := s.stop then
    return {text := why,status := "inconclusive",code := 3,
            details := evidence.setObjVal! "reason" (toJson why)}
  let (status,code,text) : String × UInt32 × String :=
    if s.matching.isNone then ("inconsistent",1,"No admissible schedule reproduces the observations.")
    else if s.contrary.isSome then ("ambiguous",1,"Some admissible schedules match and some disagree.")
    else ("consistent",0,"Every admissible schedule matches the observations.")
  let details := evidence.mergeObj <| Json.mkObj [
    ("possible",toJson s.matching.isSome),("universal",toJson s.contrary.isNone)]
  return {text := text ++ " Use --json for replayable schedules.",status,code,details}

private def review (p : DecisionPolicy) (data : Json) : Check Result := do
  let log ← parse p data
  match Placement.solve log.calls.size log.zone with
  | .empty _ => throw "The call windows and links admit no timeline."
  | .unknown => throw "inconclusive: no checked initial clock assignment"
  | .point times _ _ => discard <| finish log times log.indices
  let (initial,_) ← decodeFrame p log.initial
  let age ← Recorded.readAs log.initial "ageMs"
  let start : Cursor := ⟨log.initial,⟨0,age⟩,p.machine.delay initial.current,log.zone,[]⟩
  let result ← explore p log start log.indices {} log.calls.size
  if result.matching.isNone && result.contrary.isNone && result.stop.isNone then
    throw "inconclusive: no replayable schedule"
  return report result

def run (p : DecisionPolicy) (data : String) : Result :=
  match Json.parse data >>= review p with
  | .ok r => r
  | .error msg =>
    if msg.startsWith "inconclusive:" then report {stop := some msg}
    else {text := msg,code := 2,status := "invalid",details := Json.mkObj [("reason",toJson msg)]}

end Fox.CLI.History
