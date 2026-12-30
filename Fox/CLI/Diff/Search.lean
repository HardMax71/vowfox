import Fox.CLI.Diff.Inputs
import Fox.CLI.Output

namespace Fox.CLI.Diff.Execution
open Lean (toJson Json)
open Portable

private def maxSteps := 8
private def maxNodes := 512
private def maxAttempts := 4096

private def bounds (alphabet : List Json) (tried visited : Nat) :=
  Json.mkObj [("maxSteps",toJson maxSteps),("maxNodes",toJson maxNodes),
    ("maxAttempts",toJson maxAttempts),("maxInputs",toJson eventLimit),
    ("inputCount",toJson alphabet.length),("attempts",toJson tried),("nodes",toJson visited)]

-- Collapse repeated visits using the concrete population. This is only
-- search pruning. Acceptance of a trace always replays its full histories.
private def signature (s : Position) : String :=
  let view := fun f : Frame =>
    if f.records.isEmpty then f.saved else Json.arr #[.arr f.records,f.pending]
  (Json.arr #[view s.1,view s.2]).compress

private def rank : String → Nat
  | "work" | "decision" | "completion" | "priority" => 4
  | "availability" => 3
  | "record" => 2
  | _ => 1

-- Only explore an external arrival exactly at the first due instant.
-- A wake is a separate real call. Do not silently jump over earlier timers
-- or count time twice when a second participant becomes due in a tie.
private structure Exchange (policy : Policy) where
  request : Json
  reply : Json
  checked : policy.decide request = .ok reply

private def invoke (policy : Policy) (req : Json) : Option (Exchange policy) :=
  match h : policy.decide req with
  | .error _ => none
  | .ok reply => some ⟨req,reply,h⟩

private def schedule (policy : Policy) (size : Nat) (req : Json) (wakeOnly := false) :
    Option (List (Exchange policy)) := do
  let .flow p := policy | none
  let pop ← (Linked.populationOf p size req).toOption
  let x ← (Linked.decode p size (inputRow req)).toOption
  guard ((x.event.2.tag == "after") == wakeOnly)
  if let some i := Flow.Host.lock p.model pop then
    guard (wakeOnly && i == x.index && x.delay == 0)
  let c ← pop[x.index]?
  guard ((Flow.deadlines p.model c).all fun d => x.delay ≤ d)
  let mut calls := []
  let mut arrival := req
  if let some role := Flow.firstDue p.model (Flow.Host.advance p.model c x.delay) then
    let mut wake := req.setObjVal! "event" (toJson (role ++ ".wake"))
    for _ in [:c.length] do
      let call ← invoke policy wake
      let reply := call.reply
      guard (reply.getObjValD "decision" == toJson "commit")
      calls := call :: calls
      arrival := (resumeFlow arrival reply).setObjVal! "afterMs" (toJson 0)
      let pending := reply.getObjValD "pendingWake"
      if pending == .null then break
      guard (pending.getObjValD "case" == req.getObjValD "case" &&
        pending.getObjValD "afterMs" == toJson 0)
      wake := arrival.mergeObj pending
    let last ← calls.head?
    guard (last.reply.getObjValD "pendingWake" == .null)
  if wakeOnly then return calls.reverse
  return ((← invoke policy arrival) :: calls).reverse

private def scheduled (p : Pair) (r : Row) :
    Option (List (Exchange p.before) × List (Exchange p.after)) := do
  let a ← schedule p.before p.size r.left
  let b ← schedule p.after p.size r.right
  guard (a.length > 1 || b.length > 1)
  return (a,b)

private def work {policy} (calls : List (Exchange policy)) :=
  calls.flatMap fun c => ((c.reply.getObjValD "requests").getArr?.toOption.getD #[]).toList

private def scoreOf (p : Pair) (r : Row) (kind : String) : Nat := Id.run do
  if kind != "availability" then return rank kind
  let some reply := r.a.toOption <|> r.b.toOption | return 2
  if reply.getObjValD "decision" != toJson "commit" then return 2
  if let some (a,b) := scheduled p r then
    if work a != work b then return 4
  return 3

private structure Candidate where
  path : List Input
  last : Input
  kind : String
  score : Nat

private structure Search where
  best : Option Candidate := none
  tried : Nat := 0
  visited : Nat := 1
  depth : Nat := 0

private def search (p : Pair) (start : Position) (alphabet : List Json) : Search := Id.run do
  let mut result : Search := {}
  let mut seen : Std.HashSet String := {signature start}
  let mut queue := #[(start,([] : List Input))]
  for i in [:maxNodes] do
    let some (s,path) := queue[i]? | break
    if path.length ≥ maxSteps then break
    for x in inputs p s alphabet do
      if result.tried ≥ maxAttempts then return result
      result := {result with tried := result.tried+1, depth := path.length+1}
      let r := evaluate p s x
      if let some kind := difference p r then
        let score := scoreOf p r kind
        if result.best.all (fun c => c.score < score) then
          result := {result with best := some ⟨path.reverse,x,kind,score⟩}
          if score == 4 then return result
      if path.length+1 ≥ maxSteps || queue.size ≥ maxNodes then continue
      let some t := advance s r | continue
      let key := signature t
      if seen.contains key then continue
      seen := seen.insert key
      queue := queue.push (t,x :: path)
      result := {result with visited := queue.size}
  return result

-- A failed review can show the triggering requests and replies, but must
-- keep the candidate checkpoint internal to the replay.
private def visible (j : Json) : Json :=
  if let .ok obj := j.getObj? then .obj (obj.erase "checkpoint") else j

private def answer (side : String) (out : Check Json) : String × Json :=
  match out with
  | .ok value => (side ++ "Reply",visible value)
  | .error msg => (side ++ "Error",toJson msg)

def stepJson (p : Pair) (r : Row) : Json :=
  Json.mkObj ([("afterMs",toJson r.input.delay),("event",r.input.event),
    ("beforeRequest",visible r.left),("afterRequest",visible r.right),answer "before" r.a,answer "after" r.b,
    ("difference",toJson (difference p r))] ++
    (if p.size == 0 then [] else [("case",toJson (r.input.index+1))]))

private def describe (kind : String) (out : Check Json) : String := Id.run do
  let .ok j := out | return "input unavailable"
  let label := (j.getObjValD "decision").getStr?.toOption.getD ""
  let reason := (j.getObjValD "reason").getStr?.toOption.getD ""
  let info := match kind with
    | "work" => " requests " ++ (j.getObjValD "requests").compress
    | "priority" => " pending wake " ++ (j.getObjValD "pendingWake").compress
    | "completion" => " finished " ++ (j.getObjValD "finished").compress
    | "clock" =>
      if let .ok obj := (j.getObjValD "records").getObj? then
        " wakeInMs " ++ (Json.mkObj (obj.toList.map fun (a,v) => (a,v.getObjValD "wakeInMs"))).compress
      else " wakeInMs " ++ (j.getObjValD "wakeInMs").compress
    | "record" => " " ++ (if (j.getObjVal? "records").isOk then (j.getObjValD "records").compress
        else (Json.mkObj (["state","fields","stack","answers"].map fun k => (k,j.getObjValD k))).compress)
    | _ => ""
  return label ++ (if reason.isEmpty then "" else " " ++ reason) ++ info

private def explain (p : Pair) (rows : List Row) (kind origin : String) : String := Id.run do
  let scope := match p.size with
    | 0 => ""
    | 1 => " (1 case)"
    | n => s!" ({n} cases)"
  let mut lines := [s!"From {origin}{scope}, the two versions differ in {kind}."]
  for (r,i) in rows.zipIdx 1 do
    let k := if p.size == 0 then "" else s!"case {r.input.index+1}, "
    let mut line := s!"  {i}. {k}+{r.input.delay} ms {r.input.event.compress}"
    if let some diff := difference p r then
      line := line ++ s!"\n     before {describe diff r.a}\n     after  {describe diff r.b}"
    lines := line :: lines
  return String.intercalate "\n" lines.reverse

private def exchanges {policy} (xs : List (Exchange policy)) :=
  toJson (xs.map fun e => Json.mkObj [("request",visible e.request),("reply",visible e.reply)])

private def order (p : Pair) (r : Row) : Option Json := do
  let a ← schedule p.before p.size r.left true
  let b ← schedule p.after p.size r.right true
  guard (!a.isEmpty || !b.isEmpty)
  return Json.mkObj [("before",exchanges a),("after",exchanges b),
    ("beforeWork",toJson (work a)),("afterWork",toJson (work b))]

def evidence (p : Pair) (path : List Input) (final : Input) (stats : Json)
    (expected : Option String := none) (initial : Option Position := none) : Check Change := do
  let some (steps,last) := replay p (initial.getD p.start) path final
    | throw "inconclusive: execution difference did not replay"
  let some kind := difference p last | throw "inconclusive: no observable difference on replay"
  unless expected.all (· == kind) do throw "inconclusive: execution difference changed on replay"
  let rows := steps ++ [last]
  let origin := if initial.isSome then "saved state" else "fresh"
  let mut fields := [("start",toJson origin),("difference",toJson kind),
    ("steps",toJson (rows.map (stepJson p))),("search",stats)]
  if p.size > 0 then fields := ("cases",toJson p.size) :: fields
  if last.left == last.right && last.a.isOk && last.b.isOk then
    fields := ("probe",Json.mkObj [("request",visible last.left)]) :: fields
  let mut text := explain p rows kind origin
  if kind == "availability" then
    if let some wakes := order p last then
      fields := ("wakeOrder",wakes) :: fields
    if let some (a,b) := scheduled p last then
      let left := toJson (work a)
      let right := toJson (work b)
      fields := ("afterScheduling",Json.mkObj [("before",exchanges a),("after",exchanges b),
        ("beforeWork",left),("afterWork",right)]) :: fields
      let summary := fun {policy} (calls : List (Exchange policy)) =>
        String.intercalate " then " (calls.map fun c =>
          (c.request.getObjValD "event").compress ++ " " ++ describe "work" (.ok c.reply))
      text := text ++ "\n  Deliver the event after the required wakes at that instant." ++
        "\n     before " ++ summary a ++ "\n     after  " ++ summary b
  return change "execution_trace" text fields

def compare (a b : Policy) (sizes : List Nat) (extra : List Json := [])
    (initial : Option Position := none) : Check Change := do
  let candidates := (extra ++ events a ++ events b).eraseDups
  let alphabet := candidates.take eventLimit
  let mut searches := #[]
  let mut best := none
  let mut score := 0
  for size in sizes do
    let pair := Pair.mk a b size
    let result := search pair (initial.getD pair.start) alphabet
    let stats := (bounds alphabet result.tried result.visited).mergeObj (Json.mkObj [
      ("cases",toJson size),("depthTried",toJson result.depth),
      ("inputsTruncated",toJson (Decidable.decide (candidates.length > eventLimit)))])
    searches := searches.push stats
    if let some c := result.best then
      if score < c.score then
        best := some (pair,c,stats)
        score := c.score
        if score == 4 then break
  if let some (p,c,stats) := best then return ← evidence p c.path c.last stats (some c.kind) initial
  return change "execution_search" "No distinguishing execution found in the bounded search. Behavioural equivalence is unresolved."
    [("status",toJson "inconclusive"),("searches",.arr searches)]

-- Only a byte-identical checked closure earns an unchanged flow result.
-- For other pairs, even an exhausted finite sample leaves the question open.
def flows (oldFile : String) (a b : Linked.Policy) (identical : Bool) : Check CLI.Result := do
  let common := (a.sizes.filter b.sizes.contains).eraseDups.mergeSort
  let sizes := common.filter fun n => 0 < n && n ≤ caseLimit
  let info := Json.mkObj [("scope",toJson "linked executions"),("certified",toJson false),
    ("beforeFile",toJson oldFile),("beforeSizes",toJson a.sizes),("afterSizes",toJson b.sizes),
    ("caseLimit",toJson caseLimit),("sharedRouteDecisions",toJson "not_compared")]
  if identical then
    return {
      text := "Both checked flows have identical source and dependencies.",status := "unchanged",
      details := info.setObjVal! "changes" (.arr #[])}
  let unresolved := fun why => change "execution_search" why [("status",toJson "inconclusive")]
  let result ← match compatible a b with
    | .error why => pure (unresolved why)
    | .ok _ =>
      if sizes.isEmpty then pure (unresolved "No common checked population size within the comparison limit.")
      else compare (.flow a) (.flow b) sizes
  let found := result.kind == "execution_trace"
  return {
    text := result.text,code := if found then 1 else 3,
    status := if found then "changed" else "inconclusive",
    details := info.setObjVal! "changes" (.arr #[result.details])}

end Fox.CLI.Diff.Execution
