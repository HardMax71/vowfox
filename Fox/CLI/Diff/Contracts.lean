import Fox.CLI.Diff.Probe

/- Compare a named obligation independently of the handler. A change to a
   premise can remove protection today without changing any decision. -/
namespace Fox.CLI.Diff
open Lean (toJson Json)
open Expr

structure Change where
  kind : String
  details : Json
  text : String

def change (kind text : String) (data : List (String × Json) := []) : Change :=
  ⟨kind,Json.mkObj ([("kind",toJson kind),("message",toJson text)] ++ data),text⟩

def witness (m : Program) (route : Route) (env : Assignment) : Record × Record :=
  let build (side tag : String) (schema : Schema) :=
    (Record.mk tag (variables side ((schema.lookup tag).getD []))).evaluate env
  (build "state" route.state m.states,build "event" route.event m.events)

-- A literal is only a possible boundary. For example, a comparison with
-- twice the amount need not change there. Check the entire proposed union
-- against the original formula before printing it as an exact range.
private def constants : Expr → List Int
  | .num n => [n,n+1]
  | .op _ x y => constants x ++ constants y
  | .choose p x y => constants p ++ constants x ++ constants y
  | _ => []

structure Extent where
  name : String
  intervals : List (Int × Int)
  check : Query
  deriving Inhabited

private def extent (m : Program) (r : Route) (guard : Expr) : Option Extent := do
  let [v] := guard.names | none
  let some (name,_,ty) := (m.env r.state r.event).find? fun (_,x,_) => x == .var v | none
  let .number l h ← m.types.lookup ty | none
  let lo : Int := l
  let hi : Int := h
  let cuts := ((constants guard).filter fun k => lo < k && k ≤ hi).eraseDups.mergeSort
  if cuts.length > 64 then none else
    let mut spans : List (Int × Int) := []
    for a in lo :: cuts, b in cuts ++ [hi+1] do
      if guard.holds [(v,a)] then
        match spans with
        | (k,t) :: rest => if t+1 == a then spans := (k,b-1) :: rest else spans := (a,b-1) :: spans
        | [] => spans := [(a,b-1)]
    if spans.isEmpty then failure
    let union := someOf (spans.map fun (a,b) =>
      conj (.op (.cmp .le) (.num a) (.var v)) (.op (.cmp .le) (.var v) (.num b)))
    let mismatch := disj (conj guard (not' union)) (conj union (not' guard))
    return ⟨name,spans.reverse,VC.exclude r "validate scope intervals" mismatch⟩

-- A proposed reply is evidence about one clause, never a new executable
-- branch. Try arbitrary typed successor fields and only the work needed
-- to separate the two claims. No inference is drawn from a missed example.
private def proposal (m : Program) (r : Route) (a b : Claim) : Option Answer := do
  if a.reason != "" then return .reject a.reason
  if a.forbidden != "" && b.target != "" then
    for route in m.routes do
      for rule in route.rules do
        if let .reject code := rule.result then return .reject code
  let tag ← if a.target != "" then some a.target else
    (m.states.find? fun (s,_) => s != "fresh" && s != b.target).orElse
      (fun _ => m.states.find? (·.1 != "fresh")) |>.map Prod.fst
  let fs ← m.states.lookup tag
  let fields := (variables "proposed" fs).map fun (f,x) =>
    if (m.fixed.lookup f).isSome then
      (f,Expr.var ((if r.state == "fresh" then "event_" else "state_") ++ f))
    else (f,x)
  let mut work := a.work.getD []
  if a.work.isNone then
    let extra := if b.forbidden != "" && b.forbidden != a.forbidden then some b.forbidden
      else if b.work == some [] then (m.sinks.find? (·.1 != a.forbidden)).map Prod.fst
      else none
    if let some port := extra then
      let payload ← m.sinks.lookup port
      work := [⟨port,variables "proposedWork" payload⟩]
  return .commit ⟨tag,fields⟩ work

private structure Question where
  route : Route
  kind : String
  label : String
  guard : Expr
  proposed : Option Answer := none
  actual : Bool := false
  deriving Inhabited

private def compareClaim (m : Program) (r t : Route) (old new : Option Claim) :
    List Question := Id.run do
  let mut qs := []
  for (left,right,added) in [(old,new,false),(new,old,true)] do
    let some a := left | continue
    let other := right.map (·.condition) |>.getD no
    if a.condition != other then
      let kind := if added then "scope_gained" else "scope_lost"
      qs := {route := r, kind, label := a.label, guard := conj a.condition (not' other)} :: qs
    let some b := right | continue
    if {a with condition := yes} == {b with condition := yes} then continue
    -- Prefer evidence from the permitting handler. Every other active
    -- clause then has to accept the very same reply. A separate proposal
    -- can still expose a change to an independently redundant promise.
    let kind := if added then "permission_gained" else "permission_lost"
    let permitting := if added then t else r
    let bad := someOf (permitting.rules.map fun rule =>
      every [rule.enabled,a.met rule.result,not' (b.met rule.result)])
    qs := {route := r, kind, label := a.label, guard := every [a.condition,b.condition,bad],
           actual := true} :: qs
    let some reply := proposal m r a b | continue
    let guard := every [a.condition,b.condition,m.safeOutput reply,a.met reply,not' (b.met reply)]
    qs := {route := r, kind, label := a.label, guard, proposed := some reply} :: qs
  return qs.reverse

private def describe (m n : Program) (root : Node) (fmt : Display) (q : Question) (env : Assignment)
    (bounds : Option Extent) : Check Change := do
  let r := q.route
  let other ← n.route r.state r.event
  let (s,e) := witness m r env
  let old ← decideStep m s e
  let new ← decideStep n s e
  let input := s.assignment "state" ++ e.assignment "event"
  let active := fun (t : Route) => t.claims.filter (·.condition.holds input)
  let gain := q.kind.endsWith "gained"
  let (left,right) := if gain then (active other,active r) else (active r,active other)
  let some a := left.find? (·.label == q.label)
    | throw "inconclusive: contract scope witness did not replay"
  let b := right.find? (·.label == q.label)
  let atInput := s!"{fmt.record s} + {fmt.record e}"
  let mut data := stepProbe m n root s e ++ [("contract",toJson q.label),("state",toJson s.tag),("event",toJson e.tag),
    ("beforeLine",toJson (Review.contractLine m q.label)),("afterLine",toJson (Review.contractLine n q.label)),
    ("input",Diagnostic.inputJson m r env),("before",Diagnostic.answerJson old),
    ("after",Diagnostic.answerJson new),("decisionChanged",toJson (old != new)),
    ("beforeApplies",toJson ((active r).map (·.label))),("afterApplies",toJson ((active other).map (·.label)))]
  let mut message := ""
  let mut detail := ""
  if q.actual then
    let reply := if gain then new else old
    unless left.all (fun c => (c.met reply).holds input) &&
        b.any (fun c => !(c.met reply).holds input) do
      throw "inconclusive: actual permission witness did not replay"
    let verb := if gain then "now permits the new handler's answer" else "no longer permits the previous handler's answer"
    data := [("permittedAnswer",Diagnostic.answerJson reply),("alsoBlockedBy",.arr #[])] ++ data
    message := s!"{q.label} {verb} at {atInput}."
  else if let some template := q.proposed then
    let reply := evaluateAnswer env template
    unless (m.safeOutput reply).holds [] && (a.met reply).holds input &&
        b.any (fun c => !(c.met reply).holds input) do
      throw "inconclusive: proposed contract answer did not replay"
    let blockers := (left.filter fun c => !(c.met reply).holds input).map (·.label)
    data := [("hypotheticalAnswer",Diagnostic.answerJson reply),("alsoBlockedBy",toJson blockers)] ++ data
    if !blockers.isEmpty then
      detail := " Other clauses on the permitting side still block it: " ++ String.intercalate ", " blockers ++ "."
    let verb := if gain then "now permits" else "no longer permits"
    message := s!"{q.label} {verb} a hypothetical answer at {atInput}: {fmt.answer reply}."
  else
    unless b.isNone do throw "inconclusive: contract difference did not replay"
    let verb := if gain then "now applies" else "no longer applies"
    message := s!"{q.label} {verb} at {atInput}."
    if let some x := bounds then
      let spans := x.intervals.map fun (a,b) => Json.mkObj [("from",toJson a),("through",toJson b)]
      data := ("field",toJson x.name) :: ("intervals",toJson spans) :: data
      let [side,field] := x.name.splitOn "." | throw "inconclusive: unknown input field"
      let showVal := fmt.field (if side == "event" then e.tag else s.tag) field
      let ranges := x.intervals.map fun (l,h) =>
        if l == h then showVal l else s!"{showVal l} through {showVal h}"
      message := s!"{q.label} {verb} on {r.title} for {x.name} {String.intercalate ", " ranges}."
    let remaining := (right.filter Claim.exact).map (·.label)
    if !remaining.isEmpty then
      let side := if gain then "Before" else "After"
      detail := s!" {side} the edit, {String.intercalate ", " remaining} independently fixes the answer at this input."
      data := ("independentExact",toJson remaining) :: data
  let outcome := if old == new then s!"Both versions give {fmt.answer old} at {atInput}."
    else s!"At {atInput}, {fmt.answer old} -> {fmt.answer new}."
  return change q.kind (message ++ " " ++ outcome ++ detail) data

def contractChanges (m n : Program) (root : Node) (fmt : Display) : IO (Array Change) := do
  let mut questions := #[]
  for r in m.routes do
    let .ok t := n.route r.state r.event | continue
    if r.event == "after" && m.timers.lookup r.state != n.timers.lookup r.state then continue
    if r.claims == t.claims then continue
    for name in ((r.claims ++ t.claims).map (·.label)).eraseDups do
      if name == "fallback" then continue
      let atName := fun (x : Route) => x.claims.find? (·.label == name)
      questions := questions ++ (compareClaim m r t (atName r) (atName t)).toArray
  let answers ← solve (questions.map fun q => VC.exclude q.route (q.label ++ " " ++ q.kind) q.guard)
  let positive := (questions.zip answers).filter (·.2.sat)
  let found := positive.filter fun (q,_) => q.proposed.isNone || !positive.any (fun (x,_) =>
    x.actual && x.route.title == q.route.title && x.label == q.label && x.kind == q.kind)
  let ranges := found.map fun (q,_) => if !q.actual && q.proposed.isNone then extent m q.route q.guard else none
  let checks ← solve (ranges.filterMap (·.map (·.check)))
  let mut i := 0
  let mut result := #[]
  for (q,f) in found, band in ranges do
    let valid := band.isSome && !checks[i]!.sat
    if band.isSome then i := i+1
    result := result.push (← IO.ofExcept (describe m n root fmt q f.values (if valid then band else none)))
  for q in questions do
    if q.kind != "scope_lost" then continue
    let sameName := fun (x : Question) =>
      x.route.title == q.route.title && x.label == q.label && x.kind.startsWith "scope_"
    if questions.any (fun x => sameName x && x.kind == "scope_gained") &&
        !found.any (fun (x,_) => sameName x) then
      result := result.push (change "scope_equivalent"
        s!"{q.label}: rewritten condition covers the same inputs on {q.route.title}."
        [("contract",toJson q.label),("state",toJson q.route.state),("event",toJson q.route.event)])
  return result

-- Several independent contracts may limit the same request. Report the
-- strongest declared cap for the port. Reachability is a separate question.
def limitChanges (m n : Program) : Check (Array Change) := do
  let old := (← historyPolicy m []).limits
  let new := (← historyPolicy n []).limits
  let mut result := #[]
  for port in ((old ++ new).map (·.port)).eraseDups do
    let atPort := fun (xs : List History.Limit) => xs.filter (·.port == port)
    let cap := fun xs => ((atPort xs).map (·.high)).min?
    let a := cap old
    let b := cap new
    if a == b then continue
    let showBound := fun (k : Option Nat) => (k.map toString).getD "no declared cap"
    let weaker := b.isNone || (a.isSome && a.get! < b.get!)
    let count := (if weaker then a else b).get! + 1
    let verb := if weaker then "no longer excludes" else "now excludes"
    result := result.push (change "request_limit"
      (s!"{port} per case: {showBound a} -> {showBound b}. The cap {verb} count {count}. " ++
       "This compares the declared limits alone.")
      [("port",toJson port),("beforeLimit",toJson a),("afterLimit",toJson b),
       ("beforeContracts",toJson ((atPort old).map (·.name))),("afterContracts",toJson ((atPort new).map (·.name))),
       ("firstChangedCount",toJson count),("weaker",toJson weaker)])
  if !old.isEmpty then
    for (port,_) in n.sinks do
      if (m.sinks.lookup port).isSome then continue
      result := result.push (change "new_request"
        s!"{port} is a new request. Should it count towards an existing per-case limit?"
        [("port",toJson port),("limitedPorts",toJson ((old.map (·.port)).eraseDups))])
  return result

end Fox.CLI.Diff
