import Fox.Check.Solver
import Fox.History.Cycle.Induction
import Fox.Extension.Exchange

/- Symbolic prefixes for ordinary and expiry decisions. Refusals add no work.
   On exhaustion of either exploration budget we explicitly stop short of success. -/
namespace Fox
open Expr

open History

private def goals (m : Program) (n : Node) : Check (List Goal) := do
  let q := n.one "premise"
  let mut out := #[]
  for r in m.routes do
    let s := r.state
    if q.has "tags" && !(q.one "tags").names.contains s then continue
    if q.word 1 == "fresh" && s != "fresh" then continue
    if q.has "duration" then
      if r.event != "after" then continue
      ensure q (m.timers.lookup s == some (duration (q.one "duration"))) "cover timer mismatch"
    else if r.event == "after" || (q.has "port" && (q.one "port").text != r.event) then continue
    let env := m.env s r.event
    let test ← if q.has "expr" then predicate m.toSchemaSet env (q.one "expr") (routeTags s r.event) else pure yes
    let outcome ← if n.has "outcome" then some <$> claim m n s r.event env else pure none
    out := out.push (Goal.mk (n.word 1) s r.event test outcome)
  return out.toList

def historyPolicy (m : Program) (xs : List Exchange) : Check Policy := do
  let bounds := m.annotations.filter fun a => a.kind == "contract" && a.has "per"
  let claims := m.annotations.filter (·.kind == "progress")
  let covers := m.annotations.filter (·.kind == "cover")
  if bounds.isEmpty && claims.isEmpty && xs.isEmpty && covers.isEmpty then return {}
  let edits := m.annotations.any (fun a => ["journal","undo"].contains a.kind)
  let limits ← bounds.mapM fun c => do
    let k := (c.one "port").text
    discard <| lookup c m.sinks k
    return Limit.mk (c.word 1) k (numeral (c.word 7)).get!
  let progress ← claims.mapM fun n => do
    let [source,target] := n.all "tags" | throw "invalid progress clause"
    for tag in source.names ++ target.names do
      discard <| lookup n m.states tag
    for a in n.all "assumption" do
      if a.text != "timers" then discard <| lookup n m.events a.text
    return Response.mk (n.word 1) source.names target.names ((n.all "assumption").map Node.text)
  let unique := xs.map fun x => Correlation.mk x.name x.send x.keys x.pending
  let names := covers.map (·.word 1)
  unless names.eraseDups == names do throw "duplicate cover"
  return ⟨limits,unique,progress,names,(← covers.mapM (goals m)).flatten,edits⟩

private def checkStatic (m : Program) (pol : Policy) (p : Path) : Check Unit := do
  for c in pol.progress do
    if let q :: _ := silenceChecks m p c then
      throw s!"{q.label} after {p.events}"
  for c in pol.limits do
    if let q :: _ := boundChecks p c then
      throw s!"{q.label} ({(sent c.port p.work).length}) after {p.events}"

-- The solver and the certificate elaborator use the same search order.
-- The history theorem checks a round transcript independently of this loop.
def explorePaths {M : Type → Type} [Monad M] [MonadExcept String M]
    (ask : Array Query → M (Array Finding)) (m : Program) (pol : Policy)
    (detail : Path → Assignment → String := fun _ _ => "") :
    M (Nat × Array Finding × Transcript) := do
  let mut need := pol.progress.flatMap Response.sources
  let mut ps : List Path := [{}]
  -- Keep the arriving edge models in frontier order solely for diagnostics.
  let mut incoming : Array Finding := #[]
  let mut pendingNames := pol.covers
  let mut rounds := #[]
  let mut evidence := #[]
  let mut fallback := []
  let mut searchPolicy := pol
  if inductivePolicy m pol then
    let checks := (inductiveQueries m pol).toArray
    let proofs ← ask checks
    if proofs.size != checks.size then throw "incomplete induction evidence"
    if let some failed := proofs.find? (·.sat) then
      if pol.edits || (attemptQueries m pol).isEmpty then
        throw failed.describe
      -- A local inequality can fail on an unreachable state. Save the
      -- complete trial for deterministic replay, then check every path.
      fallback := proofs.toList.map Finding.sat
      evidence := proofs.map fun f => {f with query := {f.query with witness := f.sat}}
    else
      evidence := proofs
      searchPolicy := witnesses pol
  else if pol.edits && pol.exhaust then
    throw "inconclusive: no inductive proof for histories with undo or journal adjustments"
  let mut paths := 0
  while !ps.isEmpty && (searchPolicy.exhaust || !pendingNames.isEmpty || !need.isEmpty) do
    for p in ps, j in [:ps.length] do
      if let .error msg := checkStatic m searchPolicy p then
        throw (msg ++ detail p ((incoming[j]?.map Finding.values).getD []))
      need := need.filter (· != p.state.tag)
    paths := paths + ps.length
    let next := candidates m searchPolicy ps
    let steps := next.map (edge searchPolicy)
    let overflow := if paths + steps.length > 2000 then
        some (ps.head!,s!"symbolic path budget exceeded, {paths} prefixes + {steps.length} candidates (limit 2000)")
      else next.findSome? fun p => p.excess.map fun (name,size) =>
        (p,s!"symbolic expression budget exceeded, {name} has {size} nodes (limit {expressionLimit})")
    if let some (p,reason) := overflow then
      let atLine := ((m.annotations.find? (fun n => n.kind == "cover" && pendingNames.contains (n.word 1))).map Node.line).getD
        ((m.annotations.head?.map Node.line).getD 1)
      let recent := p.events.drop (p.events.length - 12)
      let label := if recent.length < p.events.length then "last 12 events" else "prefix"
      throw s!"inconclusive: line {atLine}: {reason} at depth {p.events.length}\n  {label} {recent}"
    let targets := probes m searchPolicy ps
    let checks := ps.flatMap (safety m searchPolicy)
    let queries := (steps ++ targets ++ checks).toArray
    let results ← ask queries
    if results.size != queries.size then throw "incomplete path answers"
    for f in results, i in [:results.size] do
      if i ≥ steps.length + targets.length && f.sat then
        let some p := ps.find? (fun p => (safety m searchPolicy p).contains f.query)
          | throw f.describe
        throw (f.describe ++ detail p f.values)
      evidence := evidence.push {f with query := {f.query with witness := f.sat}}
    let bits := results.toList.map Finding.sat
    let b : Round := ⟨bits.take steps.length,(bits.drop steps.length).take targets.length⟩
    rounds := rounds.push b
    let hits := winners m searchPolicy ps b
    pendingNames := pendingNames.filter (!hits.contains ·)
    incoming := (results.extract 0 steps.length).filter Finding.sat
    ps := frontier m searchPolicy ps b
  if pol.edits && (!pendingNames.isEmpty || !need.isEmpty) then
    throw "inconclusive: missing witness without undo or journal adjustments"
  for n in pendingNames do throw s!"unreachable cover {n}"
  for t in need do throw s!"unreachable progress source {t}"
  return (paths, evidence, ⟨fallback,rounds.toList⟩)

-- Repeated Z3 startup dominates a concrete queue or counter. The
-- certificate still has to discharge every query, including these.
def solveHistory (qs : Array Query) : IO (Array Finding) := do
  if qs.all (fun q => ground q.formula) then
    return qs.map fun q => ⟨q,q.formula.holds [],[]⟩
  solve qs

def checkPaths (m : Program) (xs : List Exchange)
    (detail : Path → Assignment → String := fun _ _ => "") (ask : Ask := solveHistory) : IO (Nat × Array Finding) := do
  let pol ← IO.ofExcept (historyPolicy m xs)
  let action : ExceptT String IO _ := explorePaths (fun qs => liftM (ask qs)) m pol detail
  let (n,fs,_) ← IO.ofExcept (← action.run)
  return (n,fs)

def replayPaths (m : Program) (xs : List Exchange) (answers : List Bool) :
    Check (Policy × Transcript) := do
  let pol ← historyPolicy m xs
  let ask : Array Query → StateT (List Bool) Check (Array Finding) := fun qs => do
    let bits ← get
    if bits.length < qs.size then throw "incomplete path evidence"
    set (bits.drop qs.size)
    return (qs.zipWith (fun q b => Finding.mk q b []) bits.toArray)
  let ((_,_,transcript),rest) ← (explorePaths ask m pol).run answers
  unless rest.isEmpty do throw "unexpected extra path evidence"
  return (pol,transcript)

end Fox
