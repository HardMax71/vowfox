import Fox.CLI.LiveReview
import Fox.CLI.Conversion
import Fox.Migration.Partition
import Fox.Migration.Branches
import Fox.Migration

namespace Fox.CLI.LiveLayout
open Lean (toJson Json)
open Recorded Fox.Migration Fox.Migration.Cohort Fox.Migration.Review Fox.Equivalence
open FrameMap

structure Stored where
  frame : Ordinary.State
  keys : Keys
  age : Nat
  deriving DecidableEq

def read (p : DecisionPolicy) (saved : Json) : Check Stored := do
  LiveReview.required saved ["state","fields","ageMs","stack"]
  let (s,k) ← decodeFrame p saved
  return ⟨s,k,← readAs saved "ageMs"⟩

def move (f : Map) (s : Stored) : Stored := {s with frame := Simulation.frame f s.frame}

private def encode (p : DecisionPolicy) (s : Stored) : Check Json := do
  let emit := recordOf p.program p.types s.keys p.program.states "state"
  let current ← emit s.frame.current
  let stack ← s.frame.stack.mapM emit
  return (current.setObjVal! "stack" (toJson stack)).setObjVal! "ageMs" (toJson s.age)

def issue (p : DecisionPolicy) (f : Map) (_ : String) (row : Row Stored) :
    Check Reissue.Snapshot := do
  let value := move f row.root
  let saved ← encode p value
  unless (← read p saved) = value do throw "The mapped frame changed on reload."
  return ⟨row.revision,saved⟩

theorem reload {p f id row item} (ok : issue p f id row = .ok item) :
    item.revision = row.revision ∧ read p item.saved = .ok (move f row.root) := by
  unfold issue at ok
  cases h : encode p (move f row.root) with
  | error => simp [h,Bind.bind,Except.bind] at ok
  | ok raw =>
    cases e : read p raw with
    | error => simp [h,e,Bind.bind,Except.bind] at ok
    | ok x =>
      by_cases same : x = move f row.root <;>
        simp [h,e,same,Bind.bind,Except.bind,Pure.pure,Except.pure] at ok
      cases ok
      exact ⟨rfl,same ▸ e⟩

theorem complete {K : Type} {r : Roster K} {name : K → String}
    {prior current : Rows.Batch (Row Stored)} {old target : Edition}
    {a : Ordinary.Model} {b : DecisionPolicy} {f : Map} {allowed : Ordinary.Event → Prop}
    {checks : List (Evidence (fun s : Stored => Safe a b.machine f allowed s.frame))}
    {out : Live K (Row Stored)} {rows : Table Reissue.Snapshot}
    (approvedAll : Rows.install r name prior current (proposal old target checks) = .installed out)
    (made : Reissue.traverse (issue b f) current.rows = .ok rows) :
    (rows.map Prod.fst).Perm (r.keys.map name) ∧
    ∀ k, ∃ item, rows.lookup (name k) = some item ∧
      item.revision = (out.records k).revision ∧
      read b item.saved = .ok (move f (out.records k).root) ∧
      Safe a b.machine f allowed (out.records k).root.frame := by
  have matched := (approved approvedAll).2.1
  obtain ⟨keys,get⟩ := Reissue.traversed made
  refine ⟨keys ▸ matched.2.1,?_⟩
  intro k
  obtain ⟨item,here,issued⟩ := get _ _ (matched.2.2.2 k)
  exact ⟨item,here,(reload issued).1,(reload issued).2,(approved approvedAll).2.2.2.2 k⟩

private def assess (a b : DecisionPolicy) (f : Map) (ids : List String) (target : Edition)
    (prior current : Rows.Batch (Row Stored)) (allowed : Ordinary.Event → Prop)
    (inspect : LiveReview.Inspect (fun s : Stored => Safe a.machine b.machine f allowed s.frame)) :
    Check Result :=
  LiveReview.gate ids target prior current inspect fun _ => do
    let issued ← Reissue.traverse (issue b f) current.rows
    return LiveReview.replacementRows target.number issued

-- Search uses representative ages. Replay from the supplied age, which
-- may already be past one of those representatives. Never report a
-- hypothetical earlier delivery as a breach at the cut.
private def comparePath (a b : DecisionPolicy) (f : Map) (row : Row Stored)
    (inputs : List Diff.Execution.Input) : Check (Json ⊕ Option Nat) := do
  let root := row.root
  let start := root.frame.current
  let leftDelay := a.machine.delay start
  let rightDelay := b.machine.delay (f start)
  if leftDelay != rightDelay then
    return .inl <| Json.mkObj [("steps",.arr #[]),("difference",toJson "deadline"),
      ("beforeMs",toJson leftDelay),("afterMs",toJson rightDelay)]
  let pair : Diff.Execution.Pair := ⟨.ordinary a,.ordinary b,0⟩
  let mut pos : Diff.Execution.Position := (⟨← Json.parse row.wire,#[],.null⟩,
    ⟨← encode b (move f root),#[],.null⟩)
  let mut steps := #[]
  for x in inputs do
    let left := pos.1.request x
    let right := pos.2.request x
    let (before,l) ← decideTurn a false left
    let (after,r) ← decideTurn b false right
    let wire : Diff.Execution.Row := ⟨x,left,right,.ok before,.ok after⟩
    let same := Decidable.decide (project f (Ordinary.observe l) = Ordinary.observe r)
    let timed := a.machine.delay l.frame.current == b.machine.delay r.frame.current
    let reason := if !same then "mapped turn" else if !timed then "deadline" else "none"
    steps := steps.push ((Diff.Execution.stepJson pair wire).setObjVal! "difference" (toJson reason))
    if !same || !timed then
      return .inl <| Json.mkObj [("steps",.arr steps),("difference",toJson reason)]
    let some advanced := Diff.Execution.advance pos wire | throw "Cannot advance replay."
    pos := advanced
  return .inr pos.1.pending.getNat?.toOption

private def replay (a b : DecisionPolicy) (f : Map) (row : Row Stored)
    (inputs : List Diff.Execution.Input) : Check Json := do
  let .inl witness ← comparePath a b f row inputs | throw "No breach on replay."
  return witness

private inductive Recovery where
  | rename
  | finite (plan : Conversion.Plan)
  | symbolic (inverse : Map)
  | guarded (old target : Program) (rules : Guarded.Rules) (proof : Guarded.check old target rules)

private def Recovery.summary (recovery : Recovery) (f : Map) (states : List Ordinary.State) :
    Option (List (String × Json)) := do
  let all := fun (ok : Record → Bool) => states.all fun s => (s.current :: s.stack).all ok
  match recovery with
  | .rename => return [("method",toJson "layout closure")]
  | .finite p =>
    guard (all fun r => p.domain.any fun old => Decidable.decide (old = r))
    return [("method",toJson "reversible conversion"),("records",toJson p.domain.length)]
  | .guarded m _ rules _ =>
    let g := Coordinates.apply (Guarded.inverse m rules)
    guard (all fun r => Decidable.decide (Migration.Conversion.select rules r = [f r] ∧ g (f r) = r))
    return [("method",toJson "layout closure"),("recovery",toJson "guarded"),
      ("clauses",toJson rules.length)]
  | .symbolic g =>
    guard (all fun r => Decidable.decide (g (f r) = r))
    return [("method",toJson "layout closure"),("recovery",toJson "symbolic")]

private def compareFrames (a b : DecisionPolicy) (f : Map) (ids : List String) (target : Edition)
    (prior current : Rows.Batch (Row Stored)) (recovery : Recovery := .rename)
    (front : Frontier a.machine b.machine f := .empty) : Check Result := do
  let .ok es := Diff.Exact.alphabet a.program |
    return LiveReview.held "The layout needs a finite public input alphabet." true
  assess a b f ids target prior current (· ∈ es) fun id row => Id.run do
    match explore ((FrameMap.graph a.machine b.machine f es front).rooted row.root.frame) with
    | .checked states edges h =>
      let some method := recovery.summary f states |
        return .inl (LiveReview.held "A reachable frame is outside the conversion domain." true)
      let covered := states.countP front.covers
      let extra := if covered == 0 then [] else [("symbolicRoots",toJson covered)]
      let report := Json.mkObj (method ++ extra ++
        [("states",toJson states.length),("transitions",toJson edges)])
      return .inr ⟨report,FrameMap.checkedPrefix h⟩
    | .unresolved why => return .inl (LiveReview.held why true)
    | .mismatch path .. =>
      let pending := LiveReview.held "The mapped turns do not close at this saved case." true
      let some inputs := Diff.Exact.ordinaryWord a path row.root.frame row.root.age | return .inl pending
      let .ok witness := replay a b f row inputs | return .inl pending
      return .inl (LiveReview.held "Future turns differ after conversion." false
        (Json.mkObj [("rootCaseId",toJson id),("witness",witness)]))

-- A wide, recoverable conversion can fail the step comparison. Try
-- concrete inputs at the supplied age, on the boundary and just after.
-- No return value of this function can authorise a replacement.
private def explainWide (a b : DecisionPolicy) (f : Map) (current : Rows.Batch (Row Stored)) :
    Result := Id.run do
  let alphabet := Diff.Execution.events (.ordinary a) ++ Diff.Execution.events (.ordinary b)
  let mut tried := 0
  let mut follow := #[]
  for (id,row) in current.rows do
    let age := row.root.age
    let root := row.root.frame.current
    -- A boundary such as available = 3751 need not occur as a literal in
    -- either policy. Try both coordinate systems before generic inputs.
    let near := Diff.Execution.savedEvents a root ++ Diff.Execution.savedEvents b (f root)
    let events := ((toJson "wake" :: toJson "undo" :: near) ++ alphabet).take 512
    let more := (a.machine.delay root).toList.flatMap fun d => [d-age,d+1-age]
    for wait in (0 :: more).eraseDups do
      for event in events.eraseDups do
        if tried ≥ 512 then break
        tried := tried+1
        let x : Diff.Execution.Input := ⟨0,wait,event⟩
        match comparePath a b f row [x] with
        | .ok (.inl witness) =>
          return LiveReview.held "Future turns differ after conversion." false
            (Json.mkObj [("rootCaseId",toJson id),("witness",witness)])
        | .ok (.inr (some due)) => follow := follow.push (id,row,x,due)
        | _ => pure ()
    if tried ≥ 512 then break
  -- A filing can agree immediately but address the reminder to the
  -- wrong review round. Rebuild both calls from the original saved age.
  for (id,row,x,due) in follow do
    if tried ≥ 512 then break
    tried := tried+1
    if let .ok witness := replay a b f row [x,⟨0,due,toJson "wake"⟩] then
      return LiveReview.held "Future turns differ after conversion." false
        (Json.mkObj [("rootCaseId",toJson id),("witness",witness)])
  return LiveReview.held "Records round-trip but future agreement is unresolved." true
    (Json.mkObj [("attempts",toJson tried)])

private def symbolic (left right : DecisionPolicy) (ids : List String) (target : Edition)
    (prior current : Rows.Batch (Row Stored)) (rows : Representation.Rows) :
    Option (Check Result) := do
  let a := {left with machine := left.program.runtime}
  let b := {right with machine := right.program.runtime}
  if ok : Representation.check a.program b.program rows then
    let summary := Json.mkObj [("method",toJson "symbolic layout"),
      ("templates",toJson rows.length),("routes",toJson a.program.routes.length)]
    let f := Coordinates.apply (Representation.forward rows)
    let law := Representation.agrees ok
    return assess a b f ids target prior current (fun _ => True) fun _ row =>
      .inr ⟨summary,structural law row.root.frame⟩
  if Representation.exact a.program b.program rows then
    let f := Coordinates.apply (Representation.forward rows)
    -- Retain the union of every current and undo stage. Check both
    -- policies for closure before ignoring any difference beyond it.
    let stages := LiveStages.discover a.program (current.rows.map fun r => r.2.root.frame)
    if ok : LiveStages.verify a.program b.program rows stages then
      return assess a b f ids target prior current (fun _ => True) fun _ row =>
        if root : LiveStages.acceptsRoot rows stages row.root.frame then
          let summary := Json.mkObj [("method",toJson "symbolic live stages"),
            ("stages",toJson stages),("templates",toJson rows.length)]
          .inr ⟨summary,LiveStages.safe ok root⟩
        else .inl (LiveReview.held "A saved frame lies outside the checked stages." true)
    -- Cases within the same stage may have different remaining rights.
    if (Diff.Exact.alphabet a.program).isOk then
      let g := Coordinates.apply (Representation.backward a.program rows)
      return compareFrames a b f ids target prior current (.symbolic g)
    return assess a b f ids target prior current (fun _ => True) fun _ _ =>
      .inl (explainWide a b f current)
  none

-- When one old stage can split during a continuation, compare the
-- target routes through the inverse. Each target commit must come back
-- through the declared forward map and preserve the clock reset test.
private def branches (a b : DecisionPolicy) (rules : Guarded.Rules)
    (_recovery : Guarded.check a.program b.program rules)
    (ids : List String) (target : Edition) (prior current : Rows.Batch (Row Stored)) :
    Check (Option Result) := do
  let f := Guarded.forward rules
  let roots := current.rows.map fun r => Simulation.frame f r.2.root.frame
  let tags := LiveStages.discover b.program roots
  if valid : Branches.check a.program b.program rules tags then
    let report := Json.mkObj [("method",toJson "symbolic branches"),
      ("recovery",toJson "guarded"),("stages",toJson tags)]
    return some (← assess {a with machine := a.program.runtime} {b with machine := b.program.runtime}
      f ids target prior current (fun _ => True) fun _ row =>
        if ok : Branches.acceptsRoot a.program rules tags row.root.frame then
          .inr ⟨report,Branches.safe valid ok⟩
        else .inl (explainWide a b f current))
  return none

private def evaluate (left right : Report) (raw : Json) (source : String) : Check Result := do
  LiveReview.required raw ["roster","targetEdition","reviewed","current"]
  let ids ← readAs raw "roster"
  let a := { (← prepareDecision left) with machine := left.program.runtime }
  let b := { (← prepareDecision right) with machine := right.program.runtime }
  unless (← left.snapshot.resolve).2 == (← right.snapshot.resolve).2 do
    throw "Migration changes nominal type origins."
  let mapping ← Parser.parse source
  let key := fun (s : Snapshot) => toString (hash (s.source,s.libraries))
  let load := fun data => LiveReview.batch a.program.name (key left.snapshot) ids data fun row => do
    let saved ← row.getObjVal? "saved"
    return (saved.compress,← read a saved)
  let prior ← load (← raw.getObjVal? "reviewed")
  let current ← load (← raw.getObjVal? "current")
  let target : Edition := ⟨b.program.name,← readAs raw "targetEdition",key right.snapshot⟩
  if mapping.has "conversion" then
    Conversion.compatible a b mapping prior.edition.number target.number
    if let .error why := Conversion.supported a b then return LiveReview.held why true
    let rules ← Conversion.parse a.program b.program mapping
    if let some rows := Conversion.templates a.program rules then
      if let some result := symbolic a b ids target prior current rows then return ← result
    let schemas := a.program.states.map fun (_,fs) => Ordinary.schema a.program fs
    if let .error why := Diff.Exact.checkAlphabet schemas then
      if let some rows := Conversion.common a.program rules then
        if let some result := symbolic a b ids target prior current rows then
          let r ← result
          return {r with details := r.details.setObjVal! "guardedTemplate" (toJson true)}
      if ok : Guarded.check a.program b.program rules then
        let f := Guarded.forward rules
        let image := Partition.image a.program rules
        let a := {a with machine := a.program.runtime}
        let b := {b with machine := b.program.runtime}
        let result ← assess a b image ids target prior current (fun _ => True) fun _ row =>
          let p := Partition.propose a.program rules row.root.frame
          if valid : Partition.verify a.program b.program rules p &&
              Partition.acceptsRoot a.program rules p row.root.frame then
            let summary := Json.mkObj [("method",toJson "symbolic partition"),
              ("recovery",toJson "guarded"),("stages",toJson (p.map Prod.fst))]
            .inr ⟨summary,Partition.safe (Bool.and_eq_true_iff.mp valid).1
              (Bool.and_eq_true_iff.mp valid).2⟩
          else .inl (LiveReview.held "No closed partition for this frame." true)
        if result.code != 3 then return result
        if (Diff.Exact.alphabet a.program).isOk then
          let finite ← compareFrames a b image ids target prior current
            (.guarded a.program b.program rules ok) (Partition.frontier a.program b.program rules)
          if finite.code != 3 then return finite
          return (← branches a b rules ok ids target prior current).getD finite
        if let some result ← branches a b rules ok ids target prior current then return result
        return ← assess a b f ids target prior current (fun _ => True) fun _ _ =>
          .inl (explainWide a b f current)
      if let some issue := Conversion.refute a b rules then
        return LiveReview.held issue
      return LiveReview.held ("No symbolic conversion proof. Private records: " ++ why) true
    let plan ← Conversion.compile a b rules
    if let .error _ := Diff.Exact.alphabet a.program then
      if ok : Guarded.check a.program b.program rules then
        if let some result ← branches a b rules ok ids target prior current then return result
        return ← assess a b (Guarded.forward rules) ids target prior current (fun _ => True)
          fun _ _ => .inl (explainWide a b (Guarded.forward rules) current)
    return ← compareFrames a b (Migration.Conversion.forward plan.rows) ids target prior current (.finite plan)
  let layout ← Migration.plan a.root mapping b.root
  let rename := tags layout.states
  if layout.fields.all (fun (_,fs) => fs.all fun (u,v) => u == v) &&
      layout.states.all (fun (u,v) => rename u == v) then
    if ok : RouteMap.Compatible rename left.program right.program then
      let f := RouteMap.retag rename
      let law := RouteMap.agrees (injective layout.states) ok
      let summary := Json.mkObj [("method",toJson "state rename")]
      return ← assess a b f ids target prior current (fun _ => True) fun _ row =>
        .inr ⟨summary,structural law row.root.frame⟩
  let rows := a.program.states.map fun (k,fs) => (k,layout.record (Coordinates.source k fs))
  if let some result := symbolic a b ids target prior current rows then return ← result
  compareFrames a b layout.record ids target prior current

def run (before after : LiveReview.Input) (raw : Json) (mapping : String) : Result :=
  let r := match before,after with
    | .inl a,.inl b => match evaluate a b raw mapping with
      | .ok result => result
      | .error msg => LiveReview.held msg
    | _,_ => LiveReview.held "Live layout changes require ordinary processes." true
  {r with details := r.details.mergeObj (Json.mkObj [("scope",toJson "supplied live population"),
    ("installed",toJson false),("certified",toJson false),("contractsCompared",toJson false)])}

end Fox.CLI.LiveLayout
