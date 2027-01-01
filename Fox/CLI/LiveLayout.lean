import Fox.CLI.LiveFrames
import Fox.CLI.Counterexample
import Fox.CLI.LiveTrace
import Fox.CLI.Conversion
import Fox.Migration.Branches
import Fox.Migration

namespace Fox.CLI.LiveLayout
open Lean (toJson Json)
open Recorded Fox.Migration Fox.Migration.Cohort Fox.Migration.Review Fox.Equivalence
open FrameMap

open LiveReview (Offer Verdict Stop)

inductive Recovery (m n : Program) (f : Map) : Option Guarded.Rules → Type where
  | rename : Recovery m n f none
  | symbolic (inverse : Map) : Recovery m n f none
  | conversion (rules : Guarded.Rules) (method : Decoded.Method m n rules f) :
      Recovery m n f (some rules)

def Recovery.acceptsRoot {m n f rules} : Recovery m n f rules → Ordinary.State → Bool
  | .conversion _ method => method.acceptsRoot
  | _ => fun _ => true

def runtime (p : DecisionPolicy) : DecisionPolicy := {p with machine := p.program.runtime}

def reissue (b : DecisionPolicy) (f : Map) (target : Edition) (current : Rows.Batch (Row Stored))
    (_ : Unit) : Check Json := do
  let issued ← Reissue.traverse (issue (runtime b) f) current.rows
  return LiveReview.replacementRows target.number issued

-- The proof may cover every event or the full enumerated alphabet.
-- A successful inspection cannot weaken this to an arbitrary subset.
inductive Inputs (m : Program) where
  | all
  | finite (events : List Ordinary.Event) (checked : Diff.Exact.alphabet m = .ok events)

def Inputs.allows {m} : Inputs m → Ordinary.Event → Prop
  | .all => fun _ => True
  | .finite events _ => (· ∈ events)

-- A conversion cannot fall back to the weaker premises for a rename.
-- Every alternative must use the same supplied rules and both batches.
def Ready (a b : DecisionPolicy) (ids : List String) (target : Edition)
    (prior current : Rows.Batch (Row Stored)) (rules : Option Guarded.Rules) (o : Offer) : Prop :=
  ∃ (f : Map) (recovery : Recovery a.program b.program f rules) (inputs : Inputs a.program)
    (inspect : LiveReview.Inspect (fun s : Stored =>
      Safe a.program.runtime b.program.runtime f inputs.allows s.frame ∧ recovery.acceptsRoot s.frame)),
    Verdict.Produced (LiveReview.gate ids target prior current inspect (reissue b f target current)) o

private def templates {m n rows} (rules : Option Guarded.Rules)
    (ok : Representation.exact m n rows) :
    Recovery m n (Coordinates.apply (Representation.forward rows)) rules :=
  match rules with
  | none => .symbolic (Coordinates.apply (Representation.backward m rows))
  | some rs => .conversion rs (.template rows ok)

private def assess (a b : DecisionPolicy) (f : Map) (ids : List String) (target : Edition)
    (prior current : Rows.Batch (Row Stored)) {rules} (recovery : Recovery a.program b.program f rules)
    (inputs : Inputs a.program)
    (inspect : LiveReview.Inspect (fun s : Stored => Safe a.program.runtime b.program.runtime f inputs.allows s.frame)) :
    Check (Verdict (Ready a b ids target prior current rules)) := do
  let checked : LiveReview.Inspect (fun s : Stored =>
      Safe a.program.runtime b.program.runtime f inputs.allows s.frame ∧ recovery.acceptsRoot s.frame) :=
    fun id row => match inspect id row with
    | .inl stop => .inl stop
    | .inr proof =>
      if ok : recovery.acceptsRoot row.root.frame then .inr ⟨proof.val,proof.property,ok⟩
      else .inl (LiveReview.held s!"Case {id} has an unverified current or undo conversion." true)
  Verdict.trace (LiveReview.gate ids target prior current checked (reissue b f target current))
    fun _ h => ⟨f,recovery,inputs,checked,h⟩

private abbrev Gap := Option ClockWindow.Range

private def start (b : DecisionPolicy) (f : Map) (row : Row Stored) :
    Check Diff.Execution.Position := do
  return (⟨← Json.parse row.wire,#[],.null⟩,⟨← encode b (move f row.root),#[],.null⟩)

-- The same replay checks direct samples, finite paths and solver proposals.
-- The first request comes from the actual saved row on each side.
private def comparePath (gap : Gap) (a b : DecisionPolicy) (f : Map) (row : Row Stored)
    (inputs : List Diff.Execution.Input) : Check (Json ⊕ Option Nat) := do
  if let some r := gap then
    unless Timing.allowed r (inputs.map (·.delay)) do throw "Call gap outside the supplied range."
  let root := row.root
  match ← LiveTrace.replay a b f root.frame root.age (← start b f row) inputs with
  | .pending wake => return .inr wake
  | .found _ rows why _ => return .inl (LiveTrace.report a b f root.frame rows why)

-- Timing constrains a diagnostic path only. Neither the preservation
-- proofs nor the population gate depend on this input.
private def scheduled (gap : Gap) (a b : DecisionPolicy) (f : Map) (row : Row Stored)
    (path : Distinguish.Word) : Except Timing.Failure Json := do
  let s := row.root
  let some r := gap | do
    let some inputs := Diff.Exact.ordinaryWord a path s.frame s.age | throw .replay
    let .ok (.inl witness) := comparePath none a b f row inputs | throw .replay
    return witness
  if path.length > Accelerate.maxCalls then throw .unknown
  LiveTrace.schedule a b f s.frame s.age r path fun _ => start b f row

private def Recovery.summary {m n f rs} (recovery : Recovery m n f rs) (states : List Ordinary.State) :
    Option (List (String × Json)) := do
  let all := fun (ok : Record → Bool) => states.all fun s => (s.current :: s.stack).all ok
  let symbolic := fun (g : Map) => do
    guard (all fun r => Decidable.decide (g (f r) = r))
    return [("method",toJson "layout closure"),("recovery",toJson "symbolic")]
  match rs,recovery with
  | _,.rename => return [("method",toJson "layout closure")]
  | _,.symbolic g => symbolic g
  | _,.conversion rules method =>
    match f,method with
    | _,.finite domain _ _ =>
      guard (states.all method.acceptsRoot)
      return [("method",toJson "reversible conversion"),("records",toJson domain.length)]
    | _,.template .. => symbolic method.back
    | _,.guarded _ | _,.partition _ =>
      guard (all fun r => Decidable.decide
        (Migration.Conversion.select rules r = [f r] ∧ method.back (f r) = r))
      return [("method",toJson "layout closure"),("recovery",toJson "guarded"),
        ("clauses",toJson rules.length)]

private def compareFrames (gap : Gap) (a b : DecisionPolicy) (f : Map) (ids : List String) (target : Edition)
    (prior current : Rows.Batch (Row Stored)) {rules} (recovery : Recovery a.program b.program f rules)
    (front : Frontier a.program.runtime b.program.runtime f := .empty) :
    Check (Verdict (Ready a b ids target prior current rules)) := do
  let .ok ⟨es,checked⟩ := LiveReview.observed (Diff.Exact.alphabet a.program) |
    return LiveReview.held "The layout needs a finite public input alphabet." true
  assess a b f ids target prior current recovery (.finite es checked) fun id row => Id.run do
    match explore ((FrameMap.graph a.program.runtime b.program.runtime f es front).rooted row.root.frame) with
    | .checked states edges h =>
      let some method := recovery.summary states |
        return .inl (LiveReview.held "A reachable frame is outside the conversion domain." true)
      let covered := states.countP front.covers
      let extra := if covered == 0 then [] else [("symbolicRoots",toJson covered)]
      let report := Json.mkObj (method ++ extra ++
        [("states",toJson states.length),("transitions",toJson edges)])
      return .inr ⟨report,FrameMap.checkedPrefix h⟩
    | .unresolved why => return .inl (LiveReview.held why true)
    | .mismatch path .. =>
      let pending := LiveReview.held "The mapped turns do not close at this saved case." true
      let witness ← match scheduled gap a b f row path with
        | .ok witness => pure witness
        | .error .noSchedule => return .inl (LiveReview.held
            "No schedule preserves the proposed expiry choices and positive ages within the supplied call gaps." true)
        | .error _ => return .inl pending
      return .inl (LiveReview.held "Future turns differ after conversion." false
        (Json.mkObj [("rootCaseId",toJson id),("witness",witness)]))

private def difference (id : String) (witness : Json) (extra := Json.mkObj []) :=
  LiveReview.held "Future turns differ after conversion." false
    (extra.mergeObj (Json.mkObj [("rootCaseId",toJson id),("witness",witness)]))

-- The population gate checks every ID. Only the diagnostic search
-- shares work, and only for identical frames, keys and ages.
private def representatives (batch : Rows.Batch (Row Stored)) : Table (Row Stored) := Id.run do
  let mut seen := []
  let mut out := #[]
  for entry in batch.rows do
    if entry.2.root ∈ seen then continue
    seen := entry.2.root :: seen
    out := out.push entry
    if out.size ≥ Diff.Execution.maxNodes then break
  return out.toList

private def samples (a b : DecisionPolicy) (f : Map) (current : Table (Row Stored)) :
    Array (String × Row Stored × List Diff.Execution.Input) := Id.run do
  let alphabet := Diff.Execution.events (.ordinary a) ++ Diff.Execution.events (.ordinary b)
  let mut out := #[]
  for (id,row) in current do
    let age := row.root.age
    let root := row.root.frame.current
    let near := Diff.Execution.savedEvents a root ++ Diff.Execution.savedEvents b (f root)
    let events := ((toJson "wake" :: toJson "undo" :: near) ++ alphabet).take payloadLimit
    let more := (a.machine.delay root).toList.flatMap fun d => [d-age,d+1-age]
    for wait in (0 :: more).eraseDups do
      for event in events.eraseDups do
        out := out.push (id,row,[⟨0,wait,event⟩])
        if out.size ≥ payloadLimit then return out
  return out

private def synthesise (gap : Gap) (a b : DecisionPolicy) (c : Preimage.Change)
    (current : Table (Row Stored)) (remaining : Nat) : IO Counterexample.Search := do
  let roots := current.toArray.map fun (id,row) =>
    let s := row.root
    Paths.Node.mk id s.frame (Simulation.frame c.move s.frame) s.age [] .yes
  Counterexample.search a.program b.program c roots remaining (gap := gap.elim 0 (·.low)) fun id word => do
    let some row := current.lookup id | throw .replay
    let s := row.root
    if gap.isNone && !Distinguish.separates a.machine b.machine c.move s.frame s.age word then
      throw .replay
    scheduled gap a b c.move row word

-- Try inexpensive concrete calls and their pending wakes first. Give
-- symbolic replay a turn even when a wide port fills the entire queue.
private def explainWide (gap : Gap) (a b : DecisionPolicy) (c : Preimage.Change)
    (batch : Rows.Batch (Row Stored)) : IO Stop := do
  let current := representatives batch
  let mut queue := samples a b c.move current
  let mut i := 0
  let mut tried := 0
  let mut stats := Json.mkObj []
  for limit in [payloadLimit / 2, payloadLimit] do
    while i < queue.size && tried < limit do
      let some (id,row,inputs) := queue[i]? | break
      i := i+1
      tried := tried+1
      match comparePath gap a b c.move row inputs with
      | .ok (.inl witness) => return difference id witness
      | .ok (.inr (some due)) =>
        if inputs.length == 1 && queue.size < payloadLimit then
          let wait := gap.elim due fun g => max g.low due
          if gap.all (wait ≤ ·.high) then
            queue := queue.push (id,row,inputs ++ [⟨0,wait,toJson "wake"⟩])
      | _ => pure ()
    if limit < payloadLimit then
      let result ← synthesise gap a b c current (payloadLimit-tried)
      tried := tried + result.attempts
      stats := Json.mkObj [("search",result.summary.setObjVal! "roots" (toJson current.length))]
      if let some (id,witness) := result.found then
        return difference id witness (stats.setObjVal! "attempts" (toJson tried))
  return LiveReview.held "Records round-trip but future agreement is unresolved." true
    (stats.setObjVal! "attempts" (toJson tried))

-- Enforce the roster, edition and freshness gate before any search.
-- No outcome of the search supplies evidence for installation.
private def investigate (gap : Gap) (a b : DecisionPolicy) (c : Preimage.Change) (ids : List String)
    (target : Edition) (prior current : Rows.Batch (Row Stored)) : ExceptT String IO Stop := do
  let stop : LiveReview.Inspect (fun _ : Stored => False) :=
    fun _ _ => .inl (LiveReview.held "No continuation proof." true)
  let result ← LiveReview.gate ids target prior current stop fun _ =>
    throw "Search cannot authorise a replacement."
  let .inl why := result.decision | throw "Search cannot authorise a replacement."
  if !why.pending then return why
  liftM (explainWide gap a b c current)

private def symbolic (gap : Gap) (left right : DecisionPolicy) (ids : List String) (target : Edition)
    (prior current : Rows.Batch (Row Stored)) (rows : Representation.Rows)
    (rules : Option Guarded.Rules) :
    Option (ExceptT String IO (Verdict (Ready left right ids target prior current rules))) := do
  let a := runtime left
  let b := runtime right
  if ok : Representation.check a.program b.program rows then
    let summary := Json.mkObj [("method",toJson "symbolic layout"),
      ("templates",toJson rows.length),("routes",toJson a.program.routes.length)]
    let f := Coordinates.apply (Representation.forward rows)
    let law := Representation.agrees ok
    let recovery := templates rules (Bool.and_eq_true_iff.mp ok).1
    return liftExcept <| assess a b f ids target prior current recovery .all fun _ row =>
      .inr ⟨summary,structural law row.root.frame⟩
  if exact : Representation.exact a.program b.program rows then
    let recovery := templates rules exact
    let f := Coordinates.apply (Representation.forward rows)
    -- Retain the union of every current and undo stage. Check both
    -- policies for closure before ignoring any difference beyond it.
    let stages := LiveStages.discover a.program (current.rows.map fun r => r.2.root.frame)
    if ok : LiveStages.verify a.program b.program rows stages then
      return liftExcept <| assess a b f ids target prior current recovery .all fun _ row =>
        if root : LiveStages.acceptsRoot rows stages row.root.frame then
          let summary := Json.mkObj [("method",toJson "symbolic live stages"),
            ("stages",toJson stages),("templates",toJson rows.length)]
          .inr ⟨summary,LiveStages.safe ok root⟩
        else .inl (LiveReview.held "A saved frame lies outside the checked stages." true)
    -- Cases within the same stage may have different remaining rights.
    if (Diff.Exact.alphabet a.program).isOk then
      return liftExcept <| compareFrames gap a b f ids target prior current recovery
    return do return .stop (← investigate gap a b (.templates (Representation.forward rows)) ids target prior current)
  none

-- When one old stage can split during a continuation, compare the
-- target routes through the inverse. Each target commit must come back
-- through the declared forward map and preserve the clock reset test.
private def branches (gap : Gap) (a b : DecisionPolicy) (rules : Guarded.Rules)
    (recovery : Guarded.check a.program b.program rules)
    (ids : List String) (target : Edition) (prior current : Rows.Batch (Row Stored)) :
    ExceptT String IO (Option (Verdict (Ready a b ids target prior current (some rules)))) := do
  let f := Guarded.forward rules
  let roots := current.rows.map fun r => Simulation.frame f r.2.root.frame
  let tags := LiveStages.discover b.program roots
  if valid : Branches.check a.program b.program rules tags then
    let report := Json.mkObj [("method",toJson "symbolic branches"),
      ("recovery",toJson "guarded"),("stages",toJson tags)]
    let result ← liftExcept <| assess a b
      f ids target prior current (.conversion rules (.guarded recovery)) .all fun _ row =>
        if ok : Branches.acceptsRoot a.program rules tags row.root.frame then
          .inr ⟨report,Branches.safe valid ok⟩
        else .inl (LiveReview.held "A saved frame fails the branch check." true)
    if result.code == 3 then return some (.stop (← explainWide gap a b (.guarded rules) current))
    return some result
  return none

private def convert (gap : Gap) (a b : DecisionPolicy) (ids : List String) (target : Edition)
    (prior current : Rows.Batch (Row Stored)) (rules : Guarded.Rules) :
    ExceptT String IO (Verdict (Ready a b ids target prior current (some rules))) := do
  if let some rows := Conversion.templates a.program rules then
    if let some result := symbolic gap a b ids target prior current rows (some rules) then return ← result
  let schemas := a.program.states.map fun (_,fs) => Ordinary.schema a.program fs
  if let .error why := Diff.Exact.checkAlphabet schemas then
    if let some rows := Conversion.common a.program rules then
      if let some result := symbolic gap a b ids target prior current rows (some rules) then
        let r ← result
        return {r with guarded := true}
    if ok : Guarded.check a.program b.program rules then
      let image := Partition.image a.program rules
      let result ← assess a b image ids target prior current
          (.conversion rules (.partition ok)) .all fun _ row =>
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
        let finite ← compareFrames gap a b image ids target prior current
          (.conversion rules (.partition ok)) (Partition.frontier a.program b.program rules)
        if finite.code != 3 then return finite
        return (← branches gap a b rules ok ids target prior current).getD finite
      if let some result ← branches gap a b rules ok ids target prior current then return result
      return ← investigate gap a b (.guarded rules) ids target prior current
    if let some issue := Conversion.refute a b rules then
      return LiveReview.held issue
    return LiveReview.held ("No symbolic conversion proof. Private records: " ++ why) true
  let plan ← Conversion.compile a b rules
  if let .error _ := Diff.Exact.alphabet a.program then
    if ok : Guarded.check a.program b.program rules then
      if let some result ← branches gap a b rules ok ids target prior current then return result
      return ← investigate gap a b (.guarded rules) ids target prior current
  return ← compareFrames gap a b (Migration.Conversion.forward plan.rows) ids target prior current
    (.conversion rules (.finite plan.domain plan.rows plan.verified))

private def renameLayout (gap : Gap) (a b : DecisionPolicy) (ids : List String) (target : Edition)
    (prior current : Rows.Batch (Row Stored)) (mapping : Node) :
    ExceptT String IO (Verdict (Ready a b ids target prior current none)) := do
  let layout ← Migration.plan a.root mapping b.root
  let rename := tags layout.states
  if layout.fields.all (fun (_,fs) => fs.all fun (u,v) => u == v) &&
      layout.states.all (fun (u,v) => rename u == v) then
    if ok : RouteMap.Compatible rename a.program b.program then
      let f := RouteMap.retag rename
      let law := RouteMap.agrees (injective layout.states) ok
      let summary := Json.mkObj [("method",toJson "state rename")]
      return ← assess a b f ids target prior current .rename .all fun _ row =>
        .inr ⟨summary,structural law row.root.frame⟩
  let rows := a.program.states.map fun (k,fs) => (k,layout.record (Coordinates.source k fs))
  if let some result := symbolic gap a b ids target prior current rows none then return ← result
  liftExcept <| compareFrames gap a b layout.record ids target prior current .rename

def key (s : Snapshot) := toString (hash (s.source,s.libraries))

def Bound (a b : DecisionPolicy) (mapping : Node) : Option Guarded.Rules → Prop
  | none => mapping.has "conversion" = false
  | some rs => mapping.has "conversion" ∧ Conversion.parse a.program b.program mapping = .ok rs

def Authorized (left right : Report) (raw : Json) (source : String) (o : Offer) : Prop :=
  ∃ q x y mapping prior current rules,
    LiveReview.request raw = .ok q ∧ prepareDecision left = .ok x ∧ prepareDecision right = .ok y ∧
    Parser.parse source = .ok mapping ∧
    load (runtime x) (key left.snapshot) q.ids q.reviewed = .ok prior ∧
    load (runtime x) (key left.snapshot) q.ids q.current = .ok current ∧
    Bound x y mapping rules ∧ (runtime x).signature = (runtime y).signature ∧
    Ready (runtime x) (runtime y) q.ids ⟨y.program.name,q.target,key right.snapshot⟩ prior current rules o

private def evaluate (left right : Report) (raw : Json) (source : String) :
    ExceptT String IO (Verdict (Authorized left right raw source)) := do
  let obj ← raw.getObj?
  let gap ← if obj.contains "callGapMs" then some <$> millisecondRange raw "callGapMs" else pure none
  let names := ["roster","targetEdition","reviewed","current"]
  LiveReview.required raw (if gap.isSome then "callGapMs" :: names else names)
  let ⟨q,req⟩ ← LiveReview.observed (LiveReview.request raw)
  let ⟨x,old⟩ ← LiveReview.observed (prepareDecision left)
  let ⟨y,new⟩ ← LiveReview.observed (prepareDecision right)
  let a := runtime x
  let b := runtime y
  unless (← left.snapshot.resolve).2 == (← right.snapshot.resolve).2 do
    throw "Migration changes nominal type origins."
  let ⟨mapping,parsed⟩ ← LiveReview.observed (Parser.parse source)
  let ⟨prior,before⟩ ← LiveReview.observed (load a (key left.snapshot) q.ids q.reviewed)
  let ⟨current,now⟩ ← LiveReview.observed (load a (key left.snapshot) q.ids q.current)
  let target : Edition := ⟨b.program.name,q.target,key right.snapshot⟩
  let finish {rules} (bound : Bound x y mapping rules)
      (v : Verdict (Ready a b q.ids target prior current rules)) : Verdict (Authorized left right raw source) :=
    if same : a.signature = b.signature then
      let result := v.map (Q := Authorized left right raw source) fun _ ok =>
        ⟨q,x,y,mapping,prior,current,rules,req,old,new,parsed,before,now,bound,same,ok⟩
      {result with gap := gap.map rangeJson}
    else
      {decision := .inl (LiveReview.held "The public input formats differ."), gap := gap.map rangeJson}
  if explicit : mapping.has "conversion" then
    Conversion.compatible a b mapping prior.edition.number target.number
    if let .error why := Conversion.supported a b then
      return {decision := .inl (LiveReview.held why true), gap := gap.map rangeJson}
    let ⟨rules,bound⟩ ← LiveReview.observed (Conversion.parse a.program b.program mapping)
    return finish (rules := some rules) ⟨explicit,bound⟩ (← convert gap a b q.ids target prior current rules)
  else
    return finish (rules := none) (by simpa [Bound] using explicit)
      (← renameLayout gap a b q.ids target prior current mapping)

def Approved (before after : LiveReview.Input) (raw : Json) (mapping : String) (o : Offer) : Prop :=
  match before,after with
  | .inl a,.inl b => Authorized a b raw mapping o
  | _,_ => False

def run (before after : LiveReview.Input) (raw : Json) (mapping : String) :
    IO (Verdict (Approved before after raw mapping)) :=
  match before,after with
  | .inl a,.inl b => do
    match ← (evaluate a b raw mapping).run with
    | .ok result => return result
    | .error msg => return LiveReview.held msg
  | _,_ => pure (Verdict.stop (LiveReview.held "Live layout changes require ordinary processes." true))

end Fox.CLI.LiveLayout
