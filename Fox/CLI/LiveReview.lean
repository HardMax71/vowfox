import Fox.Decision.Traversal
import Fox.CLI.Entitlements
import Fox.Migration.Entitlement.Potential
import Fox.Migration.Reissue
import Fox.Migration.Source
import Fox.Migration.Pending

namespace Fox.CLI.LiveReview
open Lean (toJson Json)
open Recorded Fox.Migration Fox.Migration.Cohort Fox.Migration.Review Fox.Equivalence

def held (reason : String) (pending := false) (facts := Json.mkObj []) : Result :=
  {text := "Keep the whole current edition. " ++ reason,
   status := if pending then "inconclusive" else "retained", code := if pending then 3 else 1,
   details := facts.setObjVal! "reason" (toJson reason)}

def required (raw : Json) (keys : List String) : Check Unit := do
  fieldsOnly raw keys
  for k in keys do
    unless (← raw.getObj?).contains k do throw s!"Missing {k}."

private def readRow {S : Type} (decode : Json → Check (String × S)) (linked : Bool)
    (row : Json) : Check (String × Row S) := do
  fieldsOnly row (if linked then ["caseId","revision"] else ["caseId","revision","saved"])
  let id : String ← readAs row "caseId"
  let revision ← readAs row "revision"
  let (wire,root) ← (decode row).mapError fun e => s!"Case {id}. {e}"
  return (id,Row.mk revision wire root)

-- The ordering of the rows is irrelevant for independent cases. In a linked
-- checkpoint the external roster also binds each array position to its key.
def batch {S : Type} (process source : String) (ids : List String) (raw : Json)
    (decode : Json → Check (String × S)) (linked := false) : Check (Rows.Batch (Row S)) := do
  fieldsOnly raw (if linked then ["edition","rows","checkpoint"] else ["edition","rows"])
  let number ← readAs raw "edition"
  let rows : List Json ← readAs raw "rows"
  let pairs ← rows.mapM (readRow decode linked)
  if linked && pairs.map Prod.fst != ids then throw "Linked rows must follow the roster exactly."
  return ⟨⟨process,number,source⟩,pairs⟩

-- A row used by the roster gate came from the supplied array, with its
-- own ID, revision and decoded value. The gate checks uniqueness separately.
theorem batch_decoded {S : Type} {process source ids raw linked}
    {decode : Json → Check (String × S)} {result id row}
    (ok : batch process source ids raw decode linked = .ok result)
    (found : result.rows.lookup id = some row) :
    ∃ (inputs : List Json) (entry : Json), readAs raw "rows" = .ok inputs ∧ entry ∈ inputs ∧
      readAs entry "caseId" = .ok id ∧ readAs entry "revision" = .ok row.revision ∧
      decode entry = .ok (row.wire,row.root) := by
  unfold batch at ok
  obtain ⟨_,_,ok⟩ := Check.bind_ok ok
  obtain ⟨_,_,ok⟩ := Check.bind_ok ok
  obtain ⟨inputs,rawRows,ok⟩ := Check.bind_ok ok
  obtain ⟨pairs,mapped,ok⟩ := Check.bind_ok ok
  by_cases bad : (linked && pairs.map Prod.fst != ids) = true
  · simp [bad,Bind.bind,Except.bind] at ok
  simp only [bad,ite_false,Bool.false_eq_true] at ok
  cases ok
  obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp found
  have mem : (id,row) ∈ pairs := by change pairs = _ at eq; rw [eq]; simp
  obtain ⟨entry,here,parsed⟩ := ((Check.traversed mapped).2 _).mp mem
  unfold readRow at parsed
  obtain ⟨_,_,parsed⟩ := Check.bind_ok parsed
  obtain ⟨_,key,parsed⟩ := Check.bind_ok parsed
  obtain ⟨_,revision,parsed⟩ := Check.bind_ok parsed
  obtain ⟨⟨_,_⟩,decoded,parsed⟩ := Check.bind_ok parsed
  cases parsed
  refine ⟨inputs,entry,rawRows,here,key,revision,?_⟩
  cases h : decode entry <;> simp [h,Except.mapError] at decoded
  rw [decoded]

-- Compare the original exported values before any decoding or conversion.
-- Json.compress normalises object member order, retaining every array position.
def checkSource (source raw : Json) : Check Unit := do
  let linked := (← raw.getObj?).contains "populationId"
  required source (if linked then ["populationId","roster","current"] else ["roster","current"])
  let ids : List String ← readAs source "roster"
  let supplied : List String ← readAs raw "roster"
  unless ids == supplied do throw "The roster differs from the independent source."
  let population ← if linked then readAs source "populationId" else pure ""
  if linked then
    unless population == (← readAs raw "populationId") do
      throw "The population ID differs from the independent source."
  let read := fun (input : Json) => do
    let current ← input.getObjVal? "current"
    let checkpoint ← if linked then pure (← current.getObjVal? "checkpoint").compress else pure ""
    batch population checkpoint ids current (fun row => pure (row.compress,())) linked
  let actual ← read source
  let exported ← read raw
  if h : ids.Nodup then
    match Source.difference (Rows.roster ids h) Subtype.val actual exported with
    | none => pure ()
    | some .sourceKeys => throw "The independent source does not cover its roster exactly."
    | some .currentKeys => throw "The export does not cover the independent roster exactly."
    | some .edition => throw "The edition or checkpoint differs from the independent source."
    | some (.value k) => throw s!"Case {k.val} differs from the independent source."
  else throw "Duplicate case in the independent roster."

abbrev Inspect {S : Type} (P : S → Prop) :=
  String → (row : Row S) → Result ⊕ {_summary : Json // P row.root}

private def closure {S I : Type} [DecidableEq S] (graph : Graph S I)
    (replay : Row S → List I → Check Json) (populationId : Option String := none)
    (reason := "A future execution differs.") :
    Inspect (Closed graph) := fun id row => Id.run do
  match explore (graph.rooted row.root) with
  | .unresolved why => return .inl (held why true)
  | .mismatch path _ _ =>
    let .ok witness := replay row path |
      return .inl (held "No replayable difference. The saved roots did not pass the closure check." true)
    let owner := match populationId with
      | none => ("rootCaseId",toJson id)
      | some name => ("populationId",toJson name)
    return .inl (held reason false (Json.mkObj [("witness",witness),owner]))
  | .checked states edges ok =>
    let summary := Json.mkObj [("states",toJson states.length),("transitions",toJson edges)]
    return .inr ⟨summary,states,ok⟩

def gate {S : Type} [DecidableEq S] {P : S → Prop}
    (ids : List String) (target : Edition) (reviewed current : Rows.Batch (Row S))
    (inspect : Inspect P) (replace : Unit → Check Json)
    (unused : Unit → Check (List String) := fun _ => .ok []) : Check Result := do
  if ids.isEmpty || ids.any (·.trimAscii.isEmpty) then throw "Supply a nonempty roster of case IDs."
  if distinct : ids.Nodup then
    let roster := Rows.roster ids distinct
    let some a := Rows.read roster Subtype.val reviewed | throw "Reviewed rows do not match the roster."
    let some b := Rows.read roster Subtype.val current | throw "Current rows do not match the roster."
    unless a.edition == b.edition && roster.keys.all (fun k => Decidable.decide (a.records k = b.records k)) do
      throw "The reviewed edition, revisions or saved values are stale."
    unless target.number > a.edition.number do throw "The target edition must increase."
    let mut checks : List (Evidence P) := []
    let mut counts := #[]
    for (id,row) in current.rows do
      if row.root ∈ checks.map Evidence.root then continue
      match inspect id row with
      | .inl stop => return stop
      | .inr proof =>
        checks := ⟨row.root,proof.property⟩ :: checks
        counts := counts.push proof.val
    let missing ← unused ()
    unless missing.isEmpty do
      return held ("No live application found within the search limit for " ++
        String.intercalate ", " missing ++ ".") true
        (Json.mkObj [("unexercised",toJson missing)])
    let .installed out := Rows.install roster Subtype.val reviewed current
        (proposal reviewed.edition target checks) | throw "The complete population failed review."
    let replacement ← replace ()
    return {
      status := "eligible"
      text := s!"All {ids.length} cases passed. Review edition {out.edition.number} for atomic publication."
      details := Json.mkObj [("roster",toJson ids),("checks",.arr counts),
        ("expectedEdition",toJson a.edition.number),("replacement",replacement)]}
  else throw "Duplicate roster key."

-- A bounded search can explain a refusal. Its type prevents it from
-- authorising any replacement, even when the sampled replies all match.
private def sampled (a b : DecisionPolicy) (id : String) (row : Row Ordinary.State) : Result :=
  Id.run do
    let pending := held "Symbolic equality was unresolved and this input cannot be enumerated." true
    if a.program.toSchemaSet != b.program.toSchemaSet then return pending
    let .ok saved := Json.parse row.wire | return pending
    let .ok elapsed := (saved.getObjValD "ageMs").getNat? | return pending
    let initial := fun (d : DecisionPolicy) =>
      let remaining := (d.machine.delay row.root.current).map (fun n => n+1-elapsed)
      ({saved,pending := toJson remaining} : Diff.Execution.Frame)
    let extra := [a,b].flatMap fun d => Diff.Execution.savedEvents d row.root.current
    let .ok c := Diff.Execution.compare (.ordinary a) (.ordinary b) [0] extra (some (initial a,initial b))
      | return pending
    if c.kind != "execution_trace" then return pending
    return held "A future execution differs." false (Json.mkObj [
      ("witness",c.details),("rootCaseId",toJson id)])

private def byFields (a b : DecisionPolicy) : Inspect (Invariant.Verified a.program b.program) :=
  fun id row => match Diff.Exact.byFields a.program b.program row.root with
    | some proof => .inr proof
    | none => .inl (sampled a b id row)

-- When periods change a proof can depend on the age at review. Include
-- the age in the key used by gate, even for otherwise identical frames.
private def dated (rows : Rows.Batch (Row Ordinary.State)) :
    Check (Rows.Batch (Row Overdue.Saved)) := do
  let values ← rows.rows.mapM fun (key,row) => do
    let age ← readAs (← Json.parse row.wire) "ageMs"
    return (key, Row.mk row.revision row.wire (row.root,age))
  return ⟨rows.edition,values⟩

def ordinary (a b : DecisionPolicy) (old new : String) (contract : Option Entitlements.Contract)
    (ids : List String) (target : Nat) (left right : Json) : Check Result := do
  let decode := fun (row : Json) => do
    let saved ← row.getObjVal? "saved"
    required saved ["state","fields","ageMs","stack"]
    let _ : Nat ← readAs saved "ageMs"
    let (s,k) ← decodeFrame a saved
    let (t,l) ← decodeFrame b saved
    unless Decidable.decide (s = t) && k == l do throw "The saved frame changed interpretation."
    pure (saved.compress,s)
  let before ← batch a.program.name old ids left decode
  let current ← batch a.program.name old ids right decode
  let replay := fun (row : Row Ordinary.State) path => do
    let saved ← Json.parse row.wire
    let n ← readAs saved "ageMs"
    let some (last :: prior) := (Diff.Exact.ordinaryWord a path row.root n).map List.reverse |
      throw "No live input"
    let f : Diff.Execution.Frame := {saved}
    let c ← Diff.Execution.evidence ⟨.ordinary a,.ordinary b,0⟩ prior.reverse last (Json.mkObj [])
      none (some (f,f))
    pure c.details
  let edition : Edition := ⟨b.program.name,target,new⟩
  let replace := fun (_ : Unit) => Except.ok (right.setObjVal! "edition" (toJson target))
  if let some c := contract then
    let es ← match Diff.Exact.processEvents a b with
      | .error why => return held why true
      | .ok events => pure events
    let running := c.rules.any (·.2.window == .running)
    let safe := fun s : Ordinary.State =>
      ∃ mode, Closed (Entitlement.graph c.rules a.machine b.machine es mode) (s,[])
    let breach := "A future execution violates the migration contract."
    let audit (summarize : Bool) : Inspect safe := fun id row =>
      let mode : Entitlement.Mode := if summarize then .capped else .exact
      let g := Entitlement.graph c.rules a.machine b.machine es mode
      let verify := closure g (Entitlements.replay a b c.rules)
        (reason := breach)
      match verify id ⟨row.revision,row.wire,(row.root,[])⟩ with
      | .inl result => .inl result
      | .inr proof =>
        let summary := if running then
            proof.val.setObjVal! "surplusBound" (if summarize then toJson Entitlement.surplusLimit else .null)
          else proof.val
        .inr ⟨summary,mode,proof.property⟩
    let check : Inspect safe := fun id row => Id.run do
      -- The solver only proposes labels. Recheck the whole graph from
      -- zero surplus, just as for every other continuation proof.
      if let some (table,edges) := Entitlement.Potential.propose c.rules a.machine b.machine es row.root then
        if ok : Entitlement.Potential.check c.rules a.machine b.machine es row.root table then
          let high := table.foldl (fun n entry => max n entry.2) 0
          let summary := Json.mkObj [("method",toJson "running floor"),("states",toJson table.length),
            ("transitions",toJson edges),("maxCreditBound",toJson high)]
          return .inr ⟨summary,.potential table,Entitlement.Potential.checked ok⟩
      -- Infeasible bounds alone never establish an actual loss. Keep
      -- the old search and require exact replay for any counterexample.
      let summary := audit true id row
      let .inl result := summary | return summary
      if !running || result.code != 3 then return summary
      let exactResult := audit false id row
      if let .inl pending := exactResult then
        if pending.code == 3 then
          if let some witness := Entitlements.lateLoss a b c.rules es row then
            return .inl (held breach false (Json.mkObj [("rootCaseId",toJson id),("witness",witness)]))
      return exactResult
    return ← gate ids edition before current check replace
      (fun _ => Entitlements.unused a.machine es c.rules current.rows)
  if h : Diff.Exact.sameMachine a.program b.program then
    let summary := Diff.Exact.symbolicSummary a.program b.program
    let inspect : Inspect (fun _ : Ordinary.State => Symbolic.check a.program b.program = true) :=
      fun _ _ => .inr ⟨summary,(Bool.and_eq_true_iff.mp h).2⟩
    gate ids edition before current inspect replace
  else
    let .ok es := Diff.Exact.processEvents a b |
      return ← gate ids edition before current (byFields a b) replace
    let graph := Ordinary.graph (Prepared.machine a.program) (Prepared.machine b.program) es
    let finite := closure graph replay
    if a.program.timers != b.program.timers then
      let m := Prepared.machine a.program
      let n := Prepared.machine b.program
      let inspect : Inspect (Overdue.Covered m n es) := fun id row =>
        let saved : Row Ordinary.State := ⟨row.revision,row.wire,row.root.1⟩
        match finite id saved with
        | .inr proof => .inr ⟨proof.val,Overdue.ofClosed proof.property⟩
        | .inl stop =>
          if stop.code != 3 then .inl stop else
          match Overdue.prove m n es row.root with
          | some (count,edges,h) =>
            let summary := Json.mkObj [("method",toJson "overdue first turn"),
              ("states",toJson count),("transitions",toJson edges),("ageMs",toJson row.root.2)]
            .inr ⟨summary,h.down⟩
          | none =>
            let result := sampled a b id saved
            .inl (if result.code == 3 then stop else result)
      return ← gate ids edition (← dated before) (← dated current) inspect replace
    let inspect : Inspect (Covered a.program b.program es) := fun id row =>
      match finite id row with
      | .inr proof => .inr ⟨proof.val,.inl proof.property⟩
      | .inl stop =>
        if stop.code != 3 then .inl stop else
        match byFields a b id row with
        | .inr proof => .inr ⟨proof.val,.inr proof.property⟩
        | .inl result => .inl (if result.code == 3 then stop else result)
    gate ids edition before current inspect replace

private def linkedWitness (a b : Portable.Linked.Policy) (row : Row Flow.Population)
    (path : List Linked.Action) : Check Json := do
  let mut x := row.root
  let mut y := row.root
  let mut steps := #[]
  for (i,e) in path do
    let some event := Diff.Exact.flowEvent a e | throw "Unrepresentable input."
    let input := Json.mkObj [("case",toJson (i+1)),("afterMs",toJson 0),("event",event)]
    let l ← Portable.Linked.turn a x.size (.ok x) input
    let r ← Portable.Linked.turn b y.size (.ok y) input
    steps := steps.push input
    if l.reply != r.reply then
      return Json.mkObj [("steps",.arr steps),("before",l.reply),("after",r.reply)]
    x := l.population
    y := r.population
  throw "No difference on replay."

-- Start each side with its own checked encoding of the same population.
-- An existing lock must drain at zero delay before any other case can run.
private def frame (p : Portable.Linked.Policy) (populationId : String) (edition : Nat)
    (pop : Flow.Population) : Check Diff.Execution.Frame := do
  let scope := Json.mkObj [("populationId",toJson populationId),("edition",toJson (toString edition))]
  let cp ← Portable.Linked.save p ⟨populationId,toString edition,pop.size⟩ pop
  let saved := Json.mkObj [("scope",scope),("cases",toJson pop.size),("checkpoint",cp)]
  let records ← pop.mapM (Portable.Linked.recordsJson p)
  let mut pending := none
  if let some i := Flow.Host.lock p.model pop then
    let some who := Flow.firstDue p.model pop[i]! | throw "Missing pending wake."
    pending := some (i,who)
  return ⟨saved,records,Portable.Linked.pendingJson pending⟩

private def withReplay {P : Flow.Population → Prop} (inspect : Inspect P)
    (a b : Portable.Linked.Policy) (populationId : String) (old target : Nat) :
    Inspect P := fun id row => Id.run do
  let result := inspect id row
  let .inl stop := result | return result
  if stop.code != 3 then return .inl stop
  let .ok x := frame a populationId old row.root | return .inl stop
  let .ok y := frame b populationId target row.root | return .inl stop
  let extra := [a,b].flatMap fun p => Diff.Execution.savedDeliveries p row.root
  let .ok c := Diff.Execution.compare (.flow a) (.flow b) [row.root.size] extra (some (x,y))
    | return .inl stop
  if c.kind != "execution_trace" then return .inl stop
  return .inl (held "A future linked execution differs." false (Json.mkObj [
    ("populationId",toJson populationId),("witness",c.details)]))

def linked (a b : Portable.Linked.Policy) (process populationId : String)
    (ids : List String) (target : Nat) (left right : Json) : Check Result := do
  if populationId.trimAscii.isEmpty then throw "Supply a populationId."
  let .ok sizes := Diff.Exact.flowSizes a b | return held "Linked interfaces or sizes differ." true
  unless sizes.contains ids.length do throw "Unchecked population size."
  let load := fun (raw : Json) => do
    let edition : Nat ← readAs raw "edition"
    let saved ← raw.getObjVal? "checkpoint"
    let pop ← Portable.Linked.load a ⟨populationId,toString edition,ids.length⟩ saved
    let rows ← batch process a.source ids raw (fun _ => .ok (saved.compress,pop)) true
    pure (rows,pop)
  let (before,_) ← load left
  let (current,pop) ← load right
  let replacement := fun (_ : Unit) => do
    let cp ← Portable.Linked.save b ⟨populationId,toString target,ids.length⟩ pop
    pure ((right.setObjVal! "edition" (toJson target)).setObjVal! "checkpoint" cp)
  let edition : Edition := ⟨process,target,b.source⟩
  if ok : Equivalence.Timed.check a.model b.model then
    let inspect : Inspect (fun _ : Flow.Population => Equivalence.Timed.check a.model b.model = true) :=
      fun _ _ => .inr ⟨Diff.Exact.timedSummary a.model b.model [ids.length],ok⟩
    gate ids edition before current inspect replacement
  else
    if let some (proof,summary) := Diff.Exact.substitution a b [ids.length] then
      if Composition.covered proof.val pop then
        let inspect : Inspect (Substitution a.model b.model) := fun _ row =>
          if covered : Composition.covered proof.val row.root then
            .inr ⟨summary,proof.val,proof.property.toStable,covered⟩
          else .inl (held "The saved population falls outside the checked cases." true)
        return ← gate ids edition before current inspect replacement
    if let some (count,edges,proof) := CaseClosure.live a.model b.model pop then
      if Composition.covered proof.val pop then
        let summary := Json.mkObj [("method",toJson "live case closure"),("sizes",toJson [pop.size]),
          ("caseStates",toJson count),("caseTransitions",toJson edges)]
        let inspect : Inspect (Substitution a.model b.model) := fun _ row =>
          if covered : Composition.covered proof.val row.root then
            .inr ⟨summary,proof.val,proof.property,covered⟩
          else .inl (held "The saved population falls outside the checked cases." true)
        return ← gate ids edition before current inspect replacement
    if a.model.accepts.isEmpty && b.model.accepts.isEmpty && !a.model.offers.isEmpty &&
        a.model.offers.length * ids.length ≤ edgeLimit then
      let g := AfterWake.graph a.model b.model ids.length
      if let .checked states edges ok := explore (g.rooted pop) then
        let summary := Json.mkObj [("method",toJson "wake and offer closure"),
          ("states",toJson states.length),("transitions",toJson edges)]
        let inspect : Inspect (Closed g) := fun _ row =>
          if same : row.root = pop then .inr ⟨summary,states,same.symm ▸ ok⟩
          else .inl (held "The live population changed." true)
        return ← gate ids edition before current inspect replacement
    if Followup.supported a.model b.model &&
        (a.model.offers.length + a.model.roles.length) * ids.length ≤ edgeLimit then
      let g := Followup.graph a.model b.model ids.length
      if let .checked states edges ok := explore (g.rooted (Followup.start a.model pop)) then
        let summary := Json.mkObj [("method",toJson "follow-up timer closure"),
          ("states",toJson states.length),("transitions",toJson edges)]
        let inspect : Inspect (Followup.Covered a.model b.model ids.length) := fun _ row =>
          if same : row.root = pop then .inr ⟨summary,states,same.symm ▸ ok⟩
          else .inl (held "The live population changed." true)
        return ← gate ids edition before current inspect replacement
    if (Pending.pending a.model pop).isSome then
      let g := Pending.graph a.model b.model ids.length
      let inspect : Inspect (Closed g) := fun _ row =>
        match explore (g.rooted row.root) with
        | .checked states edges ok =>
          let report := Json.mkObj [("method",toJson "pending wake closure"),
            ("states",toJson states.length),("transitions",toJson edges)]
          .inr ⟨report,states,ok⟩
        | .mismatch .. => .inl (held "Could not establish agreement after pending wakes." true)
        | .unresolved why => .inl (held why true)
      return ← gate ids edition before current
        (withReplay inspect a b populationId before.edition.number target) replacement
    let .ok events := Diff.Exact.flowEvents a b |
      let unknown : Inspect (fun _ : Flow.Population => False) :=
        fun _ _ => .inl (held "The input cannot be enumerated." true)
      return ← gate ids edition before current
        (withReplay unknown a b populationId before.edition.number target) replacement
    let inspect := closure (Linked.graph a.model b.model ids.length events)
      (linkedWitness a b) (some populationId)
    gate ids edition before current
      (withReplay inspect a b populationId before.edition.number target) replacement

-- Never decode the original checkpoint under the new authorities.
-- Re-encode the exact accepted commands privately and require a lossless
-- round trip before trying any continuation on the candidate edition.
private def journalRefusal (a b : DecisionPolicy) (j k : Journal.Spec) (old new : String)
    (current : Rows.Batch (Row SavedBook)) (target : Nat) : Result := Id.run do
  let frame := fun (id : String) (edition : Nat) (saved : Json) =>
    let scope := Json.mkObj [("caseId",toJson id),("edition",toJson (toString edition))]
    Json.mkObj [("scope",scope),("checkpoint",saved)]
  let edition := current.edition.number
  let limit := max 1 (Diff.Receipts.attempts / current.rows.length)
  let mut remaining := Diff.Receipts.attempts
  for (id,row) in current.rows do
    let owner := ("rootCaseId",toJson id)
    if let some (name,rev,.adjust kind actor _ _) := Journals.revoked k row.root.1 then
      let next := (k.roles.lookup kind).getD ""
      let lost := Json.mkObj [("id",toJson ((name.drop 1).dropEnd 1).toString),
        ("revision",toJson rev),("kind",toJson kind),("actor",toJson actor),("targetActor",toJson next)]
      return held s!"Case {id} already accepted {kind} by {actor} at revision {rev}. The new authority cannot recover that post."
        false (Json.mkObj [owner,("incompatiblePost",lost)])
    let .ok saved := Json.parse row.wire | return held "Invalid journal checkpoint."
    match Portable.Receipts.save b k ⟨id,toString target,new⟩ row.root.1 row.root.2 with
    | .error why =>
      return held s!"Case {id} cannot retain the exact journal. {why}" false (Json.mkObj [owner])
    | .ok cp =>
      if remaining == 0 then continue
      let problem := Diff.Receipts.live (.journal a j old) (.journal b k new) row.root
        (frame id edition saved) (frame id target cp) (min remaining limit)
      if let some trace := problem then
        return held s!"A future journal post differs for case {id}." false
          (Json.mkObj [owner,("witness",trace)])
      remaining := remaining-limit
  return held "Journal agreement is unresolved. The bounded search found no live witness." true

def readJournal (a : DecisionPolicy) (j : Journal.Spec) (old : String)
    (ids : List String) (raw : Json) : Check (Rows.Batch (Row SavedBook)) := do
  let edition : Nat ← readAs raw "edition"
  batch a.program.name old ids raw fun row => do
    let id ← readAs row "caseId"
    let saved ← row.getObjVal? "saved"
    let book ← Portable.Receipts.load a j ⟨id,toString edition,old⟩ saved
    unless book.1.accepted.length == (← readAs row "revision") do
      throw "The revision does not match the journal."
    pure (saved.compress,book)

def replacementRows (target : Nat) (issued : Table Reissue.Snapshot) : Json :=
  let replacements := issued.map fun (id,row) =>
    Json.mkObj [("caseId",toJson id),("revision",toJson row.revision),("saved",row.saved)]
  Json.mkObj [("edition",toJson target),("rows",toJson replacements)]

private def journals (a b : DecisionPolicy) (j k : Journal.Spec) (old new : String)
    (ids : List String) (target : Nat) (left right : Json) : Check Result := do
  let load := readJournal a j old ids
  let before ← load left
  let current ← load right
  let edition : Edition := ⟨b.program.name,target,new⟩
  if ok : Journals.check a.program b.program j k then
    let summary := Diff.Exact.journalSummary a.program b.program j k
    let inspect : Inspect (fun _ : SavedBook => Journals.check a.program b.program j k = true) :=
      fun _ _ => .inr ⟨summary,ok⟩
    gate ids edition before current inspect fun _ => do
      let issued ← Reissue.batch b k edition current
      return replacementRows target issued
  else
    -- Check the roster and freshness first. A search result cannot supply
    -- evidence for approval, including when every tried reply matches.
    let reject : Inspect (fun _ : SavedBook => False) :=
      fun _ _ => .inl (journalRefusal a b j k old new current target)
    gate ids edition before current reject (fun _ => .error "No journal agreement.")

abbrev Input := Report ⊕ (String × List String × Portable.Linked.Policy)

private def review (before after : Input) (raw : Json) (contract : Option Entitlements.Contract) :
    Check Result := do
  let names := ["roster","targetEdition","reviewed","current"]
  let ids ← readAs raw "roster"
  let target ← readAs raw "targetEdition"
  let l ← raw.getObjVal? "reviewed"
  let r ← raw.getObjVal? "current"
  match before,after with
  | .inl a,.inl b =>
    fieldsOnly raw names
    unless (← Diff.shape a) == (← Diff.shape b) do return held "Process or type declarations differ." true
    let prepare := fun (s : Snapshot) => Portable.prepare s.source s.libraries
    match ← prepare a.snapshot, ← prepare b.snapshot with
    | .ordinary x,.ordinary y =>
      let key := fun (s : Snapshot) => toString (hash (s.source,s.libraries))
      ordinary x y (key a.snapshot) (key b.snapshot) contract ids target l r
    | .journal x j old,.journal y k new =>
      if contract.isSome then return held "Entitlements require ordinary processes." true
      journals x y j k old new ids target l r
    | _,_ => return held "Incompatible journal protocols." true
  | .inr (s,_,a),.inr (t,_,b) =>
    fieldsOnly raw ("populationId" :: names)
    let name := (← Parser.parse s).word 1
    unless name == (← Parser.parse t).word 1 do throw "Flow names differ."
    linked a b name (← readAs raw "populationId") ids target l r
  | _,_ => return held "Incompatible input protocols." true

private def evaluate (before after : Input) (raw : Json) (source : Option String) : IO Result := do
  let runCheck := fun contract => match review before after raw contract with
    | .ok result => result
    | .error why => held why
  let some text := source | return runCheck none
  let (.inl a,.inl b) := (before,after) | return held "Entitlements require ordinary processes." true
  let contract ← match Entitlements.bind a b raw text with
    | .ok c => pure c
    | .error why => return held why
  let results ← solve contract.queries
  if let some bad := results.find? (!·.matches) then return held bad.query.label
  let r := runCheck (some contract)
  let details := r.details.setObjVal! "entitlements" contract.identity
  let v := (details.getObjValD "witness").getObjValD "violation"
  let .ok name := (v.getObjValD "contract").getStr? | return {r with details}
  let holder := (details.getObjValD "rootCaseId").compress
  let field := (v.getObjValD "field").getStr?.toOption.getD ""
  let text := r.text ++ s!" Case {holder} fails {name} on {field}" ++
    s!" ({(v.getObjValD "before").compress} to {(v.getObjValD "after").compress})."
  return {r with details,text}

def run (before after : Input) (raw : Json) (source : Option String := none) : IO Result := do
  let r ← evaluate before after raw source
  return {r with details := r.details.mergeObj (Json.mkObj [("scope",toJson "supplied live population"),
    ("installed",toJson false),("certified",toJson false),("contractsCompared",toJson false)])}

end Fox.CLI.LiveReview
