import Fox.Migration.Review
import Fox.CLI.Diff

namespace Fox.CLI.LiveReview
open Lean (toJson Json)
open Recorded Fox.Migration Fox.Migration.Cohort Fox.Migration.Review Fox.Equivalence

private def held (reason : String) (pending := false) (facts := Json.mkObj []) : Result :=
  {text := "Keep the whole current edition. " ++ reason,
   status := if pending then "inconclusive" else "retained", code := if pending then 3 else 1,
   details := facts.setObjVal! "reason" (toJson reason)}

private def required (raw : Json) (keys : List String) : Check Unit := do
  fieldsOnly raw keys
  for k in keys do
    unless (← raw.getObj?).contains k do throw s!"Missing {k}."

-- The ordering of the rows is irrelevant for independent cases. In a linked
-- checkpoint the external roster also binds each array position to its key.
private def batch {S : Type} (process source : String) (ids : List String) (raw : Json)
    (decode : Json → Check (String × S)) (linked := false) : Check (Rows.Batch (Row S)) := do
  fieldsOnly raw (if linked then ["edition","rows","checkpoint"] else ["edition","rows"])
  let number ← readAs raw "edition"
  let rows : List Json ← readAs raw "rows"
  let pairs ← rows.mapM fun row => do
    fieldsOnly row (if linked then ["caseId","revision"] else ["caseId","revision","saved"])
    let id : String ← readAs row "caseId"
    let revision ← readAs row "revision"
    let (wire,root) ← (decode row).mapError fun e => s!"Case {id}. {e}"
    return (id,Row.mk revision wire root)
  if linked && pairs.map Prod.fst != ids then throw "Linked rows must follow the roster exactly."
  return ⟨⟨process,number,source⟩,pairs⟩

private def gate {S I : Type} [DecidableEq S] (ids : List String) (target : Edition)
    (reviewed current : Rows.Batch (Row S)) (graph : Graph S I)
    (replay : Row S → List I → Check Json) (replace : Unit → Check Json) (populationId : Option String := none) : Check Result := do
  if ids.isEmpty || ids.any (·.trimAscii.isEmpty) then throw "Supply a nonempty roster of case IDs."
  if distinct : ids.Nodup then
    let roster := Rows.roster ids distinct
    let some a := Rows.read roster Subtype.val reviewed | throw "Reviewed rows do not match the roster."
    let some b := Rows.read roster Subtype.val current | throw "Current rows do not match the roster."
    unless a.edition == b.edition && roster.keys.all (fun k => Decidable.decide (a.records k = b.records k)) do
      throw "The reviewed edition, revisions or saved values are stale."
    unless target.number > a.edition.number do throw "The target edition must increase."
    let mut checks : List (Evidence graph) := []
    let mut counts := #[]
    for (id,row) in current.rows do
      if row.root ∈ checks.map Evidence.root then continue
      match explore (graph.rooted row.root) with
      | .unresolved why => return held why true
      | .mismatch path _ _ =>
        let .ok witness := replay row path |
          return held "No replayable difference. The saved roots did not pass the closure check." true
        let owner := match populationId with
          | none => ("rootCaseId",toJson id)
          | some name => ("populationId",toJson name)
        return held "A future execution differs." false (Json.mkObj [("witness",witness),owner])
      | .checked states edges ok =>
        checks := ⟨row.root,states,ok⟩ :: checks
        counts := counts.push (Json.mkObj [("states",toJson states.length),("transitions",toJson edges)])
    let .installed out := Rows.install roster Subtype.val reviewed current
        (proposal reviewed.edition target checks) | throw "The complete population failed review."
    let replacement ← replace ()
    return {
      status := "eligible"
      text := s!"All {ids.length} cases passed. Review edition {out.edition.number} for atomic publication."
      details := Json.mkObj [("roster",toJson ids),("checks",.arr counts),
        ("expectedEdition",toJson a.edition.number),("replacement",replacement)]}
  else throw "Duplicate roster key."

private def ordinary (a b : DecisionPolicy) (old new : String)
    (ids : List String) (target : Nat) (left right : Json) : Check Result := do
  let .ok graph := Diff.Exact.processGraph a b |
    return held "An identical interface and a finite input alphabet are required." true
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
  gate ids ⟨b.program.name,target,new⟩ before current graph replay
    (fun _ => .ok (right.setObjVal! "edition" (toJson target)))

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

private def linked (a b : Portable.Linked.Policy) (process populationId : String)
    (ids : List String) (target : Nat) (left right : Json) : Check Result := do
  if populationId.trimAscii.isEmpty then throw "Supply a populationId."
  let .ok (sizes,events) := Diff.Exact.flowInputs a b |
    return held "Linked interfaces or input bounds differ." true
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
  gate ids ⟨process,target,b.source⟩ before current (Linked.graph a.model b.model ids.length events)
    (linkedWitness a b) replacement (some populationId)

abbrev Input := Report ⊕ (String × List String × Portable.Linked.Policy)

private def review (before after : Input) (raw : Json) : Check Result := do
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
    let (.ordinary x,.ordinary y) ← Prod.mk <$> prepare a.snapshot <*> prepare b.snapshot |
      return held "Standalone journal histories cannot be relabelled." true
    let key := fun (s : Snapshot) => toString (hash (s.source,s.libraries))
    ordinary x y (key a.snapshot) (key b.snapshot) ids target l r
  | .inr (s,_,a),.inr (t,_,b) =>
    fieldsOnly raw ("populationId" :: names)
    let name := (← Parser.parse s).word 1
    unless name == (← Parser.parse t).word 1 do throw "Flow names differ."
    linked a b name (← readAs raw "populationId") ids target l r
  | _,_ => return held "Incompatible input protocols." true

def run (before after : Input) (raw : Json) : Result :=
  let r := match review before after raw with
    | .ok result => result
    | .error why => held why
  {r with details := r.details.mergeObj (Json.mkObj [("scope",toJson "supplied live population"),
    ("installed",toJson false),("certified",toJson false),("contractsCompared",toJson false)])}

end Fox.CLI.LiveReview
