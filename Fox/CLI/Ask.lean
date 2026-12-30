import Fox.Inquiry.Questions
import Fox.CLI.Ask.Discover
import Fox.CLI.Ask.Facts
import Fox.CLI.Output

/- Compare complete replies to independent, repeatable hypothetical requests.
   No live calls, guessed probabilities or conclusions outside this panel. -/
namespace Fox.CLI.Ask
open Lean (toJson Json)
open Inquiry Recorded

private structure Row where
  line : Nat
  request : Json
  replies : Array Json
  classes : Column
  matchesObserved : Option Group
  evidence : Option Json
  claims : List Fact
  complete : Bool
  origin : Option Json := none
  deriving Inhabited

-- Reject partial records and command envelopes before treating a mismatch
-- as contrary evidence. The wire evaluator remains the source of the schema.
private def fullReply (sampleReply reply : Json) : Check Unit := do
  let fields ← reply.getObj?
  let kind : String ← readAs reply "decision"
  let _ : Array Json ← readAs reply "requests"
  let common := (← sampleReply.getObj?).toList.map Prod.fst |>.erase "reason"
  let required := if kind == "reject" then "reason" :: common else common
  fieldsOnly reply required
  for k in required do
    unless fields.contains k do throw s!"observed needs a complete raw reply, missing {k}"

private def evaluate (candidates : Array Candidate) (line : Nat) (row : Json) : Check Row := do
  fieldsOnly row ["request","observed","confirmed","provenance"]
  let request ← row.getObjVal? "request"
  -- Checkpoint metadata identifies a particular source even when the
  -- candidates make identical decisions on every supplied input.
  let fields ← request.getObj?
  if fields.contains "scope" || fields.contains "checkpoint" then
    throw "ask needs journal or flow history without scope or checkpoint"
  let observed : Option Json ← observation row "observed"
  let confirmed : Option Json ← observation row "confirmed"
  let source : Option Json ← observation row "provenance"
  if confirmed.isSome && observed.isSome then throw "choose observed or confirmed"
  if confirmed.isSome && source.isNone then throw "confirmed needs provenance"
  if let some v := source then
    if confirmed.isNone && observed.isNone then throw "provenance needs evidence"
    provenance v
  let replies ← candidates.mapM fun c =>
    (c.policy.decide request).mapError fun why =>
      let message := why.dropPrefix "inconclusive:"
      let kind := if why.startsWith "inconclusive:" then "inconclusive: " else ""
      s!"{kind}{c.file}: {message}"
  let some exampleReply := replies[0]? | throw "ask needs candidate policies"
  if let some reply := observed then fullReply exampleReply reply
  let claims ← match observed,confirmed with
    | some reply,_ => pure [.observed reply]
    | _,some v => facts v exampleReply
    | _,_ => pure []
  let classes := replies.map fun reply => replies.idxOf reply
  let matchesObserved := if claims.isEmpty then none else
    some ((List.range candidates.size).filter fun h => claims.all (Fact.holds replies[h]!))
  let evidence := matchesObserved.map fun _ => row.setObjVal! "line" (toJson line)
  return {line,request,replies,classes,matchesObserved,evidence,claims,complete := observed.isSome}

private def filterBy (hs : Group) (rows : Array Row) : Group :=
  rows.foldl (fun g r => match r.matchesObserved with
    | none => g
    | some keep => g.filter keep.contains) hs

-- Deletion produces an inclusion-minimal conflict. It need not be shortest.
private def conflict (hs : Group) (rows : Array Row) : Array Nat := Id.run do
  let mut core := rows.filter (·.matchesObserved.isSome)
  for row in core do
    let smaller := core.filter (·.line != row.line)
    if (filterBy hs smaller).isEmpty then core := smaller
  return core.map (·.line)

-- Suggest a smaller answer only when it induces exactly the same partition
-- as the complete reply on the current survivors.
private def distinguishing (r : Row) (hs : Group) : Option String :=
  projections.find? fun key =>
    let values := hs.map fun i => project r.replies[i]! key
    values.all Option.isSome && values.eraseDups.length == (partition r.classes hs).length

-- A ref only identifies an answer within its kind. Never merge two
-- observations merely because both lack attribution.
private def bySource (names : Array String) (rows : Array Row) : Json :=
  let answers := rows.toList.filterMap fun row => do
    let evidence ← row.evidence
    let src := evidence.getObjValD "provenance"
    let key := (src, if src == Json.null then row.line else 0)
    return (key, (⟨row.line,row.claims,fun i => row.replies[i]!⟩ : Answer))
  let groups := (answers.map Prod.fst).eraseDups
  toJson <| groups.map fun key =>
    let group := (answers.filter (·.1 == key)).map Prod.snd
    let candidates := names.toList.zipIdx.map fun (name,i) =>
      Json.mkObj [("candidate",toJson name),("unmatchedLines",toJson (unmatchedLines group i)),
        ("lostLines",toJson (lostLines group 0 i)),("gainedLines",toJson (lostLines group i 0))]
    Json.mkObj [("provenance",key.1),("lines",toJson (group.map Answer.line)),
      ("candidates",toJson candidates)]

-- Compare every supplied file with the first, including eliminated
-- alternatives. A contradiction must not erase the evidence explaining it.
private def compareEvidence (candidates : Array Candidate) (rows : Array Row)
    (result : Result) : Result := Id.run do
  let names := candidates.map (·.file)
  let some baseline := names[0]? | return result
  let mut changes := #[]
  let mut lines := #[]
  for row in rows do
    let some evidence := row.evidence | continue
    let some matching := row.matchesObserved | continue
    let source := evidence.getObjValD "provenance"
    let before := row.replies[0]!
    for i in [1:names.size] do
      let after := row.replies[i]!
      let removed := lost row.claims before after
      let added := lost row.claims after before
      if removed.isEmpty && added.isEmpty then continue
      changes := changes.push <| Json.mkObj [
        ("line",toJson row.line),("provenance",source),("candidate",toJson names[i]!),
        ("matchedBefore",toJson (matching.contains 0)),("matchedAfter",toJson (matching.contains i)),
        ("lost",toJson removed),("gained",toJson added)]
      let origin := if source == Json.null then "unattributed" else
        (source.getObjValD "kind").getStr?.toOption.getD "" ++ " " ++ (source.getObjValD "ref").compress
      let labels := [(removed,"stopped matching"),(added,"started matching")].filterMap fun (keys,verb) =>
        if keys.isEmpty then none else some (verb ++ " " ++ String.intercalate ", " keys)
      lines := lines.push s!"Line {row.line} ({origin}). {names[i]!} {String.intercalate " and " labels}."
  let comparison := Json.mkObj [("baseline",toJson baseline),
    ("candidates",toJson (names.toList.drop 1)),("changes",.arr changes),
    ("bySource",bySource names rows)]
  let text := if lines.isEmpty then result.text else
    String.intercalate "\n" (result.text :: s!"Compared with {baseline}." :: lines.toList)
  return {result with text,details := result.details.setObjVal! "evidenceComparison" comparison}

private def report (candidates : Array Candidate) (rows : Array Row)
    (requirements : Array Json) (auto : Bool) (skipped : Array Json) : Result := Id.run do
  let names := candidates.map (·.file)
  let files := fun (g : Group) => g.map (fun h => names[h]!)
  let all := List.range candidates.size
  let hs := filterBy all rows
  let scope := if auto then "supplied and generated requests" else "supplied requests"
  let base := Json.mkObj [("scope",toJson scope),("certified",toJson false),
    ("unverifiedRequirements",.arr requirements),
    ("evidence",.arr (rows.filterMap (·.evidence))),
    ("generated",.arr (rows.filterMap (·.origin))),("unresolvedPairs",.arr skipped),
    ("survivors",toJson (files hs)),("observations",toJson (rows.filter (·.matchesObserved.isSome)).size)]
  if hs.isEmpty then
    let lines := conflict all rows
    return {
      status := "contradiction",code := 1,
      text := s!"No candidate matches lines {lines} together. Check the evidence and the candidate list.",
      details := base.setObjVal! "conflictLines" (toJson lines)}
  let questions := rows.filter (!·.complete)
  let columns := questions.map (·.classes)
  let groups := columns.foldl (fun gs c => gs.flatMap (partition c)) [hs]
  let aliases := (groups.filter (·.length > 1)).map files
  let table := Inquiry.plan columns hs
  let best := table[hs]!
  let details := base.mergeObj <| Json.mkObj [("indistinguishable",toJson aliases),
    ("worstCaseQuestions",toJson best.depth)]
  let some i := best.question | do
    if hs.length == 1 then
      return {details,status := "one_remaining",text := s!"Only {(files hs).head!} matches these observations."}
    return {
      details,status := "indistinguishable",code := 3,
      text := s!"The available requests cannot separate {files hs}. Add a distinguishing request or compare the written rules."}
  let row := questions[i]!
  let mut options := #[]
  let fact := distinguishing row hs
  let prompt := fact.getD "complete reply"
  let label := if row.origin.isSome then "Generated question" else s!"Line {row.line}"
  let mut messages := #[s!"{label}. What is the {prompt} for {row.request.compress}?"]
  for group in partition row.classes hs do
    let reply := row.replies[group.head!]!
    let answer := (fact.bind fun key => (project reply key).map fun v =>
      Json.mkObj [(key,v)]).getD reply
    let option := Json.mkObj [("reply",reply),("files",toJson (files group)),
      ("worstCaseRemaining",toJson table[group]!.depth)]
    options := options.push (if fact.isSome then option.setObjVal! "suggestedAnswer" answer else option)
    messages := messages.push s!"  {files group} give {answer.compress}"
  messages := messages.push s!"At most {best.depth} question(s), including this one, to separate the distinct behaviours on these requests."
  unless aliases.isEmpty do messages := messages.push s!"Still indistinguishable: {aliases}"
  let origin := match row.origin with
    | none => ("inputLine",toJson row.line)
    | some v => ("generatedBy",v)
  return {
    status := "ask",text := String.intercalate "\n" messages.toList,
    details := details.mergeObj <| Json.mkObj [origin,("suggestedFact",toJson fact),
      ("request",row.request),("possibleReplies",.arr options)]}

private def parse (candidates : Array Candidate) (panel : String) : Check (Array Row × Array Json) := do
  let mut rows := #[]
  let mut requirements := #[]
  for (raw,i) in (panel.splitOn "\n").zipIdx 1 do
    if raw.trimAscii.isEmpty then continue
    if rows.size + requirements.size ≥ 128 then throw "inconclusive: ask supports at most 128 lines"
    let v ← (Json.parse raw).mapError fun e => s!"line {i}: {e}"
    if (v.getObjVal? "requirement").isOk then
      fieldsOnly v ["requirement","provenance"]
      let text : String ← readAs v "requirement"
      if text.trimAscii.isEmpty then throw s!"line {i}: empty requirement"
      provenance (← v.getObjVal? "provenance")
      requirements := requirements.push (v.setObjVal! "line" (toJson i))
      continue
    let row ← (evaluate candidates i v).mapError fun why =>
      if why.startsWith "inconclusive:" then s!"inconclusive: line {i}:{why.dropPrefix "inconclusive:"}"
      else s!"line {i}: {why}"
    rows := rows.push row
  return (rows,requirements)

def run (candidates : Array Candidate) (panel : String) (auto := false) : IO Result := do
  let (input,requirements) ← IO.ofExcept (parse candidates panel)
  let mut rows := input
  let finish := fun rs skipped =>
    compareEvidence candidates input (report candidates rs requirements auto skipped)
  if !auto then
    if rows.isEmpty then throw <| IO.userError "ask needs at least one request"
    return finish rows #[]
  let survivors := filterBy (List.range candidates.size) rows
  let mut skipped := #[]
  for i in survivors do
    for j in survivors do
      if j ≤ i then continue
      let some a := candidates[i]? | continue
      let some b := candidates[j]? | continue
      let split := fun (r : Row) => r.classes[i]! != r.classes[j]!
      if rows.any split then continue
      let pair := Json.mkObj [("files",toJson [a.file,b.file])]
      if rows.size + requirements.size ≥ 128 then
        skipped := skipped.push (pair.setObjVal! "reason" (toJson "panel limit"))
        continue
      let probes ← try discover a b catch e =>
        skipped := skipped.push (pair.setObjVal! "reason" (toJson e.toString))
        continue
      for q in probes do
        let question := Json.mkObj [("request",q.request)]
        let .ok r := evaluate candidates 0 question | continue
        if !split r then continue
        let origin := pair.mergeObj (question.setObjVal! "method" (toJson q.method))
        let origin := if q.steps.isEmpty then origin else origin.setObjVal! "steps" (.arr q.steps)
        rows := rows.push {r with origin := some origin}
        break
      unless rows.any split do
        skipped := skipped.push (pair.setObjVal! "reason" (toJson "no common distinguishing request found"))
  return finish rows skipped

end Fox.CLI.Ask
