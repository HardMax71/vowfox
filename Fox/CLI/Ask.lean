import Fox.Inquiry.Questions
import Fox.Portable.Call
import Fox.CLI.Output

/- Compare complete replies to independent, repeatable hypothetical requests.
   No live calls, guessed probabilities or conclusions outside this panel. -/
namespace Fox.CLI.Ask
open Lean (toJson Json)
open Inquiry Recorded

structure Candidate where
  file : String
  policy : Portable.Policy

private structure Row where
  line : Nat
  request : Json
  replies : Array Json
  classes : Column
  matchesObserved : Option Group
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

private def evaluate (candidates : Array Candidate) (line : Nat) (text : String) : Check Row := do
  let row ← Json.parse text
  fieldsOnly row ["request","observed"]
  let request ← row.getObjVal? "request"
  -- Checkpoint metadata identifies a particular source even when the
  -- candidates make identical decisions on every supplied input.
  let fields ← request.getObj?
  if fields.contains "scope" || fields.contains "checkpoint" then
    throw "ask needs journal or flow history without scope or checkpoint"
  let observed : Option Json ← observation row "observed"
  let replies ← candidates.mapM fun c =>
    (c.policy.decide request).mapError fun why =>
      let message := why.dropPrefix "inconclusive:"
      let kind := if why.startsWith "inconclusive:" then "inconclusive: " else ""
      s!"{kind}{c.file}: {message}"
  if let some reply := observed then
    let some exampleReply := replies[0]? | throw "ask needs candidate policies"
    fullReply exampleReply reply
  let classes := replies.map fun reply => replies.idxOf reply
  let matchesObserved := observed.map fun reply =>
    (List.range candidates.size).filter (fun h => replies[h]! == reply)
  return {line,request,replies,classes,matchesObserved}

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

private def report (candidates : Array Candidate) (rows : Array Row) : Result := Id.run do
  let names := candidates.map (·.file)
  let files := fun (g : Group) => g.map (fun h => names[h]!)
  let all := List.range candidates.size
  let hs := filterBy all rows
  let base := Json.mkObj [("scope",toJson "supplied requests"),("certified",toJson false),
    ("survivors",toJson (files hs)),("observations",toJson (rows.filter (·.matchesObserved.isSome)).size)]
  if hs.isEmpty then
    let lines := conflict all rows
    return {
      status := "contradiction",code := 1,
      text := s!"No candidate matches lines {lines} together. Check the full raw replies and the candidate list.",
      details := base.setObjVal! "conflictLines" (toJson lines)}
  let questions := rows.filter (·.matchesObserved.isNone)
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
      text := s!"The supplied requests cannot separate {files hs}. Add a distinguishing request or compare the written rules."}
  let row := questions[i]!
  let mut options := #[]
  let mut messages := #[s!"Line {row.line}: what is the complete reply to {row.request.compress}?"]
  for group in partition row.classes hs do
    let reply := row.replies[group.head!]!
    options := options.push <| Json.mkObj [("reply",reply),("files",toJson (files group)),
      ("worstCaseRemaining",toJson table[group]!.depth)]
    messages := messages.push s!"  {files group} give {reply.compress}"
  messages := messages.push s!"At most {best.depth} question(s), including this one, to separate the distinct behaviours on these requests."
  unless aliases.isEmpty do messages := messages.push s!"Still indistinguishable: {aliases}"
  return {
    status := "ask",text := String.intercalate "\n" messages.toList,
    details := details.mergeObj <| Json.mkObj [("inputLine",toJson row.line),
      ("request",row.request),("possibleReplies",.arr options)]}

def run (candidates : Array Candidate) (panel : String) : Check Result := do
  let mut rows := #[]
  for (raw,i) in (panel.splitOn "\n").zipIdx 1 do
    if raw.trimAscii.isEmpty then continue
    if rows.size ≥ 128 then throw "inconclusive: ask supports at most 128 requests"
    let row ← (evaluate candidates i raw).mapError fun why =>
      if why.startsWith "inconclusive:" then s!"inconclusive: line {i}:{why.dropPrefix "inconclusive:"}"
      else s!"line {i}: {why}"
    rows := rows.push row
  if rows.isEmpty then throw "ask needs at least one request"
  return report candidates rows

end Fox.CLI.Ask
