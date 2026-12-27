import Fox.Check
import Lean.Data.Json

/- An executable counterexample is an input to replay. It contains no
   generated code and preserves the scale of every observed number. -/
namespace Fox.Repro
open Lean (Json toJson)
open System (FilePath)

structure Options where
  dir : FilePath
  redact : Bool := false

structure Failure where
  line : Nat
  event : Nat
  reason : String
  raw : Json

structure Bundle where
  dir : FilePath
  cases : Array Json
  redacted : Bool

instance : Lean.ToJson Bundle where
  toJson b := Json.mkObj [("directory",toJson b.dir.toString),("cases",.arr b.cases),
    ("redactedKeys",toJson b.redacted)]

-- Json.compress normalizes 42.00 to 42. Preserve the mantissa and
-- exponent accepted by the log reader, including for nested requests.
private partial def encode : Json → String
  | .num n =>
    if n.exponent > 128 then s!"{n.mantissa}e-{n.exponent}"
    else Diagnostic.fixedDecimal n.mantissa n.exponent
  | .arr xs => "[" ++ String.intercalate "," (xs.toList.map encode) ++ "]"
  | .obj xs =>
    let fields := xs.toList.map fun (k,v) => (toJson k).compress ++ ":" ++ encode v
    "{" ++ String.intercalate "," fields ++ "}"
  | x => x.compress

def keyFields (m : Program) (schema : Schema) (port : String) : List String :=
  ((schema.lookup port).getD []).filterMap fun (name,ty) =>
    if m.types.lookup ty == some .key then some name else none

-- Keys, delivery IDs, and receipt references use one injective renaming
-- per case. Leave choice labels, roles, port names and numeric data alone.
abbrev Fields := Bool → String → Check (List String)

private def rename (stem : String) (keys : Std.HashMap String String) (data : Json) (names : List String) :
    Json × Std.HashMap String String := Id.run do
  let mut out := data
  let mut seen := keys
  for name in names do
    let .str value := data.getObjValD name | continue
    let replacement := seen.getD value s!"{stem}{seen.size+1}"
    seen := seen.insert value replacement
    out := out.setObjVal! name (toJson replacement)
  return (out,seen)

private def mask (line : Nat) (raw : Json) (fields : Fields) (sources : List String) : Check Json := do
  -- Pick a namespace disjoint from recorded strings and quoted literals.
  let reserved := encode raw :: sources
  let mut stem := s!"K{line}_"
  for _ in [:129] do
    if !reserved.any (·.contains ("\"" ++ stem)) then break
    stem := stem ++ "_"
  if reserved.any (·.contains ("\"" ++ stem)) then throw "cannot find unused replacement keys"
  let (out,known) := rename stem {} raw ["key"]
  let mut keys := known
  let mut events := #[]
  for e in ← (← raw.getObjVal? "events").getArr? do
    let (row,seen) := rename stem keys e ["id","delivery"]
    keys := seen
    let mut event := row
    if let .ok data := row.getObjVal? "fields" then
      let (updated,more) := rename stem keys data (← fields false (← (← row.getObjVal? "name").getStr?))
      keys := more
      event := event.setObjVal! "fields" updated
    if let .arr ws := row.getObjValD "requests" then
      let mut work := #[]
      for w in ws do
        let mut request := w
        if let .ok data := w.getObjVal? "fields" then
          let (updated,more) := rename stem keys data (← fields true (← (← w.getObjVal? "port").getStr?))
          keys := more
          request := request.setObjVal! "fields" updated
        work := work.push request
      event := event.setObjVal! "requests" (.arr work)
    events := events.push event
  return out.setObjVal! "events" (.arr events)

-- Input clocks in a process log are absolute. Flow delays are relative
-- to the last commit of the same case. A removed blocked attempt never
-- advances the clock. All events before the first disagreement matched.
private def project (raw : Json) (events : Array Json) (keep : Array Nat) (flow : Bool) : Check Json := do
  let mut rows := #[]
  let mut elapsed : Std.HashMap Nat Nat := {}
  for e in events, i in [:events.size] do
    let retained := keep[rows.size]? == some i
    if !flow then
      if retained then rows := rows.push e
      continue
    let k ← (← e.getObjVal? "case").getNat?
    let dt ← (← e.getObjVal? "afterMs").getNat?
    let delay := elapsed.getD k 0 + dt
    let committed := e.getObjValD "outcome" == .str "commit"
    if retained then rows := rows.push (e.setObjVal! "afterMs" (toJson delay))
    if committed then elapsed := elapsed.insert k (if retained then 0 else delay)
  return raw.setObjVal! "events" (.arr rows)

-- Keep the observed outcome and emitted ports even if the recorded
-- outcome alone was enough for replay to stop at the failing event.
abbrev Replay := Json → Check (Option (String × Nat × String))

-- Keep the original failing event. Remove chunks, then individual
-- events, restarting after successful deletions. Stop on a fixed budget.
private def reduce (failure : Failure) (run : Replay) (flow : Bool) :
    Check (Json × Array Nat × Nat × Bool × String) := do
  let all ← (← failure.raw.getObjVal? "events").getArr?
  let events := all.extract 0 failure.event
  let mut keep := Array.range events.size
  let mut raw := ← project failure.raw events keep flow
  let some (reason,event,context) ← run raw | throw "inconclusive: original disagreement disappeared"
  unless reason == failure.reason && event == keep.size do
    throw "inconclusive: could not reproduce the original disagreement"
  let mut size := keep.size - 1
  let mut start := 0
  let mut attempts := 0
  -- In each pass there are at most N starting positions and at most
  -- N deletions. The explicit test budget also bounds long histories.
  for _ in [:512] do
    if size == 0 then break
    if start + size ≥ keep.size then
      start := 0
      size := size / 2
      continue
    if attempts ≥ 128 then break
    let trial := keep.extract 0 start ++ keep.extract (start + size) keep.size
    let candidate ← project failure.raw events trial flow
    attempts := attempts + 1
    if (run candidate).toOption == some (some (failure.reason,trial.size,context)) then
      raw := candidate
      keep := trial
      start := 0
    else start := start + 1
  return (raw,keep,attempts,size == 0 || keep.size == 1,context)

-- The reason contains values for request mismatches. Compare the
-- unchanged part after renaming, and recheck the full unmasked reason
-- for every deletion above.
private def category (s : String) := (s.splitOn "expected requests [").headD s

def exportFailures (opts : Options) (source : String) (deps : List String) (mapping : String)
    (failures : List Failure) (run : Replay) (fields : Fields) (flow exact strict : Bool) :
    IO (Option Bundle) := do
  if failures.isEmpty then return none
  if ← opts.dir.pathExists then throw <| IO.userError s!"refusing to overwrite {opts.dir}"
  let mut lines := #[]
  let mut entries := #[]
  for failure in failures.mergeSort (fun a b => a.line ≤ b.line) do
    let (raw,keep,attempts,minimal,context) ← IO.ofExcept (reduce failure run flow)
    let out ← if opts.redact then IO.ofExcept (mask failure.line raw fields (source :: deps)) else pure raw
    let line := encode out
    let parsed ← IO.ofExcept (Json.parse line)
    unless parsed == out do throw <| IO.userError "inconclusive: replay serialization changed an input"
    let some (reason,event,observed) ← IO.ofExcept (run parsed)
      | throw <| IO.userError "inconclusive: exported case no longer fails"
    unless event == keep.size && observed == context && (if opts.redact then category reason == category failure.reason
        else reason == failure.reason) do
      throw <| IO.userError "inconclusive: exported case fails for a different reason"
    lines := lines.push line
    entries := entries.push <| Json.mkObj [("line",toJson lines.size),("originalLine",toJson failure.line),
      ("originalEvent",toJson failure.event),("keptEvents",toJson (keep.map (·+1))),
      ("attempts",toJson attempts),("oneMinimal",toJson minimal)]
  let result := Bundle.mk opts.dir entries opts.redact
  let flags := if exact then " --exact" else if strict then " --strict" else ""
  let cmd := "vowfox replay" ++ flags ++ " model.fox mapping.json failures.jsonl"
  let manifest := Json.mkObj [("command",toJson cmd),("redactedKeys",toJson opts.redact),("cases",.arr entries)]
  -- Only write to a new directory. No input-controlled file names.
  IO.FS.createDirAll (opts.dir.parent.getD ".")
  IO.FS.createDir opts.dir
  try
    IO.FS.writeFile (opts.dir / "model.fox") source
    for (text,i) in deps.eraseDups.zipIdx do
      IO.FS.writeFile (opts.dir / s!"dependency{i+1}.fox") text
    IO.FS.writeFile (opts.dir / "mapping.json") mapping
    IO.FS.writeFile (opts.dir / "failures.jsonl") (String.join (lines.toList.map (· ++ "\n")))
    IO.FS.writeFile (opts.dir / "manifest.json") (manifest.pretty ++ "\n")
  catch e =>
    IO.FS.removeDirAll opts.dir
    throw e
  return some result

end Fox.Repro
