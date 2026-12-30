import Fox.Recorded.Repro
import Fox.Check
import Fox.Check.Branch
import Fox.Application.Generate
import Lean.Data.Json

/- The importer is diagnostic. Its successful examples are plain Fox and
   must pass the ordinary checker before they can be used as evidence. -/
namespace Fox.Recorded
open Lean (Json FromJson fromJson?)

structure Mapping where
  label : String
  port : String
  expect : String := "commit"
  deriving Inhabited

structure Config where
  ties : String
  missing : String
  events : Array Mapping
  caseField : Option String := none

structure Request where
  port : String
  fields : Json := Json.mkObj []

structure Entry where
  atMs : Nat
  name : String
  fields : Json := Json.mkObj []
  delivery : Option String := none
  requests : Option (List Request) := none
  outcome : Option String := none
  id : Option String := none
  revision : Option Nat := none
  deriving Inhabited

structure Trace where
  key : String
  events : Array Entry
  weight : Nat := 1


def fieldsOnly (j : Json) (names : List String) : Check Unit := do
  for (k,_) in (← j.getObj?).toList do
    unless names.contains k do throw s!"unexpected field {k}"

def readAs [FromJson α] (j : Json) (k : String) : Check α := do
  fromJson? (← j.getObjVal? k)

def fallback [FromJson α] (j : Json) (k : String) (defaultValue : α) : Check α := do
  if (← j.getObj?).contains k then readAs j k else pure defaultValue

-- Missing observations and explicit JSON null have different meanings.
def observation [FromJson α] (j : Json) (k : String) : Check (Option α) := do
  if (← j.getObj?).contains k then some <$> readAs j k else pure none

instance : FromJson Mapping where
  fromJson? j := do
    fieldsOnly j ["label","port","expect"]
    return ⟨← readAs j "label", ← readAs j "port", ← fallback j "expect" "commit"⟩

instance : FromJson Config where
  fromJson? j := do
    fieldsOnly j ["ties","missing","events","caseField"]
    return ⟨← readAs j "ties", ← readAs j "missing", ← readAs j "events",
      ← fallback j "caseField" none⟩

instance : FromJson Request where
  fromJson? j := do
    fieldsOnly j ["port","fields"]
    return ⟨← readAs j "port", ← fallback j "fields" (Json.mkObj [])⟩

instance : FromJson Entry where
  fromJson? j := do
    fieldsOnly j ["atMs","name","fields","delivery","requests","outcome","id","revision"]
    return ⟨← readAs j "atMs", ← readAs j "name", ← fallback j "fields" (Json.mkObj []),
      ← fallback j "delivery" none, ← observation j "requests", ← observation j "outcome",
      ← observation j "id", ← observation j "revision"⟩

instance : FromJson Trace where
  fromJson? j := do
    fieldsOnly j ["key","events","weight"]
    return ⟨← readAs j "key", ← readAs j "events", ← fallback j "weight" 1⟩

def journaled (m : Program) := m.annotations.any (·.kind == "journal")
private def adjustment (port : String) := ["amend","correct","reverse"].contains port

private def journalRefusal (port value : String) :=
  ["reject Duplicate","reject ConflictingId","reject StaleRevision"].contains value ||
  (adjustment port && (["reject Unauthorized","reject NotPending","reject InvalidBalance"].contains value ||
    (port != "reverse" && value == "reject Unchanged") ||
    (port != "amend" && ["reject UnknownReceipt","reject ReversedReceipt"].contains value)))

private def checkOutcome (m : Program) (port value : String) : Check Unit := do
  unless (port == "undo" && value == "reject NothingToUndo") ||
      (journaled m && journalRefusal port value) ||
      (port == "wake" && value == "idle") ||
      ((m.states.lookup value).isSome && value != "fresh") ||
      (value.startsWith "reject " && port != "wake" &&
        m.routes.any (fun r => r.event == port && r.rules.any (fun b =>
          match b.result with
          | .reject code => value == "reject " ++ code
          | _ => false))) do throw s!"unknown outcome {value} for {port}"

private def expectedOutcome (m : Program) (rule : Mapping) (row : Entry) : Check String := do
  if rule.expect == "recorded" then
    let some value := row.outcome | throw s!"missing outcome for {rule.label}"
    checkOutcome m rule.port value
    return value
  if row.outcome.isSome then throw s!"unexpected outcome for fixed mapping {rule.label}"
  return rule.expect

def validate (m : Program) (cfg : Config) : Check Unit := do
  unless ["ordered","exclude"].contains cfg.ties do throw "ties must be ordered or exclude"
  unless ["error","exclude"].contains cfg.missing do throw "missing must be error or exclude"
  if let some f := cfg.caseField then
    unless (m.fixed.lookup f).bind (fun t => m.types.lookup t) == some .key do
      throw "caseField must name a fixed key"
  if cfg.events.isEmpty then throw "missing event mappings"
  let mut labels := []
  for rule in cfg.events do
    if rule.label.isEmpty || labels.contains rule.label then throw s!"empty or duplicate label {rule.label}"
    labels := rule.label :: labels
    unless (m.events.lookup rule.port).isSome || (rule.port == "wake" && !journaled m) ||
        (rule.port == "undo" && m.annotations.any (·.kind == "undo")) ||
        (adjustment rule.port && journaled m) do
      throw s!"unknown mapped port {rule.port}"
    unless rule.expect == "commit" || rule.expect == "recorded" do
      checkOutcome m rule.port rule.expect

abbrev Keys := List (Int × String)

-- Use the JSON library's exact mantissa and exponent. A value with the
-- wrong scale must never be silently interpreted as a count of minor units.
private def decode (field : String) (dom : Node) (x : Json) : Check Int := do
  if dom.has "|" then
    let label ← x.getStr?
    let some i := dom.names.idxOf? label | throw s!"unknown choice {label} for {field}"
    return i
  let some bound := Decimal.literal (dom.word 2) | throw "invalid decimal bound"
  let n ← x.getNum?
  unless n.exponent == bound.exponent do throw s!"wrong decimal scale for {field}"
  return n.mantissa

def quotedKey (field text : String) : Check String := do
  unless !text.isEmpty && text.toList.all (fun c => c.isAlphanum || "_@.-".toList.contains c) do
    throw s!"invalid key in {field}"
  return "\"" ++ text ++ "\""

/-- Render the wire type only when a request fails. Nominal names alone
    don't tell a client whether to send a JSON string or number. -/
def expectedField (types : Table Node) (m : Program) (ty : String) : String := Id.run do
  if ty == Boolean.storage then return "Bool (true, false, 0 or 1)"
  if let some dom := types.lookup ty then
    if dom.has "|" then return ty ++ " (one of " ++ String.intercalate ", " dom.names ++ ")"
    if let some n := Decimal.literal (dom.word 2) then
      let range := if (dom.word 2).length + (dom.word 4).length ≤ 80 then
        s!" from {dom.word 2} through {dom.word 4}" else ""
      return s!"{ty} (decimal{range} with {n.exponent} fractional digits)"
  match m.types.lookup ty with
  | some .key => return s!"{ty} (nonempty key string using ASCII letters, digits or _@.-)"
  | some .instant => return s!"{ty} (integer milliseconds from 0 to 9223372036854775807)"
  | some (.number lo hi) => return s!"{ty} (integer {lo} through {hi})"
  | none => return ty

private def decodeField (types : Table Node) (m : Program) (seen : Keys) (port : String)
    (raw : Json) (field ty : String) : Check (Int × Keys) := do
  let x ← raw.getObjVal? field
  let d := (m.types.lookup ty).get!
  let mut keys := seen
  let v ← if let some dom := types.lookup ty then decode field dom x else match d with
    | .key => do
      let quoted ← quotedKey s!"{port}.{field}" (← x.getStr?)
      let id := keyValue quoted
      keys := (id,quoted) :: keys
      pure id
    | .number 0 1 =>
      if ty == Boolean.storage && x.getBool?.isOk then
        pure (if ← x.getBool? then 1 else 0)
      else Int.ofNat <$> x.getNat?
    | _ => Int.ofNat <$> x.getNat?
  unless (d.bounds (.num v)).holds [] do throw s!"out of domain {port}.{field}"
  return (v,keys)

def messageAt (types : Table Node) (m : Program) (keys : Keys) (schema : Schema)
    (port : String) (raw : Json) (path : Option String) : Check (Record × Keys) := do
  let some fields := schema.lookup port | throw s!"unknown port {port}"
  let obj ← raw.getObj?.mapError fun err => match path with
    | none => err
    | some p => s!"{p} in {port} expects an object"
  unless obj.size == fields.length do
    if let some path := path then
      if let some (name,ty) := fields.find? (fun (name,_) => !obj.contains name) then
        throw s!"missing {path}.{name} for {port}, expected {expectedField types m ty}"
      throw s!"unexpected field in {path} for {port}, expected [{String.intercalate ", " (fields.map Prod.fst)}]"
    throw s!"wrong fields for {port}"
  let mut args := []
  let mut seen := keys
  for (field,ty) in fields do
    let (v,more) ← (decodeField types m seen port raw field ty).mapError fun err =>
      match path with
      | none => err
      | some p => s!"{p}.{field} in {port} expects {expectedField types m ty}"
    seen := more
    args := args ++ [(field,Expr.num v)]
  return (⟨port,args⟩,seen)

def message (types : Table Node) (m : Program) (keys : Keys) (schema : Schema) (port : String) (raw : Json) :
    Check (Record × Keys) :=
  messageAt types m keys schema port raw none

private def render (m : Program) (keys : Keys) (schema : Schema) (r : Record)
    (format : Display := {}) : String := Id.run do
  let fs := (schema.lookup r.tag).getD []
  let args := r.fields.map fun (name,x) =>
    let v := x.val []
    let value := match (fs.lookup name).bind (fun t => m.types.lookup t) with
      | some .key => (keys.lookup v).getD "unknownKey"
      | some .instant => s!"{v}ms"
      | _ => format.field r.tag name v
    name ++ " = " ++ value
  return r.tag ++ if args.isEmpty then "" else "(" ++ String.intercalate ", " args ++ ")"

private def describe (m : Program) (keys : Keys) : Answer → String
  | .reject reason => "reject " ++ reason
  | .commit s ws => render m keys m.states s ++
      String.join (ws.map fun w => " emit " ++ render m keys m.sinks w)

private def outcome : Answer → String
  | .reject name => "reject " ++ name
  | .commit s _ => s.tag

private def command (types : Table Node) (m : Program) (keys : Keys) (port : String)
    (row : Entry) : Check (Journal.Command × Keys) := do
  if journaled m then
    let some id := row.id | throw "missing journal id"
    discard <| quotedKey "id" id
    if row.revision.isNone then throw "missing journal revision"
  else if row.id.isSome || row.revision.isSome then
    throw "id and revision require a journal"
  if adjustment port then
    fieldsOnly row.fields (match port with
      | "amend" => ["actor","amount"]
      | "reverse" => ["actor","receipt"]
      | _ => ["actor","receipt","amount"])
    let actor ← readAs row.fields "actor"
    unless m.events.any (fun (tag,_) => tag.startsWith (actor ++ ".")) do
      throw s!"unknown authority {actor}"
    let receipt ← if port == "amend" then pure ""
      else do quotedKey "receipt" (← readAs row.fields "receipt")
    let amount ← if port == "reverse" then pure 0 else readAs row.fields "amount"
    return (.adjust port actor receipt amount,keys)
  let inputs := ("wake",[]) :: ("undo",[]) :: m.events
  let (e,seen) ← message types m keys inputs port row.fields
  return (.ordinary e,seen)

private def describeCommand (m : Program) (keys : Keys) : Journal.Command → String
  | .ordinary e => render m keys m.events e
  | .adjust kind actor target amount =>
    let receipt := if kind == "amend" then "" else " " ++ target
    let qty := if kind == "reverse" then "" else s!" to {amount}"
    s!"{kind}{receipt} by {actor}{qty}"

structure Observation where
  steps : List String := []
  mismatch : Option String := none
  retries : Nat := 0
  failedEvent : Option Nat := none
  hits : Branch.Hits := {}
  context : List (String × List String) := []
  deriving Inhabited

private def compareTrace (journal : Option Journal.Spec) (m : Program) (cfg : Config) (trace : Trace) (types : Table Node := [])
    (coverage := false) : Check Observation := do
  if trace.events.isEmpty then throw "missing events"
  let mut prev := none
  let mut fields := []
  let mut keys := []
  let mut deliveries : Table (Journal.Command × Option String × Option Nat × String) := []
  let mut retries := 0
  -- Validate the complete projection before attributing a process deviation.
  for row in trace.events do
    if let some time := prev then
      if row.atMs < time then throw "events out of order"
      if cfg.ties == "exclude" && row.atMs == time then throw "tied timestamps"
    prev := some row.atMs
    let some rule := cfg.events.find? (·.label == row.name) | throw s!"unmapped event {row.name}"
    let decision ← expectedOutcome m rule row
    let (cmd,seen) ← command types m keys rule.port row
    keys := seen
    let mut work := #[]
    for request in row.requests.getD [] do
      let (w,seen) ← message types m keys m.sinks request.port request.fields
      work := work.push w
      keys := seen
    if let some id := row.delivery then
      if id == "" || rule.port == "wake" then throw "invalid delivery ID"
    fields := (row,decision,rule.port,cmd,row.requests.map (fun _ => work.toList)) :: fields
  let mismatch := fun (expected observed : List Record) =>
    let format := Diagnostic.displayFields m.sinks types
    let showWork := fun (ws : List Record) =>
      "[" ++ String.intercalate ", " (ws.map fun w => render m keys m.sinks w format) ++ "]"
    s!"expected requests {showWork expected}, observed {showWork observed}"
  let mut frame : Frame Record := ⟨{tag := "fresh"},[]⟩
  let mut book : Journal.Book := {}
  let mut entered := 0
  let mut steps := []
  let mut hits : Branch.Hits := {}
  for (row,decision,port,cmd,expected) in fields.reverse, i in [:trace.events.size] do
    let now := row.atMs
    let mut stage := if journal.isSome then book.state.tag else frame.current.tag
    let id := "\"" ++ row.id.getD "" ++ "\""
    let rev := row.revision.getD 0
    let position := if journal.isSome then s!"{id} at {rev}" else s!"at {now}ms"
    let prefixLine := s!"  {position} {describeCommand m keys cmd}"
    if let some field := cfg.caseField then
      if let .ordinary e := cmd then
        if (e.fields.lookup field).isSome then
          if (← row.fields.getObjVal? field) != .str trace.key then
            return ⟨(prefixLine :: steps).reverse,
              some s!"{stage} / {port}, {field} disagrees with case key",retries,some (i+1),{},[]⟩
    if let some delivery := row.delivery then
      let content := (cmd,row.id,row.revision,decision)
      if let some old := deliveries.lookup delivery then
        if old != content then
          return ⟨(prefixLine :: steps).reverse,
            some s!"{stage} / {port}, delivery ID reused with different content",retries,some (i+1),{},[]⟩
        retries := retries + 1
        if let some ws := expected then
          unless ws.isEmpty do
            return ⟨(prefixLine :: steps).reverse,
              some s!"{stage} / {port}, duplicate delivery, {mismatch ws []}",retries,some (i+1),{},[]⟩
        continue
      deliveries := (delivery,content) :: deliveries
    let mut answers : List Answer := []
    if let some j := journal then
      let (d,next) ← Journal.submitChecked m j book id rev cmd
      -- Journal.submit handles repeats, stale revisions and corrections
      -- without entering a Fox handler.
      if coverage && (book.accepted.lookup id).isNone && rev == book.accepted.length then
        if let .ordinary e := cmd then
          hits := hits.insert (← Branch.hit m book.state e d)
      book := next
      answers := [d]
    else
      let .ordinary e := cmd | throw "adjustment requires a journal"
      if (m.timers.lookup stage).any (now - entered > ·) then
        let d ← decideStep m frame.current {tag := "after"}
        if coverage then hits := hits.insert (← Branch.hit m frame.current {tag := "after"} d)
        frame := applyResult frame false d
        stage := frame.current.tag
        entered := now
        answers := [d]
      if port == "undo" then
        answers := answers ++ [undoAnswer frame]
        frame := undo frame
      else if port != "wake" then
        let d ← decideStep m frame.current e
        if coverage then hits := hits.insert (← Branch.hit m frame.current e d)
        frame := applyResult frame (← m.route stage port).reversible d
        answers := answers ++ [d]
      if frame.current.tag != stage then entered := now
    let observed := (answers.getLast?.map outcome).getD "idle"
    let work := answers.flatMap Result.work
    let result := if answers.isEmpty then "idle" else String.intercalate " then " (answers.map (describe m keys))
    let line := s!"{prefixLine} -> {result}"
    steps := line :: steps
    let failure := fun (reason : String) =>
      let context := answers.map fun d => (outcome d,(Result.work d).map (·.tag))
      Observation.mk steps.reverse (some s!"{stage} / {port}, {reason}") retries (some (i+1)) {} context
    if decision != observed && !(decision == "commit" && observed != "idle" &&
        !observed.startsWith "reject ") then
      return failure s!"expected {decision}, observed {observed}"
    if let some ws := expected then
      unless ws == work do
        return failure (mismatch ws work)
  return {steps := steps.reverse, retries, hits}

def observe (m : Program) (cfg : Config) (trace : Trace) (types : Table Node := []) : Check Observation := do
  validate m cfg
  compareTrace (← Journal.resolve m (← Duty.collect m)) m cfg trace types

structure Witness where
  weight : Nat
  steps : List String
  logLine : Nat
  event : Option Nat
  raw : Option Json := none
  deriving Inhabited

structure Summary where
  matched : Nat := 0
  deviations : Nat := 0
  skipped : Nat := 0
  retries : Nat := 0
  reasons : Table Witness := []
  hits : Branch.Hits := {}
  examples : Array String := #[]
  unobserved : Nat := 0
  deriving Inhabited

def Summary.failures (s : Summary) : List Repro.Failure :=
  s.reasons.filterMap fun (reason,w) => do
    return ⟨w.logLine,← w.event,reason,← w.raw⟩

def count (s : Summary) (label : String) (weight : Nat) (path : List String) (logLine : Nat)
    (event : Option Nat := none) (raw : Option Json := none) : Summary :=
  let current : Witness := ⟨0,path,logLine,event,raw⟩
  let prev := (s.reasons.lookup label).getD current
  let shortest := if event.getD path.length < prev.event.getD prev.steps.length then current else prev
  let witness := {shortest with weight := prev.weight + weight}
  {s with reasons := (label,witness) :: s.reasons.filter (·.1 != label)}

def collect (m : Program) (cfg : Config) (file : System.FilePath) (types : Table Node := [])
    (exact := false) (coverage := false) (retain := false) : IO Summary := do
  IO.ofExcept (validate m cfg)
  if exact then
    for rule in cfg.events do
      if rule.expect == "commit" then
        throw <| IO.userError s!"--exact needs a specific outcome or recorded for {rule.label}"
  let journal ← IO.ofExcept (do Journal.resolve m (← Duty.collect m))
  let mut totals : Summary := {}
  let mut seen : Std.HashSet String := {}
  let mut samples : Std.HashSet String := {}
  let mut n := 0
  let stream ← IO.FS.Handle.mk file .read
  repeat
    let row ← stream.getLine
    if row.isEmpty then break
    n := n+1
    let raw ← IO.ofExcept ((Json.parse row).mapError fun msg => s!"log line {n}: {msg}")
    let trace : Trace ← IO.ofExcept ((fromJson? raw).mapError fun msg => s!"log line {n}: {msg}")
    if trace.key.isEmpty || seen.contains trace.key || trace.weight == 0 then
      throw <| IO.userError s!"log line {n}: duplicate or empty case key, or zero weight"
    if exact then
      for row in trace.events, i in [:trace.events.size] do
        if row.requests.isNone then
          throw <| IO.userError s!"log line {n}, event {i+1}: --exact needs requests, use [] for no work"
    seen := seen.insert trace.key
    let weight := trace.weight
    match compareTrace journal m cfg trace types coverage with
    | .error msg =>
      if cfg.missing == "error" && msg != "tied timestamps" then
        throw <| IO.userError s!"log line {n}: {msg}"
      totals := count {totals with skipped := totals.skipped + weight} ("excluded " ++ msg) weight [] n
    | .ok r =>
      totals := {totals with retries := totals.retries + weight * r.retries}
      if let some reason := r.mismatch then
        totals := count {totals with deviations := totals.deviations + weight} reason weight r.steps n r.failedEvent
          (if retain then some raw else none)
      else
        -- Credit only whole matching cases, regardless of case weight.
        if coverage then totals := {totals with hits := totals.hits.union r.hits}
        let missing := trace.events.countP (·.requests.isNone)
        totals := {totals with
          matched := totals.matched + weight
          unobserved := totals.unobserved + weight * missing}
        let sample := String.intercalate "\n" r.steps
        if !samples.contains sample then
          samples := samples.insert sample
          totals := {totals with examples := totals.examples.push sample}
  return totals

structure Comparison where
  summary : Summary
  checksWork : Bool
  strict : Bool
  exported : Option (Nat × String × String) := none
  coverage : Option Branch.Coverage := none
  repro : Option Repro.Bundle := none

def Comparison.exitCode (r : Comparison) : UInt32 :=
  if r.summary.deviations > 0 then 1
  else if r.summary.matched == 0 then 3
  else if r.strict && r.summary.skipped > 0 then 1 else 0

def Comparison.lines (r : Comparison) : List String := Id.run do
  let s := r.summary
  let label := if s.retries == 1 then "delivery" else "deliveries"
  let mut lines := [s!"{s.matched} matched, {s.deviations} disagreed, {s.skipped} excluded, {s.retries} duplicate {label}"]
  for (reason,w) in s.reasons do
    let atEvent := (w.event.map (fun i => s!", event {i}")).getD ""
    lines := lines ++ [s!"{w.weight} × {reason} (log line {w.logLine}{atEvent})"] ++ w.steps
  if let some c := r.coverage then
    lines := lines ++ [s!"matching cases exercised {c.covered.size}/{c.total} explicit branches and {Diagnostic.quantity c.defaults.size "default route"}"]
    lines := lines ++ c.missed.toList.map fun b =>
      s!"  missed line {b.line}: {b.state} / {b.event}, branch {b.index} ({b.kind})"
  if r.checksWork && s.unobserved > 0 then
    lines := lines ++ [s!"warning: no request list recorded for {Diagnostic.quantity s.unobserved "event"} in matching cases"]
  if s.skipped > 0 && s.matched + s.deviations > 0 && !r.strict then
    lines := lines ++ ["warning: replay only covers the included cases"]
  if let some bundle := r.repro then
    lines := lines ++ [s!"{Diagnostic.quantity bundle.cases.size "reproduction"} in {bundle.dir}, see manifest.json"]
  if let some (n,label,dest) := r.exported then
    lines := lines ++ [s!"{n} distinct matching {label} in {dest}"]
  return lines

def Comparison.error? (r : Comparison) : Option String :=
  if r.exitCode == 3 then some "inconclusive: no cases compared"
  else if r.strict && r.summary.skipped > 0 then
    some s!"error[coverage]: replay excluded {Diagnostic.quantity r.summary.skipped "case"} under --strict"
  else none

private def reproduce (m : Program) (cfg : Config) (types : Table Node) (snapshot : Snapshot)
    (mapping : String) (s : Summary) (opts : Repro.Options) (exact strict : Bool) : IO (Option Repro.Bundle) := do
  let journal ← IO.ofExcept (do Journal.resolve m (← Duty.collect m))
  let run : Repro.Replay := fun raw => do
    let r ← compareTrace journal m cfg (← fromJson? raw) types
    return r.mismatch.bind fun msg => r.failedEvent.map (msg,·,(Lean.toJson r.context).compress)
  let fields : Repro.Fields := fun work name => do
    if work then return Repro.keyFields m m.sinks name
    let some rule := cfg.events.find? (·.label == name) | throw s!"unmapped event {name}"
    if adjustment rule.port then return ["receipt"]
    return Repro.keyFields m m.events rule.port
  Repro.exportFailures opts snapshot.source snapshot.libraries mapping s.failures run fields false exact strict

def compareLog (file config log : System.FilePath) (dir : Option System.FilePath)
    (strict exact : Bool) (sink : Diagnostic.Sink := none) (source : Option String := none)
    (coverage := false) (repro : Option Repro.Options := none) : IO Comparison := do
  let src ← match source with
    | some text => pure text
    | none => readSource file
  let (snapshot,checked) ← Diagnostic.withSource file.toString src (sink := sink) do
    let snapshot ← loadSnapshot (file.parent.getD ".") src
    return (snapshot, ← analyzeSnapshot snapshot file.toString (sink := sink))
  let (mapping,cfg) ← Diagnostic.withSource config.toString "" (sink := sink) do
    let text ← readSource config
    return (text,← IO.ofExcept (Json.parse text >>= fromJson? (α := Config)))
  let root ← IO.ofExcept snapshot.surface
  let s ← Diagnostic.withSource log.toString "" (sink := sink) do
    collect checked.program cfg log (Scalar.literalTypes root) exact coverage repro.isSome
  let report := if coverage then some (Branch.coverage checked.program root s.hits) else none
  let bundle ← match repro with
    | none => pure none
    | some opts => reproduce checked.program cfg (Scalar.literalTypes root) snapshot mapping s opts exact strict
  let result : Comparison := ⟨s,!checked.program.sinks.isEmpty,strict || exact,none,report,bundle⟩
  if result.error?.isSome || (exact && result.exitCode != 0) then return result
  if let some out := dir.filter (fun _ => !s.examples.isEmpty) then
    let kind := if journaled checked.program then "history" else "example"
    -- A previous replay or a named contract may already use Recorded1.
    let used := Std.HashSet.ofList (checked.program.annotations.flatMap fun n =>
      n.words ++ (n.one "cancellation").words)
    let mut fixtures := #[]
    let mut i := 1
    for lines in s.examples do
      while used.contains s!"Recorded{i}" do i := i+1
      fixtures := fixtures.push (kind ++ s!" Recorded{i}" ++ " {\n" ++ lines ++ "\n}\n")
      i := i+1
    let (raw,libs) ← IO.ofExcept snapshot.trees
    let notes ← IO.ofExcept (Generate.notes snapshot)
    let base ← if !notes.isEmpty || (raw :: libs).any Boolean.present then do
        let (tree,_) ← IO.ofExcept snapshot.resolve
        IO.ofExcept (Generate.normalize tree checked.program notes)
      else pure src
    let text := base ++ "\n" ++ String.intercalate "\n" fixtures.toList
    let compiled ← IO.ofExcept (Snapshot.compile {snapshot with source := text})
    discard <| IO.ofExcept (do (← plan compiled).traces compiled)
    IO.FS.createDirAll out
    let dest := out / (checked.program.name.replace "." "_" ++ ".replay.fox")
    if ← dest.pathExists then throw <| IO.userError s!"refusing to overwrite {dest}"
    IO.FS.writeFile dest text
    let label := if fixtures.size == 1 then kind else if kind == "history" then "histories" else "examples"
    return {result with exported := some (fixtures.size,label,dest.toString)}
  return result

def run (file config log : System.FilePath) (dir : Option System.FilePath) (strict := false) : IO UInt32 := do
  let result ← compareLog file config log dir strict false
  for line in result.lines do IO.println line
  if let some err := result.error? then
    if result.exitCode == 3 then throw <| IO.userError err
    IO.eprintln err
  return result.exitCode

end Fox.Recorded
