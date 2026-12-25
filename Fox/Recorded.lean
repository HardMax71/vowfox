import Fox.Check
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
  deriving Inhabited

structure Trace where
  key : String
  events : Array Entry
  weight : Nat := 1


private def fieldsOnly (j : Json) (names : List String) : Check Unit := do
  for (k,_) in (← j.getObj?).toList do
    unless names.contains k do throw s!"unexpected field {k}"

private def readAs [FromJson α] (j : Json) (k : String) : Check α := do
  fromJson? (← j.getObjVal? k)

private def fallback [FromJson α] (j : Json) (k : String) (defaultValue : α) : Check α := do
  if (← j.getObj?).contains k then readAs j k else pure defaultValue

-- Missing observations and explicit JSON null have different meanings.
private def observation [FromJson α] (j : Json) (k : String) : Check (Option α) := do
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
    fieldsOnly j ["atMs","name","fields","delivery","requests","outcome"]
    return ⟨← readAs j "atMs", ← readAs j "name", ← fallback j "fields" (Json.mkObj []),
      ← fallback j "delivery" none, ← observation j "requests", ← observation j "outcome"⟩

instance : FromJson Trace where
  fromJson? j := do
    fieldsOnly j ["key","events","weight"]
    return ⟨← readAs j "key", ← readAs j "events", ← fallback j "weight" 1⟩

private def checkOutcome (m : Program) (port value : String) : Check Unit := do
  unless (port == "wake" && value == "idle") ||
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
  if m.annotations.any (fun n => ["journal","undo"].contains n.kind) then
    throw "unsupported replay of journals or undo"
  if let some f := cfg.caseField then
    unless (m.fixed.lookup f).bind (fun t => m.types.lookup t) == some .key do
      throw "caseField must name a fixed key"
  if cfg.events.isEmpty then throw "missing event mappings"
  let mut labels := []
  for rule in cfg.events do
    if rule.label.isEmpty || labels.contains rule.label then throw s!"empty or duplicate label {rule.label}"
    labels := rule.label :: labels
    unless (m.events.lookup rule.port).isSome || rule.port == "wake" do
      throw s!"unknown mapped port {rule.port}"
    unless rule.expect == "commit" || rule.expect == "recorded" do
      checkOutcome m rule.port rule.expect

private abbrev Keys := List (Int × String)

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

private def message (types : Table Node) (m : Program) (keys : Keys) (schema : Schema) (port : String) (raw : Json) :
    Check (Record × Keys) := do
  let some fields := schema.lookup port | throw s!"unknown port {port}"
  let obj ← raw.getObj?
  unless obj.size == fields.length do throw s!"wrong fields for {port}"
  let mut args := []
  let mut seen := keys
  for (field,ty) in fields do
    let x ← raw.getObjVal? field
    let d := (m.types.lookup ty).get!
    let v ← if let some dom := types.lookup ty then decode field dom x else match d with
      | .key => do
        let text ← x.getStr?
        unless !text.isEmpty && text.toList.all (fun c => c.isAlphanum || "_@.-".toList.contains c) do
          throw s!"invalid key in {port}.{field}"
        let quoted := "\"" ++ text ++ "\""
        let id := keyValue quoted
        seen := (id,quoted) :: seen
        pure id
      | .number 0 1 =>
        if ty == Boolean.storage && x.getBool?.isOk then
          pure (if ← x.getBool? then 1 else 0)
        else Int.ofNat <$> x.getNat?
      | _ => Int.ofNat <$> x.getNat?
    unless (d.bounds (.num v)).holds [] do throw s!"out of domain {port}.{field}"
    args := args ++ [(field,Expr.num v)]
  return (⟨port,args⟩,seen)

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

structure Observation where
  steps : List String := []
  mismatch : Option String := none
  retries : Nat := 0
  deriving Inhabited

def observe (m : Program) (cfg : Config) (trace : Trace) (types : Table Node := []) : Check Observation := do
  if trace.events.isEmpty then throw "missing events"
  let mut prev := none
  let mut fields := []
  let mut keys := []
  let mut deliveries : Table (Record × String) := []
  let inputs := ("wake",[]) :: m.events
  let mut retries := 0
  -- Validate the complete projection before attributing a process deviation.
  for row in trace.events do
    if let some time := prev then
      if row.atMs < time then throw "events out of order"
      if cfg.ties == "exclude" && row.atMs == time then throw "tied timestamps"
    prev := some row.atMs
    let some rule := cfg.events.find? (·.label == row.name) | throw s!"unmapped event {row.name}"
    let decision ← expectedOutcome m rule row
    let (e,seen) ← message types m keys inputs rule.port row.fields
    keys := seen
    let mut work := #[]
    for request in row.requests.getD [] do
      let (w,seen) ← message types m keys m.sinks request.port request.fields
      work := work.push w
      keys := seen
    if let some id := row.delivery then
      if id == "" || rule.port == "wake" then throw "invalid delivery ID"
    fields := (row,decision,e,row.requests.map (fun _ => work.toList)) :: fields
  let mismatch := fun (expected observed : List Record) =>
    let format := Diagnostic.displayFields m.sinks types
    let showWork := fun (ws : List Record) =>
      "[" ++ String.intercalate ", " (ws.map fun w => render m keys m.sinks w format) ++ "]"
    s!"expected requests {showWork expected}, observed {showWork observed}"
  let mut state : Record := {tag := "fresh"}
  let mut entered := 0
  let mut steps := []
  for (row,decision,e,expected) in fields.reverse do
    let now := row.atMs
    let prefixLine := s!"  at {now}ms {render m keys m.events e}"
    if let some field := cfg.caseField then
      if (e.fields.lookup field).isSome then
        if (← row.fields.getObjVal? field) != .str trace.key then
          return ⟨(prefixLine :: steps).reverse,
            some s!"{state.tag} / {e.tag}, {field} disagrees with case key",retries⟩
    if let some id := row.delivery then
      if let some old := deliveries.lookup id then
        if old != (e,decision) then
          return ⟨(prefixLine :: steps).reverse,
            some s!"{state.tag} / {e.tag}, delivery ID reused with different content",retries⟩
        retries := retries + 1
        if let some ws := expected then
          unless ws.isEmpty do
            return ⟨(prefixLine :: steps).reverse,
              some s!"{state.tag} / {e.tag}, duplicate delivery, {mismatch ws []}",retries⟩
        continue
      deliveries := (id,e,decision) :: deliveries
    let mut before := ""
    let mut observed := "idle"
    let mut work := []
    if (m.timers.lookup state.tag).any (now - entered > ·) then
      let d ← decideStep m state {tag := "after"}
      observed := outcome d
      state := d.after state
      entered := now
      before := describe m keys d
      work := d.work
    let stage := state.tag
    let mut result := if before.isEmpty then "idle" else before
    if e.tag != "wake" then
      let d ← decideStep m state e
      observed := outcome d
      work := work ++ d.work
      result := (if before.isEmpty then "" else before ++ " then ") ++ describe m keys d
      state := d.after state
      if state.tag != stage then entered := now
    let line := s!"{prefixLine} -> {result}"
    steps := line :: steps
    if decision != observed && !(decision == "commit" && observed != "idle" &&
        !observed.startsWith "reject ") then
      return ⟨steps.reverse,some s!"{stage} / {e.tag}, expected {decision}, observed {observed}",retries⟩
    if let some ws := expected then
      unless ws == work do
        return ⟨steps.reverse,some s!"{stage} / {e.tag}, {mismatch ws work}",retries⟩
  return ⟨steps.reverse,none,retries⟩

structure Summary where
  matched : Nat := 0
  deviations : Nat := 0
  skipped : Nat := 0
  retries : Nat := 0
  reasons : Table (Nat × List String) := []
  examples : Array String := #[]
  unobserved : Nat := 0
  deriving Inhabited

private def count (s : Summary) (label : String) (weight : Nat) (path : List String) : Summary :=
  let (n,witness) := (s.reasons.lookup label).getD (0,path)
  let shortest := if path.length < witness.length then path else witness
  {s with reasons := (label,n+weight,shortest) :: s.reasons.filter (·.1 != label)}

def collect (m : Program) (cfg : Config) (file : System.FilePath) (types : Table Node := []) : IO Summary := do
  IO.ofExcept (validate m cfg)
  let mut totals : Summary := {}
  let mut seen : Std.HashSet String := {}
  let mut samples : Std.HashSet String := {}
  let mut n := 0
  let stream ← IO.FS.Handle.mk file .read
  repeat
    let row ← stream.getLine
    if row.isEmpty then break
    n := n+1
    let trace : Trace ← IO.ofExcept ((Json.parse row >>= fromJson?).mapError fun msg => s!"log line {n}: {msg}")
    if trace.key.isEmpty || seen.contains trace.key || trace.weight == 0 then
      throw <| IO.userError s!"log line {n}: duplicate or empty case key, or zero weight"
    seen := seen.insert trace.key
    let weight := trace.weight
    match observe m cfg trace types with
    | .error msg =>
      if cfg.missing == "error" && msg != "tied timestamps" then
        throw <| IO.userError s!"log line {n}: {msg}"
      totals := count {totals with skipped := totals.skipped + weight} ("excluded " ++ msg) weight []
    | .ok r =>
      totals := {totals with retries := totals.retries + weight * r.retries}
      if let some reason := r.mismatch then
        totals := count {totals with deviations := totals.deviations + weight} reason weight r.steps
      else
        let missing := trace.events.countP (·.requests.isNone)
        totals := {totals with
          matched := totals.matched + weight
          unobserved := totals.unobserved + weight * missing}
        let sample := String.intercalate "\n" r.steps
        if !samples.contains sample then
          samples := samples.insert sample
          totals := {totals with examples := totals.examples.push sample}
  return totals

def run (file config log : System.FilePath) (dir : Option System.FilePath) (strict := false) : IO UInt32 := do
  let src ← readSource file
  let (snapshot,checked) ← Diagnostic.withSource file.toString src do
    let snapshot ← loadSnapshot (file.parent.getD ".") src
    return (snapshot, ← analyzeSnapshot snapshot file.toString)
  let cfg ← Diagnostic.withSource config.toString "" do
    IO.ofExcept (Json.parse (← readSource config) >>= fromJson?)
  let s ← Diagnostic.withSource log.toString "" do
    collect checked.program cfg log (Scalar.literalTypes (← IO.ofExcept snapshot.surface))
  IO.println s!"{s.matched} matched, {s.deviations} disagreed, {s.skipped} excluded, {s.retries} duplicate deliveries"
  for (reason,n,steps) in s.reasons do
    IO.println s!"{n} × {reason}"
    for line in steps do IO.println line
  if !checked.program.sinks.isEmpty && s.unobserved > 0 then
    IO.println s!"warning: no request list recorded for {Diagnostic.quantity s.unobserved "event"} in matching cases"
  if s.skipped > 0 && s.matched + s.deviations > 0 then
    if strict then
      IO.eprintln s!"error[coverage]: replay excluded {Diagnostic.quantity s.skipped "case"} under --strict"
      return 1
    IO.println "warning: replay only covers the included cases"
  if let some out := dir.filter (fun _ => !s.examples.isEmpty) then
    let fixtures := s.examples.mapIdx fun i lines =>
      "example Recorded" ++ toString (i+1) ++ " {\n" ++ lines ++ "\n}\n"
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
    let dest := out / (checked.program.name.replace "." "_" ++ ".replay.vow")
    if ← dest.pathExists then throw <| IO.userError s!"refusing to overwrite {dest}"
    IO.FS.writeFile dest text
    IO.println s!"{fixtures.size} distinct matching examples in {dest}"
  if s.deviations > 0 then return 1
  if s.matched == 0 then throw <| IO.userError "inconclusive: no cases compared"
  return 0
end Fox.Recorded
