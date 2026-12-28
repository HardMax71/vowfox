import Fox.Check.Review
import Lean.Data.Json

namespace Fox.Diagnostic
open Lean (Json toJson)

-- Each command owns its collector. Nested checks report the originating
-- file, including an imported flow participant. Text stays on the IO error.
structure Issue where
  text : String
  data : Json

abbrev Sink := Option (IO.Ref (Array Json))

def raiseMany (sink : Sink) (xs : Array Issue) : IO α := do
  if let some ref := sink then ref.modify (· ++ xs.map Issue.data)
  throw <| IO.userError (String.intercalate "\n\n" (xs.toList.map Issue.text))

def fail (sink : Sink) (x : Issue) : IO α := raiseMany sink #[x]

def fieldsJson (r : Record) : Json :=
  Json.mkObj (r.fields.map fun (name,value) => (name,toJson (value.val [])))

def recordJson (r : Record) : Json :=
  Json.mkObj [("tag",toJson r.tag),("fields",fieldsJson r)]

def answerJson : Answer → Json
  | .reject reason => Json.mkObj [("decision",toJson "reject"),("reason",toJson reason)]
  | .commit state work => Json.mkObj [
    ("decision",toJson "commit"),("state",recordJson state),("requests",toJson (work.map recordJson))]

def inputJson (m : Program) (r : Route) (env : Assignment) : Json :=
  let record (scope tag : String) (schema : Schema) :=
    recordJson ((Record.mk tag (variables scope ((schema.lookup tag).getD []))).evaluate env)
  Json.mkObj [("state",record "state" r.state m.states),("event",record "event" r.event m.events)]

structure Source where
  file : String
  lines : Array String

def source (file text : String) : Source :=
  ⟨file, (text.splitOn "\n").toArray⟩

private def spaces (n : Nat) := String.ofList (List.replicate n ' ')

-- Fox syntax uses ASCII. Expand tabs before computing the caret position.
private def excerpt (src : Source) (line : Nat) (focus label : String) : String × Nat × Nat := Id.run do
  let some raw := src.lines[line-1]? | return ("  --> " ++ src.file,0,0)
  let safe := (raw.replace "\t" "    ").replace "\r" ""
  let text := (safe.map fun c => if c.toNat < 32 then ' ' else c).trimAsciiEnd.toString
  let code := text.trimAsciiStart.toString
  let indent := text.length - code.length
  let (offset, width) := match if focus.isEmpty then [] else code.splitOn focus with
    | [pre,_] => (indent + pre.length, focus.length)
    | _ => (indent, max 1 code.length)
  let gutter := spaces (max 2 (toString line).length)
  let number := spaces (gutter.length - (toString line).length) ++ toString line
  let carets := String.ofList (List.replicate width '^')
  let caption := if label.isEmpty then "" else " " ++ label
  return (s!"{gutter}--> {src.file}:{line}:{offset+1}\n{gutter} |\n{number} | {text}\n{gutter} | {spaces offset}{carets}{caption}",offset+1,width)

def render (src : Source) (title : String) (line : Nat := 0) (focus label : String := "")
    (notes : List String := []) (extra : List (String × Json) := []) : Issue :=
  let (loc,col,width) := if line == 0 then ("  --> " ++ src.file,0,0) else excerpt src line focus label
  let text := String.intercalate "\n" (title :: loc :: notes.map ("   = " ++ ·))
  let level := if title.startsWith "inconclusive[" then "inconclusive" else "error"
  let parts := ((title.dropPrefix (level ++ "[")).toString.splitOn "]: ")
  let data := Json.mkObj ([
    ("severity",toJson level),("code",toJson (parts.headD "input")),
    ("message",toJson (String.intercalate "]: " (parts.drop 1))),("file",toJson src.file),
    ("line",if line > 0 then toJson line else .null),("column",if col > 0 then toJson col else .null),
    ("width",if width > 0 then toJson width else .null),("notes",toJson notes)] ++ extra)
  ⟨text,data⟩

def quantity (n : Nat) (noun : String) := s!"{n} {noun}{if n == 1 then "" else "s"}"

private def splitLine (msg : String) : Nat × String := Id.run do
  let "line" :: n :: rest := msg.splitOn " " | return (0,msg)
  if !n.endsWith ":" then return (0,msg)
  let some line := (n.dropEnd 1).toString.toNat? | return (0,msg)
  return (line, String.intercalate " " rest)

-- Use the lexer so delimiters in comments do not count.
private def unclosed (src : Source) : Option Parser.Token := do
  let ts ← (Parser.tokens Parser.literals src.lines.toList).toOption
  let mut stack := []
  for t in ts do
    if ["{","(","["].contains t.value then stack := t :: stack
    if ["}",")","]"].contains t.value then stack := stack.drop 1
  stack.head?

-- Parser and type errors already carry a line. Keep any subsequent trace intact.
def problem (src : Source) (msg : String) : Issue := Id.run do
  let status := Review.failureStatus msg
  let lines := msg.splitOn "\n"
  let (line,title) := splitLine (((lines.headD "").dropPrefix "inconclusive: ").toString)
  let mut detail := title
  let mut focus := ""
  let mut kind := if status == "failed" then "check" else "input"
  if title == "unexpected <end>" then
    if let some token := unclosed src then
      let close := if token.value == "{" then "}" else if token.value == "(" then ")" else "]"
      return render src s!"error[syntax]: missing `{close}` before the end of the file"
        token.line token.value "opened here"
    detail := "unexpected end of file"
    kind := "syntax"
  else
    for key in ["unexpected ", "invalid token ", "unknown ", "duplicate "] do
      if title.startsWith key then
        let token := (title.dropPrefix key).toString
        if !token.contains " " && !token.isEmpty then
          focus := token
          detail := key ++ "`" ++ token ++ "`"
          if key == "unexpected " || key == "invalid token " then kind := "syntax"
  let level := if status == "inconclusive" then "inconclusive" else "error"
  let issue := render src s!"{level}[{kind}]: {detail}" line focus
  return { issue with text := String.intercalate "\n" (issue.text :: lines.drop 1)
                      data := issue.data.setObjVal! "notes" (toJson (lines.drop 1)) }

def formatted (msg : String) := msg.startsWith "error[" || msg.startsWith "inconclusive["

def formatError (src : Source) (msg : String) : String :=
  if formatted msg then msg else (problem src msg).text

def withSource (file text : String) (action : IO α) (sink : Sink := none) : IO α := do
  if file.isEmpty then return ← action
  try action
  catch err =>
    if formatted err.toString then throw err
    fail sink (problem (source file text) err.toString)

-- Keep redirected output and the playground free of terminal escapes.
private def highlight (msg : String) : String :=
  let style := fun (color value : String) => "\x1b[1;" ++ color ++ "m" ++ value ++ "\x1b[0m"
  String.intercalate "\n" <| (msg.splitOn "\n").map fun line =>
    let trimmed := line.trimAsciiStart
    if line.startsWith "error[" || (trimmed.startsWith "|" && line.contains "^^") then style "31" line
    else if line.startsWith "inconclusive[" then style "33" line
    else if trimmed.startsWith "-->" then style "36" line
    else if trimmed.startsWith "= help:" then style "32" line
    else line

def printError (msg : String) : IO Unit := do
  let color := (← (← IO.getStderr).isTty) && (← IO.getEnv "NO_COLOR").isNone &&
    (← IO.getEnv "TERM") != some "dumb"
  IO.eprintln (if color then highlight msg else msg)

def failure (file : String) (err : IO.Error) : IO UInt32 := do
  let msg := formatError ⟨file, #[]⟩ err.toString
  printError msg
  return if msg.startsWith "inconclusive[" then 3 else 1

def traceError (src : Source) (m : Program) (msg : String) : Issue := Id.run do
  let lines := msg.splitOn "\n"
  let (line,title) := splitLine (lines.headD "")
  let some decl := m.annotations.reverse.find? (·.line ≤ line) | return problem src msg
  unless ["example","history"].contains decl.kind do return problem src msg
  let reason := if title == "example mismatch" then "the rule returned a different result" else title
  let notes := (lines.drop 1).map (fun s => (s.dropPrefix "  = ").toString)
  return render src s!"error[{decl.kind}]: {reason} in `{decl.word 1}`" line "" "" notes

def historyError (src : Source) (m : Program) (msg : String) : Issue := Id.run do
  if Review.failureStatus msg == "inconclusive" then return problem src msg
  let lines := msg.splitOn "\n"
  let title := lines.headD ""
  for decl in m.annotations do
    if !["progress", "contract", "exchange", "cover"].contains decl.kind then continue
    let name := decl.word 1
    if decl.kind == "cover" && title == "unreachable cover " ++ name then
      return render src s!"error[cover]: no sequence from a fresh case satisfies `{name}`" decl.line name
    if !title.startsWith (name ++ ": ") then continue
    let why := (title.dropPrefix (name ++ ": ")).toString
    let why := (why.splitOn " after [").headD why
    let why := if why.startsWith "indefinite silence in " then
      s!"a case can wait forever in `{why.dropPrefix "indefinite silence in "}`"
      else why
    let steps := (lines.drop 1).filter (·.startsWith "    ")
    let notes := steps.zipIdx.map fun (step,i) => s!"step {i+1}: {step.trimAscii}"
    return render src s!"error[{decl.kind}]: {why}" decl.line name "" notes [("trace",toJson steps)]
  return problem src msg

-- Keep the declared scale in both diagnostics and replay logs.
def fixedDecimal (n : Int) (places : Nat) : String :=
  if places == 0 then toString n else
    let digits := toString n.natAbs
    let padded := String.ofList (List.replicate (places+1-digits.length) '0') ++ digits
    (if n < 0 then "-" else "") ++ s!"{padded.dropEnd places}.{padded.takeEnd places}"

-- Solver assignments use minor units and ordinal tags. Present each
-- field at its declared scale and use the label from its original type.
def displayFields (schemas : Schema) (types : Table Node) : Display :=
  {field := fun tag field n => Id.run do
    let some ty := (schemas.lookup tag).bind (·.lookup field) | return toString n
    if ty == Boolean.storage && (n == 0 || n == 1) then return toString (n == 1)
    let some dom := types.lookup ty | return toString n
    if dom.has "|" then
      if n < 0 then return toString n
      return dom.names[n.toNat]?.getD (toString n)
    let some d := Decimal.literal (dom.word 2) | return toString n
    return fixedDecimal n d.exponent}

def display (m : Program) (tree : Node) : Display :=
  displayFields (m.states ++ m.events ++ m.sinks) (Scalar.literalTypes tree)

private def expected (format : Display) (c : Claim) (env : Assignment) : String := Id.run do
  if c.reason != "" then return "reject " ++ c.reason
  if c.forbidden != "" then return "no request to " ++ c.forbidden
  let state := match c.fields with
    | some fs => format.record ((Record.mk c.target fs).evaluate env)
    | none => if c.guarantee == Expr.yes then c.target else c.target ++ " satisfying " ++ Review.expr c.guarantee
  let work := match c.work with
    | some ws => format.work (ws.map (·.evaluate env))
    | none => "any requests"
  return state ++ ", " ++ work

private def input (format : Display) (m : Program) (r : Route) (env : Assignment) : String :=
  let record (scope tag : String) (schema : Schema) :=
    format.record ((Record.mk tag (variables scope ((schema.lookup tag).getD []))).evaluate env)
  let event := if r.event == "after" then
      let ms := (m.timers.lookup r.state).getD 0
      if ms % 86400000 == 0 then s!"after {ms / 86400000}d"
      else if ms % 60000 == 0 then s!"after {ms / 60000}min" else s!"after {ms}ms"
    else record "event" r.event m.events
  record "state" r.state m.states ++ " + " ++ event

private def contractLine (m : Program) (name : String) : Nat :=
  (Review.contractLine m name).getD 0

private def diagnosticLine (unit : Node) (r : Route) (rule : Rule) (index : Nat) :=
  (Review.stage unit r rule index).2

private def branchFocus (src : Source) (line : Nat) : String := Id.run do
  let some raw := src.lines[line-1]? | return ""
  let [guard,_] := raw.splitOn "->" | return ""
  return guard.trimAscii.toString

private def contractHelp (c : Claim) (b : Rule) (env : Assignment) : List String := Id.run do
  if let some [request] := c.work then
    if let .commit target [] := b.result then
      if target.tag == c.target then
        return [s!"help: this branch needs to emit `{request.tag}`"]
  if let .op op a b := b.enabled then
    if ["<=",">="].contains op && a.val env == b.val env then
      return [s!"help: check which branch should handle equality. `{op}` includes it."]
  return []

private def journalError (src : Source) (m : Program) (j : Journal.Spec)
    (state mode : String) (env : Assignment) : Issue := Id.run do
  let decl := (m.annotations.find? (·.kind == "journal")).getD default
  let line := ((decl.find? mode).map Node.line).getD decl.line
  let value := fun k => (env.lookup k).getD 0
  let total := value ("state_" ++ j.qty.total)
  let left := value ("state_" ++ j.qty.left)
  let qty := value "quantity"
  let old := value "receipt"
  let (adjust,newTotal,newLeft) := match mode with
    | "amend" => (s!"set {j.qty.total} to {qty}", qty, left + qty - total)
    | "correct" => (s!"replace a receipt of {old} with {qty}", total, left + old - qty)
    | _ => (s!"reverse a receipt of {old}", total, left + old)
  let fields := fun (t l : Int) => s!"{state}({j.qty.total} = {t}, {j.qty.left} = {l})"
  return render src s!"error[journal]: `{mode}` can break the balance or an invariant of `{j.duty.name}`"
    line mode "" [s!"before: {fields total left}", "change: " ++ adjust,
      s!" after: {fields newTotal newLeft}", s!"other credits: {value "otherCredits"}"]

private def extensionHelp (p : Plan) (r : Route) (b : Rule) (kind name : String) : List String := Id.run do
  if kind == "commitment" then
    let some d := p.duties.find? (·.name == name) | return []
    if let .clock t := d.phase r.state r.event then
      let op := if t.inclusive then ">" else ">="
      return [s!"help: the case becomes overdue when `event.{t.now} {op} state.{t.due}`"]
  if kind == "exchange" then
    let some x := p.exchanges.find? (·.name == name) | return []
    let .commit target ws := b.result | return []
    if let some port := x.cancel then
      if x.pending.contains r.state && !x.pending.contains target.tag && !x.replies.contains r.event &&
          !ws.any (·.tag == port) then
        return [s!"help: leaving `{r.state}` without a reply requires `{port}`"]
  return []

def finding (format : Display) (src : Source) (m : Program) (unit : Node) (p : Plan) (f : Finding) : Issue := Id.run do
  let label := f.query.label
  let fallback := render src ("error[check]: " ++ f.describe)
  let some r := m.routes.find? (fun r => label.startsWith (r.title ++ " ")) | do
    if let ["journal",_,state,mode] := label.splitOn " " then
      if let some j := p.journal then return journalError src m j state mode f.values
    if label.startsWith "applicable " then
      let name := (label.dropPrefix "applicable ").toString
      return render src s!"error[contract]: no input can satisfy the conditions of `{name}`"
        (contractLine m name) name "" ["help: check the field ranges and the contract's condition"]
    if label.startsWith "inhabited " then
      let state := (label.dropPrefix "inhabited ").toString
      return render src s!"error[invariant]: no valid record exists for `{state}`" (unit.one "process").line
    if label == "opening commit" then
      return render src "error[opening]: every opening event is refused" (unit.one "process").line
    return fallback
  let rest := (label.dropPrefix (r.title ++ " ")).toString
  let (num, issue) := match rest.splitOn " " with
    | "line" :: n :: tail => (n.toNat?.getD 0, String.intercalate " " tail)
    | _ => (0, rest)
  let rules := r.rules.zipIdx
  let enabled := rules.filter fun (b,_) => b.enabled.holds f.values
  let relevant := if num != 0 then rules.find? (·.1.line == num)
                  else enabled.head?.orElse fun _ => rules.head?
  let some (rule,index) := relevant | return fallback
  let line := diagnosticLine unit r rule index
  let focus := branchFocus src line
  if !f.sat then
    if issue == "reversible commit" then
      return render src "error[rule]: this reversible handler always rejects the event" line focus
    if issue == "feasible branch" then
      return render src "error[guard]: this branch can never run" line focus ""
        [s!"help: check the field ranges and earlier conditions for {r.title}"]
    return fallback
  let sample := "input: " ++ input format m r f.values
  let scope := if r.state == "fresh" then [] else
    ["note: this check starts from any record with valid field values"]
  let showResult := fun b : Rule => format.answer (evaluateAnswer f.values b.result)
  if issue.startsWith "contract " && issue != "contract gap" then
    let name := (issue.dropPrefix "contract ").toString
    let some c := r.claims.find? (·.label == name) | return fallback
    -- Multiple rules can share a source line. Only show an answer that actually fails.
    let some (bad,_) := enabled.find? (fun (b,_) =>
      b.line == num && !(c.met b.result).holds f.values) | return fallback
    let actual := evaluateAnswer f.values bad.result
    let wanted := if c.reason != "" then answerJson (.reject c.reason)
      else if let (some fs,some ws) := (c.fields,c.work) then
        answerJson (evaluateAnswer f.values (.commit ⟨c.target,fs⟩ ws))
      else Json.mkObj [("constraint",toJson (expected format c f.values))]
    let loc := contractLine m name
    let title := if name == "fallback" then "rule violates the default refusal"
                 else s!"rule violates `{name}`"
    return render src ("error[contract]: " ++ title) line focus ""
      ([sample, "expected: " ++ expected format c f.values, "   found: " ++ showResult bad,
        s!"contract: {src.file}:{loc}"] ++ contractHelp c bad f.values ++ scope)
      [("contract",toJson name),("contractLine",toJson loc),("input",inputJson m r f.values),
       ("expected",wanted),("actual",answerJson actual)]
  if issue == "guard overlap" then
    let matchingRules := enabled.map fun (b,i) => s!"line {diagnosticLine unit r b i}: {showResult b}"
    return render src "error[guard]: more than one rule matches this input" line focus ""
      (sample :: matchingRules ++ ["help: make the conditions mutually exclusive"] ++ scope)
  if issue == "guard gap" then
    return render src "error[guard]: no rule matches this input" line focus ""
      ([sample, "help: cover the missing case with a condition or an `else` branch"] ++ scope)
  if issue == "contract gap" then
    let kind := Review.protection (r.claims.filter (·.condition.holds f.values))
    let why := if kind == "missing" then "no contract covers this input"
               else "the contract leaves part of the decision unspecified"
    return render src ("error[coverage]: " ++ why) line focus ""
      ([sample, "help: specify the exact refusal or the complete record and request list"] ++ scope)
  let results := enabled.filterMap fun (b,_) =>
    if num == 0 || b.line == num then some ("found: " ++ showResult b) else none
  if let [kind,name] := issue.splitOn " " then
    if ["invariant","commitment","exchange"].contains kind then
      let decl := m.annotations.find? fun a => a.kind == kind && a.word 1 == name
      let loc := decl.toList.map fun a => s!"{kind}: {src.file}:{a.line}"
      let help := extensionHelp p r rule kind name
      return render src s!"error[{kind}]: rule violates `{name}`" line focus ""
        (sample :: results ++ loc ++ help ++ scope)
  let reason := match issue with
    | "output range" => "a saved or requested value is outside its declared range"
    | "reversible work" => "a reversible decision cannot request work"
    | "reversible timer change" => "a reversible decision cannot change timer activation"
    | _ => issue
  return render src ("error[rule]: " ++ reason) line focus "" (sample :: results ++ scope)

end Fox.Diagnostic
