import Fox.Decision.Resolve

/- One application target: a pure Lean decision library. The marked comments
   retain the declarations that do not execute. Handlers are always code. -/
namespace Fox.Generate

private def words (n : Node) : String :=
  Node.fold (fun k _ parts =>
    if parts.isEmpty then k
    else if k == "field" then parts.head! ++ ": " ++ parts.getLast!
    else if k == "fields" then String.intercalate ", " (parts.filter (· != ","))
    else if k == "domain" || k == "variant" then String.join parts
    else String.intercalate " " parts) n

private def declarations (unit : Node) :=
  let p := unit.one "process"
  ["module " ++ (unit.arg 1).text] ++ (unit.all "declaration").map words ++
    [String.intercalate " " (((p.parts.toList.takeWhile (·.kind != "start"))).map words)]

private def refName (code : Bool) (x : String) := if code then x.replace "." "_" else x

private def operator (code : Bool) (op : String) :=
  if !code then op else match op with
    | "==" => "=" | "!=" => "≠" | "<=" => "≤" | ">=" => "≥"
    | "and" => "∧" | "or" => "∨" | "implies" => "→" | _ => op

-- Keep operation trees, including implication and the exact literal kind.
private partial def expr (code : Bool) (env : Table String) (n : Node) : Check String := do
  if n.kind == "atom" then
    if n.word 0 == "(" && n.parts.size == 8 then
      return "(if " ++ (← expr code env (n.arg 2)) ++ " then " ++ (← expr code env (n.arg 4)) ++
        " else " ++ (← expr code env (n.arg 6)) ++ ")"
    if n.word 0 == "(" then return ← expr code env (n.arg 1)
    let s := n.text
    if s == "true" || s == "false" then
      return if code then (if s == "true" then "True" else "False") else s
    if (numeral s).isSome then return if code then s!"({s} : Int)" else s
    if n.parts.size == 1 && s.endsWith "ms" && (numeral (s.dropEnd 2).toString).isSome then
      return if code then s!"(Int.ofNat {s.dropEnd 2})" else s
    return refName code ((env.lookup s).getD s)
  if n.word 0 == "not" then
    return "(" ++ (if code then "¬ " else "not ") ++ (← expr code env (n.arg 1)) ++ ")"
  let mut lhs ← expr code env (n.arg 0)
  for i in [1:n.parts.size:2] do
    let op := n.word i
    let rhs ← if op == "*" then pure (n.word (i+1)) else expr code env (n.arg (i+1))
    lhs := s!"({lhs} {operator code op} {rhs})"
  return lhs

-- Contracts retain their logical structure. Concrete fixtures may use a
-- sample name as a shorthand argument. Both use declaration order.
private partial def annotation (m : Program) (n : Node) : Check String := do
  if n.kind == "duration" then return toString (duration n) ++ "ms"
  if n.kind == "port" then return n.text
  if n.kind == "names" then return String.intercalate ", " n.names
  if n.kind == "requestCheck" && n.has "exactly" then
    let requests ← (n.all "request").mapM (annotation m)
    return "exactly [" ++ String.intercalate ", " requests ++ "]"
  if n.kind == "expr" then return ← expr false [] n
  if n.kind == "record" || n.kind == "request" then
    let name := (n.arg 0).text
    let shape := if n.kind == "record" then m.states else m.events ++ m.sinks
    let fields ← lookup n shape name
    let args := (n.one "arguments").all "argument"
    let mut values := []
    for (f,_) in fields do
      if let some a := args.find? (·.word 0 == f) then
        let v ← if a.parts.size == 1 then pure f else expr false [] (a.arg 2)
        values := values ++ [f ++ " = " ++ v]
    ensure n (values.length == args.length) s!"unknown or repeated argument in {name}"
    return name ++ (if values.isEmpty then "" else "(" ++ String.intercalate ", " values ++ ")")
  if n.parts.isEmpty then return n.kind
  return String.intercalate " " (← n.parts.toList.mapM (annotation m))

private def record (m : Program) (code : Bool) (env : Table String) (opening : Bool)
    (n : Node) : Check String := do
  let state := n.kind == "record"
  let tag := (n.arg 0).text
  let fields ← lookup n (if state then m.states else m.sinks) tag
  let mut args := []
  for (f,_) in fields do
    if state && (m.fixed.lookup f).isSome then
      if code then args := args ++ [(if opening then "event_" else "state_") ++ f]
      continue
    let some a := ((n.one "arguments").all "argument").find? (·.word 0 == f)
      | throw s!"missing argument {tag}.{f}"
    let v ← if a.parts.size == 1 then pure (refName code (← lookup a env f))
            else expr code env (a.arg 2)
    args := args ++ [if code then v else f ++ " = " ++ v]
  if !code then return tag ++ (if args.isEmpty then "" else "(" ++ String.intercalate ", " args ++ ")")
  let k := if state then "S" else "W"
  return "(" ++ k ++ "." ++ k ++ "_" ++ tag.replace "." "_" ++
    String.join (args.map (" " ++ ·)) ++ ")"

private def refuse (code : Bool) (s : String) :=
  if code then s!"(Result.reject \"{s}\")" else "reject " ++ s

private def result (m : Program) (code : Bool) (env : Table String) (opening : Bool)
    (n : Node) : Check String := do
  if n.kind == "refusal" then return refuse code (n.word 1)
  let t ← record m code env opening (n.one "record")
  let ws ← (n.all "request").mapM (record m code env opening)
  if code then return s!"(Result.commit {t} [{String.intercalate ", " ws}])"
  return t ++ String.join (ws.map (" emit " ++ ·))

private def pattern (kind tag side : String) (fs : Fields) :=
  "(" ++ kind ++ "." ++ kind ++ "_" ++ tag.replace "." "_" ++
    String.join (fs.map (fun x => " " ++ side ++ "_" ++ x.1)) ++ ")"

private def handler (m : Program) (code : Bool) (pat src : Node) : Check String := do
  let opening := src.kind == "start"
  let s := if opening then "fresh" else pat.word 0
  let input := src.one "input"
  let timed := src.has "duration"
  let e := if timed then "after" else (input.one "port").text
  let mut env := if opening then [] else m.fixed.map fun (f,_) => (f,"state." ++ f)
  for (name,node) in [("state",pat),("event",input)] do
    for b in (node.one "bindings").all "binding" do
      env := (b.parts.back!.kind,name ++ "." ++ b.word 0) :: env
  if timed then
    let out ← result m code env false (src.one "move")
    if !code then return s!"  in {s} " ++ "{ after " ++ toString (duration (src.one "duration")) ++ "ms -> " ++ out ++ " }"
    let a := pattern "S" s "state" (← lookup src m.states s)
    return s!"  | {a}, (E.E_after) => {out}"
  let lhs ← if code then do
      let a := pattern "S" s "state" (← lookup src m.states s)
      let b := pattern "E" e "event" (← lookup src m.events e)
      pure s!"  | {a}, {b} =>"
    else pure (if opening then "  start " ++ e ++ " {" else "  in " ++ s ++ " { on " ++ e ++ " {")
  let body := (src.one "handler").one "body"
  let mut lines := [lhs]
  if let some names := body.find? "names" then
    let eq := names.names.map fun f => s!"(state_{f} = event_{f})"
    let no := refuse code ((body.one "refusal").word 1)
    lines := lines ++ [if code then "    if decide (" ++ String.intercalate " ∧ " eq ++
        ") = false then " ++ no ++ " else"
      else "    matching " ++ String.intercalate ", " names.names ++ " else -> " ++ no]
  if body.has "require" then
    let guard ← expr code env (body.one "expr")
    let no := refuse code ((body.all "refusal").getLast!.word 1)
    lines := lines ++ [if code then s!"    if ¬ {guard} then {no} else"
      else s!"    require {guard} else -> {no}"]
  let mut needsElse := false
  for i in [:body.parts.size] do
    let part := body.arg i
    if part.kind != "result" then continue
    let out ← result m code env opening (part.arg 0)
    if i ≥ 2 && body.word (i-2) == "expr" then
      let guard ← expr code env (body.arg (i-2))
      lines := lines ++ [if code then s!"    if {guard} then {out} else" else s!"    when {guard} -> {out}"]
      needsElse := true
    else
      lines := lines ++ ["    " ++ (if code then "" else if needsElse then "else -> " else "-> ") ++ out]
      needsElse := false
  if code && needsElse then lines := lines ++ ["    unreachableAnswer"]
  if !code then lines := lines ++ [if opening then "  }" else "  } }"]
  return String.intercalate "\n" lines

private def data (k : String) (schema : Schema) :=
  ["inductive " ++ k ++ " where"] ++ (schema.map fun (tag,fs) =>
    "  | " ++ k ++ "_" ++ tag.replace "." "_" ++
      String.join (fs.map fun (f,_) => s!" (x_{f} : Int)")) ++ ["  deriving Repr"]

private def admission (m : Program) (k side : String) (schema : Schema) : List String :=
  ["def valid" ++ k ++ " : " ++ k ++ " → Bool"] ++ schema.map fun (tag,fs) =>
    let condition := m.bounds fs (variables side fs)
    "  | " ++ pattern k tag side fs ++ " => decide " ++ condition.lean

private def entryPoint := "def runCase (s : S) (e : E) : Option (Result S W) :=
  if validS s && validE e then some (decideCase s e) else none"

private def schedule (m : Program) : List String :=
  ["def delayMs : S → Option Nat"] ++ m.states.map fun (tag,fs) =>
    let value := match m.timers.lookup tag with
      | none => "none"
      | some d => s!"some {d}"
    "  | " ++ pattern "S" tag "state" fs ++ " => " ++ value

private def timedEntry := "private def internalEvent : E → Bool
  | E.E_after => true
  | _ => false

private def runCase (s : S) (e : E) : Option (Result S W) :=
  if validS s && validE e && (!internalEvent e || (delayMs s).isSome)
  then some (decideCase s e) else none

def runTimed (s : S) (ageMs : Nat) (input : Option E) : Option (List (Result S W)) :=
  Timed.run delayMs validS internalEvent E.E_after runCase s ageMs input"

def moduleName (m : Program) := "App_" ++ m.name.replace "." "_"

private def render (unit : Node) (m : Program) (code : Bool) : Check String := do
  ensure unit (unit.kind == "unit" && !unit.has "include") "application target requires a self-contained process"
  let timed := !m.timers.isEmpty
  let events := if timed then m.events ++ [("after",[])] else m.events
  ensure unit (!m.annotations.any (fun n => ["undo","journal","history"].contains n.kind))
    "unsupported application target feature, undo or journal commands"
  let p := unit.one "process"
  let defaultReason := p.word (p.parts.size-2)
  let head := declarations unit
  let props ← (unit.all "annotation").mapM (annotation m)
  let mut rows := head
  if code then
    let sinks := if m.sinks.isEmpty then [("empty",[])] else m.sinks
    rows := ((head ++ props).map ("-- fox " ++ ·)) ++
      data "S" m.states ++ data "E" events ++ data "W" sinks ++ (if timed then schedule m else []) ++
      ["def unreachableAnswer : Result S W := Result.reject \"Unreachable\"",
       "def decideCase : S → E → Result S W"]
  for n in p.all "start" do rows := rows ++ [← handler m code default n]
  for block in p.all "block" do
    for pat in block.all "pattern" do
      for n in block.all "route" do rows := rows ++ [← handler m code pat n]
  if code then
    if timed then rows := rows ++ ["  | _, (E.E_after) => unreachableAnswer"]
    if m.routes.any (!·.explicit) then
      rows := rows ++ ["  | _, _ => " ++ refuse true defaultReason]
    else rows := rows ++ ["-- otherwise " ++ defaultReason]
    rows := rows ++ admission m "S" "state" m.states ++ admission m "E" "event" events ++ [if timed then timedEntry else entryPoint]
  else rows := rows ++ ["  otherwise reject " ++ defaultReason,"}"] ++ props
  return String.intercalate "\n" rows ++ "\n"

def normalize (unit : Node) (m : Program) := render unit m false

def body (unit : Node) (m : Program) := render unit m true

def application (m : Program) (body : String) :=
  let name := moduleName m
  (if m.timers.isEmpty then "import Fox.Semantics" else "import Fox.Timed") ++ "\nopen Fox\nnamespace " ++ name ++
    "\nset_option linter.unusedVariables false\n" ++ body ++ "end " ++ name ++ "\n"

end Fox.Generate
