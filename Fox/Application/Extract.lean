import Std
import Fox.Decision.Operator

/- The reader knows only the published target syntax. It never imports Fox's
   compiler, invokes Lean on its input, or consults the original specification. -/
namespace Fox.Extract

private abbrev Reader := StateT (List String) (Except String)
private abbrev Layout := List (String × List String)

private def tokens (text : String) :=
  let s := ["(", ")", "[", "]", ","].foldl (fun s t => s.replace t (" " ++ t ++ " ")) text
  ((s.replace "\n" " ").splitOn " ").filter (!·.isEmpty)

private def peek : Reader String := do return (← get).headD ""

private def pop : Reader String := do
  let x :: xs ← get | throw "unexpected end of application"
  set xs
  return x

private def expect (word : String) : Reader Unit := do
  let s ← pop
  unless s == word do throw s!"expected '{word}', found '{s}'"

private def suffixOf (p s : String) : Reader String := do
  unless s.startsWith p && s != p do throw s!"expected {p}..., found '{s}'"
  return (s.drop p.length).toString

private def layout (k : String) : Reader Layout := do
  for x in ["inductive", k, "where"] do expect x
  let mut rows := []
  while (← peek) == "|" do
    expect "|"
    let tag ← pop
    discard <| suffixOf (k ++ "_") tag
    let mut fs := []
    while (← peek) == "(" do
      expect "("
      fs := fs ++ [← suffixOf "x_" (← pop)]
      expect ":"
      expect "Int"
      expect ")"
    rows := (k ++ "." ++ tag, fs) :: rows
  expect "deriving"
  expect "Repr"
  return rows

private def constructor (rows : Layout) (k : String) : Reader (String × List String) := do
  expect "("
  let key ← pop
  let some fs := rows.lookup key | throw s!"unknown {k} constructor {key}"
  let tag ← suffixOf (k ++ "." ++ k ++ "_") key
  return (tag.replace "_" ".", fs)

private def pattern (rows : Layout) (k side : String) : Reader String := do
  let (tag,fs) ← constructor rows k
  for f in fs do expect (side ++ "_" ++ f)
  expect ")"
  return tag

private def decimal : Reader String := do
  let x ← pop
  unless x.toNat?.isSome do throw "expected a natural literal"
  return x

private partial def expression : Reader String := do
  let x ← pop
  if x == "True" then return "true"
  if x == "False" then return "false"
  for side in ["state", "event"] do
    if x.startsWith (side ++ "_") then return side ++ "." ++ (← suffixOf (side ++ "_") x)
  unless x == "(" do throw s!"unrecognized expression '{x}'"
  let value ← (do
    if (← peek) == "if" then
      expect "if"
      let guard ← expression
      expect "then"
      let x ← expression
      expect "else"
      return "(if " ++ guard ++ " then " ++ x ++ " else " ++ (← expression) ++ ")"
    if (← peek) == "¬" then
      expect "¬"
      return "(not " ++ (← expression) ++ ")"
    if (← peek) == "Int.ofNat" then
      expect "Int.ofNat"
      return (← decimal) ++ "ms"
    if (← peek).toNat?.isSome then
      let v ← decimal
      expect ":"
      expect "Int"
      return v
    if roundings.contains (← peek) then
      let mode ← pop
      let x ← expression
      return s!"{mode}({x} / {← decimal})"
    let lhs ← expression
    let op ← pop
    let some symbol := [("=", "=="), ("≠", "!="), ("≤", "<="), ("≥", ">="), ("∧", "and"),
      ("∨", "or"), ("→", "implies"), ("+", "+"), ("-", "-"), ("*", "*"),
      ("<", "<"), (">", ">")].lookup op | throw s!"unrecognized operator '{op}'"
    let rhs ← if op == "*" then decimal else expression
    return s!"({lhs} {symbol} {rhs})" : Reader String)
  expect ")"
  return value

private def record (rows : Layout) (k : String) (fixed : List String) (side : String) : Reader String := do
  let (tag,fs) ← constructor rows k
  let mut args := []
  for f in fs do
    let x ← expression
    if fixed.contains f then
      unless x == side ++ "." ++ f do throw s!"invalid copy of fixed field {f}"
    else args := args ++ [f ++ " = " ++ x]
  expect ")"
  return tag ++ (if args.isEmpty then "" else "(" ++ String.intercalate ", " args ++ ")")

private def reason : Reader String := do
  let r ← pop
  unless r.startsWith "\"" && r.endsWith "\"" do throw "expected refusal name"
  return ((r.drop 1).dropEnd 1).toString

private def rejection : Reader String := do
  expect "("
  expect "Result.reject"
  let name ← reason
  expect ")"
  return name

private def answer (rows : Layout) (fixed : List String) (side : String) : Reader String := do
  expect "("
  let kind ← pop
  if kind == "Result.reject" then
    let r ← reason
    expect ")"
    return "reject " ++ r
  unless kind == "Result.commit" do throw s!"unknown result '{kind}'"
  let mut out ← record rows "S" fixed side
  expect "["
  if (← peek) != "]" then
    repeat
      out := out ++ " emit " ++ (← record rows "W" [] "")
      if (← peek) != "," then break
      expect ","
  expect "]"
  expect ")"
  return out

private def matching : Reader String := do
  expect "decide"
  expect "("
  let mut names := []
  repeat
    expect "("
    let f ← suffixOf "state_" (← pop)
    expect "="
    expect ("event_" ++ f)
    expect ")"
    names := names ++ [f]
    if (← peek) != "∧" then break
    expect "∧"
  for t in [")","=","false","then"] do expect t
  return "    matching " ++ String.intercalate ", " names ++ " else -> reject " ++ (← rejection)

private def handler (rows : Layout) (fixed : List String) (timers : List (String × String)) : Reader String := do
  let state ← pattern rows "S" "state"
  expect ","
  let event ← pattern rows "E" "event"
  expect "=>"
  if event == "after" then
    let some ms := timers.lookup state | throw s!"unscheduled expiry in {state}"
    let next ← answer rows fixed "state"
    return "  in " ++ state ++ " { after " ++ ms ++ "ms -> " ++ next ++ " }"
  let opening := state == "fresh"
  let side := if opening then "event" else "state"
  let mut lines := [if opening then "  start " ++ event ++ " {" else "  in " ++ state ++ " { on " ++ event ++ " {"]
  let mut guarded := false
  while (← peek) == "if" do
    expect "if"
    if (← peek) == "decide" then lines := lines ++ [← matching]
    else if (← peek) == "¬" then
      expect "¬"
      let guard ← expression
      expect "then"
      lines := lines ++ ["    require " ++ guard ++ " else -> reject " ++ (← rejection)]
    else
      let guard ← expression
      expect "then"
      lines := lines ++ ["    when " ++ guard ++ " -> " ++ (← answer rows fixed side)]
      guarded := true
    expect "else"
  if guarded && (← peek) == "unreachableAnswer" then expect "unreachableAnswer"
  else lines := lines ++ [(if guarded then "    else -> " else "    -> ") ++ (← answer rows fixed side)]
  return String.intercalate "\n" (lines ++ [if opening then "  }" else "  } }"])

-- Read type information directly from the target declarations. Neither the
-- admission guards nor the constructor layout may contradict that metadata.
private abbrev Fields := List (String × String)
private abbrev Domains := List (String × Option (String × String))

private def field : Reader (String × String) := do
  let f ← pop
  expect ":"
  return (f, ← pop)

private def variants (kind : String) (common : Fields) : Reader (List (String × Fields)) := do
  let mut rows := []
  repeat
    let name ← pop
    let mut fs := common
    if (← peek) == "(" then
      expect "("
      repeat
        fs := fs ++ [← field]
        if (← peek) != "," then break
        expect ","
      expect ")"
    rows := rows ++ [(kind ++ name,fs)]
    if (← peek) != "|" then break
    expect "|"
  unless (← get).isEmpty do throw "unexpected content after constructor declarations"
  return rows

private def stateSchema : Reader (Fields × List (String × Fields)) := do
  expect "process"
  discard pop
  expect "by"
  discard pop
  expect "{"
  let mut fixed := []
  while (← peek) == "fixed" do
    expect "fixed"
    fixed := fixed ++ [← field]
  expect "state"
  return (fixed, ← variants "S.S_" fixed)

private def declarationTokens (line : String) :=
  tokens ((line.replace ":" " : ").replace ".." " .. ")

private def schema (decls : List String) (processHead : String) :
    Except String (Domains × List (String × Fields) × List String) := do
  let ((fixed,states),_) ← stateSchema.run (declarationTokens processHead)
  let mut types : Domains := []
  let mut rows := ("S.S_fresh",[]) :: states
  let mut hasSink := false
  for line in decls do
    match declarationTokens line with
    | ["key", name] => types := (name,none) :: types
    | ["instant", name] => types := (name,some ("0","9223372036854775807")) :: types
    | ["type", name, "=", "Int", "[", lo, "..", hi, "]"] =>
      types := (name,some (lo,hi)) :: types
    | k :: name :: "=" :: rest =>
      unless k == "source" || k == "sink" do throw "unknown port declaration"
      hasSink := hasSink || k == "sink"
      let head := (if k == "source" then "E.E_" else "W.W_") ++ name ++ "_"
      let (messages,_) ← (variants head []).run rest
      rows := rows ++ messages
    | _ => throw "unknown target declaration"
  unless hasSink do rows := rows ++ [("W.W_empty",[])]
  return (types,rows,fixed.map Prod.fst)

private def admission (domains : Domains) (fs : Fields) (side : String) : Reader Unit := do
  let mut condition := "true"
  for (f,t) in fs.reverse do
    let some bounds := domains.lookup t | throw s!"unknown field type {t}"
    if let some (lo,hi) := bounds then
      let x := side ++ "." ++ f
      let interval := s!"(({lo} <= {x}) and ({x} <= {hi}))"
      condition := if condition == "true" then interval else s!"({interval} and {condition})"
  unless (← expression) == condition do throw "inconsistent input admission bounds"

private def schedule (rows : Layout) : Reader (List (String × String)) := do
  for x in tokens "def delayMs : S → Option Nat" do expect x
  let mut result := []
  for (ctor,_) in rows.reverse do
    if !ctor.startsWith "S." then continue
    expect "|"
    let tag ← pattern rows "S" "state"
    unless ctor == "S.S_" ++ tag do throw "unexpected timer arm"
    expect "=>"
    if (← peek) == "none" then expect "none"
    else
      expect "some"
      result := (tag,← decimal) :: result
  return result

private def decisions (timed : Bool) (name : String) (domains : Domains) (shapes : List (String × Fields))
    (fixed : List String) : Reader (List String) := do
  let rows := (← layout "S") ++ (← layout "E") ++ (← layout "W")
  let shapes := if timed then ("E.E_after",[]) :: shapes else shapes
  unless shapes.length == rows.length do throw "inconsistent constructor count"
  for (ctor,fs) in rows do
    let some shape := shapes.lookup ctor | throw s!"undeclared constructor {ctor}"
    unless shape.map Prod.fst == fs do throw s!"inconsistent field layout for {ctor}"
  let timers ← if timed then schedule rows else pure []
  for x in tokens "def unreachableAnswer : Result S W := Result.reject \"Unreachable\" def decideCase : S → E → Result S W" do expect x
  let mut lines := []
  repeat
    if (← peek) == "--" then
      expect "--"
      expect "otherwise"
      lines := lines ++ ["  otherwise reject " ++ (← pop)]
      break
    expect "|"
    if (← peek) == "_" then
      expect "_"
      expect ","
      if timed && (← peek) == "(" then
        for x in ["(","E.E_after",")","=>","unreachableAnswer"] do expect x
        continue
      expect "_"
      expect "=>"
      lines := lines ++ ["  otherwise reject " ++ (← rejection)]
      break
    lines := lines ++ [← handler rows fixed timers]
  for (k,side) in [("S","state"),("E","event")] do
    for x in ["def","valid" ++ k,":",k,"→","Bool"] do expect x
    for (ctor,_) in rows.reverse do
      if !ctor.startsWith (k ++ ".") then continue
      expect "|"
      let tag ← pattern rows k side
      unless ctor == k ++ "." ++ k ++ "_" ++ tag.replace "." "_" do throw "unexpected admission arm"
      expect "=>"
      expect "decide"
      admission domains (shapes.lookup ctor).get! side
  let entry := if timed then
    "private def internalEvent : E → Bool | E.E_after => true | _ => false
     private def runCase (s : S) (e : E) : Option (Result S W) :=
       if validS s && validE e && (!internalEvent e || (delayMs s).isSome)
       then some (decideCase s e) else none
     def runTimed (s : S) (ageMs : Nat) (input : Option E) : Option (List (Result S W)) :=
       Timed.run delayMs validS internalEvent E.E_after runCase s ageMs input"
    else "def runCase (s : S) (e : E) : Option (Result S W) :=
       if validS s && validE e then some (decideCase s e) else none"
  for x in tokens entry do expect x
  expect "end"
  expect name
  unless (← get).isEmpty do throw "unexpected code after application"
  return lines ++ ["}"]

def recover (text : String) : Except String String := do
  let header :: "open Fox" :: ns :: "set_option linter.unusedVariables false" :: rest :=
    text.splitOn "\n" | throw "unrecognized application header"
  unless ["import Fox.Application.Runtime","import Fox.Extension.Journal"].contains header do
    throw "unknown application import"
  let timed := rest.contains "def delayMs : S → Option Nat"
  let metadata := (rest.takeWhile (·.startsWith "-- fox ")).map fun line => (line.drop 7).toString
  let some mod := metadata.head? | throw "missing Fox module"
  unless mod.startsWith "module " do throw "invalid Fox module"
  let path := ((mod.drop 7).toString.splitOn " ").headD ""
  let name := "App_" ++ path.replace "." "_"
  unless ns == "namespace " ++ name do throw "wrong application namespace"
  let pre := metadata.takeWhile (!·.startsWith "process ")
  let proc :: post := metadata.drop pre.length | throw "missing Fox process"
  let (types,shapes,fixed) ← schema (pre.drop 1) proc
  let code := rest.drop metadata.length
  let sectionLines := code.takeWhile (· != "-- fox runtime")
  unless sectionLines.length < code.length && code.drop (code.length - 2) == ["end " ++ name,""] do
    throw "unexpected code after application"
  let body := tokens (String.intercalate "\n" (sectionLines ++ ["end " ++ name]))
  let (lines,_) ← (decisions timed name types shapes fixed).run body
  return String.intercalate "\n" (pre ++ [proc] ++ lines ++ post) ++ "\n"

end Fox.Extract
