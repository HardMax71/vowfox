import Lean.Data.Json

/- Independent reader for the generated Lean declarations. It never
   elaborates the target or calls the Fox parser, solver or generator. -/
namespace Fox.Extract.Flow

private abbrev Reader := StateT (List String) (Except String)
private abbrev Words := List String

-- Target identifiers and quoted offer keys have no spaces, commas,
-- brackets or parentheses. Dependency texts are read separately as JSON.
private def tokens (text : String) : Words :=
  let s := ["(",")","[","]",","].foldl (fun s t => s.replace t (" " ++ t ++ " ")) text
  ((s.replace "\n" " ").splitOn " ").filter (!·.isEmpty)

private def pop : Reader String := do
  let t :: rest ← get | throw "unexpected end of flow application"
  set rest
  return t

private def expect (s : String) : Reader Unit := do
  let actual ← pop
  unless actual == s do throw s!"expected '{s}', got '{actual}'"

private def quoted : Reader String := do
  let s ← pop
  unless s.startsWith "\"" && s.endsWith "\"" && s.length > 2 do throw "expected a quoted name"
  return ((s.drop 1).dropEnd 1).toString

private def number : Reader String := do
  let n ← pop
  unless n.toNat?.isSome do throw "expected a number"
  return n

private def path (s : String) := (s.splitOn ".").intersperse "."

private def items (parse : Reader Words) (sep : String := "") : Reader Words := do
  expect "["
  let mut found := #[]
  while (← get).head? != some "]" do
    if !found.isEmpty then expect ","
    found := found.push (← parse)
  expect "]"
  return (if sep.isEmpty then found.toList else found.toList.intersperse [sep]).flatten

-- An inner flow brings these parts, so the outer source never wrote them.
-- Regeneration compares them.
private def unlessBrought (mark : String) (parse : Reader Words) : Reader Words := do
  if (← get).head? != some mark then return ← parse
  expect mark
  expect "("
  discard parse
  expect ")"
  return []

private def endpoint : Reader Words := do
  expect "("
  let name ← quoted
  expect ","
  let tag ← quoted
  expect ")"
  return path name ++ "." :: path tag

private def argument : Reader Words := do
  expect "("
  let field ← quoted
  expect ","
  let value ← match ← pop with
    | ".num" => number
    | "timeArg" => pure ((← number) ++ "ms")
    | "keyArg" => pure ("\"" ++ (← quoted) ++ "\"")
    | op => throw s!"unknown literal {op}"
  expect ")"
  return [field,"=",value]

private def declaration : Reader Words := do
  match ← pop with
  | ".participant" =>
    let worker ← pop
    unless worker.startsWith "worker_" do throw "expected a participant definition"
    let unit := ((worker.drop 7).toString.splitOn "_").intersperse "."
    return ["use"] ++ unit ++ ["as",← quoted,"finish"] ++ (← items (do return [← quoted]) "|")
  | ".link" => return ["link"] ++ (← endpoint) ++ ["->"] ++ (← endpoint)
  | ".capacity" => return ["capacity",← quoted,← number,"when"] ++ (← items endpoint "|")
  | ".avoid" => return "avoid" :: (← items endpoint "and")
  | ".accept" => return "accept" :: (← endpoint)
  | ".offer" =>
    let target ← endpoint
    let args ← items argument ","
    return ["offer"] ++ target ++ (if args.isEmpty then [] else ["("] ++ args ++ [")"])
  | ".edit" =>
    let target := [← quoted,".",← quoted]
    match ← pop with
    | "none" => return "accept" :: target
    | "(" =>
      expect "some"
      let amount ← number
      expect ")"
      return ["offer"] ++ target ++ ["(",amount,")"]
    | _ => throw "invalid journal amount"
  | ".flow" => return ["use"] ++ path (← quoted) ++ ["as",← quoted]
  | op => throw s!"unknown flow declaration {op}"

private def observation : Reader Words := do
  match ← pop with
  | ".deadlock" => return ["deadlock"]
  | "(" =>
    let mut out := []
    match ← pop with
    | ".state" =>
      let ix ← number
      out := path (← quoted) ++ [".",← quoted,"[",ix,"]"]
    | ".finished" =>
      out := ["finished"]
      match ← pop with
      | "none" => pure ()
      | "(" =>
        expect "some"
        out := out ++ ["[",← number,"]"]
        expect ")"
      | _ => throw "invalid case index"
    | op => throw s!"unknown observation {op}"
    expect ")"
    return out
  | _ => throw "invalid observation"

private def mode : Reader String := do
  match ← pop with
  | "true" => return "A"
  | "false" => return "E"
  | _ => throw "invalid path quantifier"

private def formula : Nat → Reader Words
  | 0 => throw "invalid formula depth"
  | fuel+1 => do
    expect "("
    let sub := formula fuel
    let op ← pop
    let out ← match op with
      | ".atom" => observation
      | "here" => pure (path (← quoted) ++ [".",← quoted])
      | "grouped" => pure (["("] ++ (← sub) ++ [")"])
      | ".neg" => pure ("not" :: (← sub))
      | ".meet" | ".join" | ".implies" => do
        let word := if op == ".meet" then "and" else if op == ".join" then "or" else "implies"
        pure ((← sub) ++ [word] ++ (← sub))
      | ".untilOp" => pure ([(← mode) ++ "U","("] ++ (← sub) ++ [","] ++ (← sub) ++ [")"])
      | ".next" | ".always" | ".eventually" => do
        let kind := if op == ".next" then "X" else if op == ".always" then "G" else "F"
        pure ([(← mode) ++ kind,"("] ++ (← sub) ++ [")"])
      | "always" | "possible" | "eventually" => pure ([op,"("] ++ (← sub) ++ [")"])
      | _ => throw s!"unknown formula {op}"
    expect ")"
    return out

private def claim : Reader Words := do
  match ← pop with
  | "singleCase" => return "check" :: (← formula (← get).length)
  | "(" =>
    let k ← number
    expect ","
    let body ← formula (← get).length
    expect ")"
    return ["check",k,"cases"] ++ body
  | _ => throw "invalid flow claim"

private def parse (name : String) : Reader Words := do
  let decls ← items (unlessBrought ".inner" declaration)
  for s in ["def","claims",":","Fox.Flow.Claims",":="] do expect s
  let checks ← items (unlessBrought "carried" claim)
  unless (← get).isEmpty do throw "trailing flow declarations"
  return ["flow",name,"{"] ++ decls ++ checks ++ ["}"]

def readModel (text : String) : Except String Words := do
  let [_,body] := text.splitOn "\nnamespace App_" | throw "missing flow namespace"
  let some ns := (body.splitOn "\n").head? | throw "missing flow name"
  unless ns.endsWith "_Flow" do throw "invalid flow name"
  let [_,code] := body.splitOn "\ndef boundModel : Fox.Flow.Model := model " | throw "missing model"
  let [target,_] := code.splitOn "\ndef start (n : Nat)" | throw "missing host"
  return (← (parse (ns.dropEnd 5).toString).run (tokens target)).1

private def metadata (text key : String) : Except String (List String) := do
  let [_,rest] := text.splitOn ("\n-- " ++ key ++ " ") | throw s!"missing {key}"
  let data ← Lean.Json.parse ((rest.splitOn "\n").headD "")
  return ← Lean.fromJson? data

-- A comment between two tokens must end before the next token.
-- Reject metadata that could add a declaration or swallow a rule.
private def gap (last : Bool) (s : String) : Bool :=
  let lines := (s.replace "\r" "\n").splitOn "\n"
  lines.all (fun line =>
    let body := line.trimAsciiStart
    body.isEmpty || body.startsWith "//") &&
    (last || (lines.getLast?.getD "").trimAscii.isEmpty)

def recover (text : String) : Except String (String × List String) := do
  let words ← readModel text
  let words ← match ← metadata text "label" with
    | [] => pure words
    | [n] =>
      unless n.toNat?.isSome do throw "invalid policy label"
      pure (words.take 2 ++ ["version",n] ++ words.drop 2)
    | _ => throw "multiple policy labels"
  let gaps ← metadata text "spacing"
  unless gaps.length == words.length + 1 do throw "flow layout does not match declarations"
  unless gaps.dropLast.all (gap false) && gap true (gaps.getLast?.getD "") do
    throw "invalid flow spacing"
  let source := String.join (gaps.zipWith (· ++ ·) words) ++ gaps.getLast?.getD ""
  return (source,← metadata text "dependencies")

end Fox.Extract.Flow
