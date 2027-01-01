import Fox.Flow.Evidence

namespace Fox.Application
namespace FlowGenerate

private def quoteText (s : String) := (Lean.toJson s).compress
private def worker (path : String) := "worker_" ++ path.replace "." "_"
private def pair (a b : String) := "(" ++ quoteText a ++ ", " ++ quoteText b ++ ")"
private def array (ss : List String) := "[" ++ String.intercalate ", " ss ++ "]"

private def argument (n : Node) : String :=
  let v := (n.one "expr").text
  let value := if v.startsWith "\"" then "keyArg " ++ v
    else if v.endsWith "ms" then "timeArg " ++ (v.dropEnd 2).toString
    else ".num " ++ v
  "(" ++ quoteText (n.word 0) ++ ", " ++ value ++ ")"

private def declaration (n : Node) : Check String := do
  let port := fun (x : Node) => pair (x.word 0) (x.one "port").text
  match n.word 0 with
  | "use" =>
    return ".participant " ++ worker (n.one "path").text ++ " " ++ quoteText (n.word 3) ++
      " " ++ array ((n.one "tags").names.map quoteText)
  | "link" => return ".link " ++ port (n.arg 1) ++ " " ++ port (n.arg 3)
  | "capacity" | "avoid" =>
    let members := array ((n.all "port").map fun p => pair (p.word 0) (p.word 2))
    if n.has "avoid" then return ".avoid " ++ members
    return ".capacity " ++ quoteText (n.word 1) ++ " " ++ n.word 2 ++ " " ++ members
  | "accept" | "offer" =>
    if n.has "endpoint" then return ".accept " ++ port (n.one "endpoint")
    if n.has "request" then
      let req := n.one "request"
      return ".offer " ++ pair (n.word 1) (req.one "port").text ++ " " ++
        array (((req.one "arguments").all "argument").map argument)
    let amt := if n.has "offer" then "(some " ++ n.word 5 ++ ")" else "none"
    return ".edit " ++ quoteText (n.word 1) ++ " " ++ quoteText (n.word 3) ++ " " ++ amt
  | _ => throw "unknown flow declaration"

private def formula : Nat → Node → Check String
  | 0, _ => throw "invalid formula"
  | fuel+1, n => do
    let sub := formula fuel
    if n.kind != "primary" then
      let mut lhs ← sub (n.arg 0)
      for j in [1:n.parts.size:2] do
        let op := match n.word j with
          | "and" => ".meet" | "or" => ".join" | _ => ".implies"
        lhs := "(" ++ op ++ " " ++ lhs ++ " " ++ (← sub (n.arg (j+1))) ++ ")"
      return lhs
    match n.word 0 with
    | "deadlock" => return "(.atom .deadlock)"
    | "finished" =>
      let ix := if n.has "[" then "(some " ++ n.word 2 ++ ")" else "none"
      return "(.atom (.finished " ++ ix ++ "))"
    | "port" =>
      let x := n.one "port"
      let tag := quoteText (x.word 0) ++ " " ++ quoteText (x.word 2)
      if n.has "[" then return "(.atom (.state " ++ n.word 2 ++ " " ++ tag ++ "))"
      return "(here " ++ tag ++ ")"
    | "not" => return "(.neg " ++ (← sub (n.arg 1)) ++ ")"
    | "(" => return "(grouped " ++ (← sub (n.arg 1)) ++ ")"
    | "EU" | "AU" =>
      return "(.untilOp " ++ toString (n.has "AU") ++ " " ++ (← sub (n.arg 2)) ++ " " ++
        (← sub (n.arg 4)) ++ ")"
    | op =>
      let call := match op with
        | "EX" => ".next false" | "AX" => ".next true"
        | "EF" => ".eventually false" | "AF" => ".eventually true"
        | "EG" => ".always false" | "AG" => ".always true"
        | _ => op
      return "(" ++ call ++ " " ++ (← sub (n.arg 2)) ++ ")"

private def claim (n : Node) : Check String := do
  let a := n.one "proposition"
  let body ← formula a.depth a
  if n.has "cases" then return "(" ++ n.word 1 ++ ", " ++ body ++ ")"
  return "singleCase " ++ body

-- Store only the gaps between lexemes. Names, numbers, operators and
-- punctuation must come from the executable declarations on recovery.
private def spacing (source : String) : Check (List String) := do
  let tokens ← Parser.tokens Parser.literals (source.splitOn "\n")
  let mut rest := source.toList
  let mut gaps := #[]
  for t in tokens do
    let mut gap := ""
    while !rest.isEmpty do
      if rest.head!.isWhitespace then
        gap := gap.push rest.head!
        rest := rest.tail!
      else if rest.take 2 == ['/','/'] then
        let comment := rest.takeWhile (fun c => c != '\n' && c != '\r')
        gap := gap ++ String.ofList comment
        rest := rest.drop comment.length
      else break
    gaps := gaps.push gap
    unless rest.take t.value.length == t.value.toList do throw "cannot locate flow token"
    rest := rest.drop t.value.length
  return (gaps.push (String.ofList rest)).toList

def name (flow : String) := "App_" ++ flow ++ "_Flow"

def adapter := "
def start (n : Nat) : Option (Fox.Flow.Host.Runtime boundModel) :=
  if n ∈ Fox.Flow.sizes claims then some (Fox.Flow.Host.Runtime.start boundModel n) else none
def available := @Fox.Flow.Host.Runtime.availableAt boundModel
def dispatch := @Fox.Flow.Host.Runtime.dispatch boundModel
theorem dispatchStep {s a b} (ok : dispatch s a = .ok (some b)) :
    Fox.Flow.Host.Step boundModel s.population b.state.population := Fox.Flow.Host.Runtime.dispatch_step ok
"

def render (source : String) (deps : List String) : Check String := do
  let trees := (← Parser.parse source) :: (← deps.mapM Parser.parse)
  let (m,_) ← Flow.bindTrees trees
  let doc ← Flow.unfoldTrees trees
  let ns := name (doc.outer.word 1)
  let mut included := []
  let mut workers := #[]
  for (_,r) in m.roles do
    unless included.contains r.program.name do
      let role := {r with program := {r.program with annotations := []},finish := []}
      workers := workers.push ("private def " ++ worker r.program.name ++ " : Fox.Flow.Role := " ++
        (repr role).pretty 10000000)
      included := r.program.name :: included
  let mut decls := #[]
  let mut checks := #[]
  for (role,use,brought) in doc.uses do
    if use.has "tags" then
      decls := decls.push (← declaration use)
      continue
    decls := decls.push (".flow " ++ quoteText (use.one "path").text ++ " " ++ quoteText role)
    for n in brought do
      if n.kind == "assertion" then checks := checks.push ("carried (" ++ (← claim n) ++ ")")
      else decls := decls.push (".inner (" ++ (← declaration n) ++ ")")
  for n in doc.outer.parts do
    if n.kind == "assertion" then checks := checks.push (← claim n)
    else if ["connection","constraint","inlet"].contains n.kind then decls := decls.push (← declaration n)
  let label := (doc.outer.find? "versionLabel").toList.map (·.word 1)
  let layout := (Lean.toJson (← spacing source)).compress
  let inputs := (Lean.toJson deps).compress
  return "import Fox.Flow\n" ++ Flow.options ++ "\nnamespace " ++ ns ++ "\nopen Fox.Flow.Build\n" ++
    String.intercalate "\n" workers.toList ++ "\n\ndef boundModel : Fox.Flow.Model := model [\n  " ++
    String.intercalate ",\n  " decls.toList ++ "\n]\n\ndef claims : Fox.Flow.Claims := [\n  " ++
    String.intercalate ",\n  " checks.toList ++ "\n]\n" ++ adapter ++ "end " ++ ns ++
    "\n-- spacing " ++ layout ++ "\n-- label " ++ (Lean.toJson label).compress ++ "\n-- dependencies " ++ inputs ++ "\n"

end FlowGenerate
end Fox.Application
