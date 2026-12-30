import Lean.Data.Json

open Lean

namespace CLITests

abbrev Case := String × IO Unit

def limit := "docs/examples/limit.fox"

def require (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw <| IO.userError message

def run (process : IO.Process.SpawnArgs) (code : UInt32 := 0) (stdin : String := "") :
    IO IO.Process.Output := do
  let out ← IO.Process.output process stdin
  require (out.exitCode == code) s!"{process.cmd} {process.args.toList} exited with \
    {out.exitCode}, expected {code}:\n{out.stdout}{out.stderr}"
  return out

/-- Run Vowfox for a person and return everything it prints. -/
def vowfox (args : Array String) (code : UInt32 := 0) (env : Array (String × Option String) := #[]) :
    IO String := do
  let out ← run {cmd := ".lake/build/bin/vowfox", args, env} code
  return out.stdout ++ out.stderr

def contains (text part : String) : IO Unit :=
  require (text.contains part) s!"expected {part.quote} in:\n{text}"

/-- Replace every `old`, which must occur. -/
def swap (text old new : String) : IO String := do
  require (text.contains old) s!"nothing to replace, {old.quote} is missing in:\n{text}"
  return text.replace old new

def before (text mark : String) : IO String := do
  let start :: _ :: _ := text.splitOn mark
    | throw <| IO.userError s!"{mark.quote} is missing in:\n{text}"
  return start

def lines (file : System.FilePath) : IO (List String) :=
  return (← IO.FS.readFile file).trimAscii.toString.splitOn "\n"

def parse (text : String) : IO Json :=
  match Json.parse text with
  | .ok json => pure json
  | .error message => throw <| IO.userError s!"{message} in {text}"

/-- Follow a path such as `diagnostics.0.code`. -/
def get (json : Json) (path : String) : IO Json := do
  let mut found := json
  for key in path.splitOn "." do
    let next := match key.toNat? with
      | some index => found.getArrVal? index
      | none => found.getObjVal? key
    match next with
    | .ok value => found := value
    | .error message => throw <| IO.userError s!"{path}: {message} in {json.compress}"
  return found

def field? (json : Json) (key : String) : Option Json :=
  (json.getObjVal? key).toOption

def items (json : Json) (path : String) : IO (Array Json) := do
  IO.ofExcept (← get json path).getArr?

def string (json : Json) (path : String) : IO String := do
  IO.ofExcept (← get json path).getStr?

def same (actual expected : Json) (place : String := "value") : IO Unit :=
  require (actual == expected) s!"{place} is {actual.compress}, expected {expected.compress}"

/-- Compare the fields that `expected` names. Arrays must also have the same length. -/
partial def expect (actual expected : Json) (place : String := "result") : IO Unit := do
  match actual, expected with
  | .obj _, .obj fields =>
    for (key, value) in fields.toList do
      expect (← get actual key) value s!"{place}.{key}"
  | .arr found, .arr wanted =>
    require (found.size == wanted.size)
      s!"{place} has {found.size} items, expected {wanted.size}: {actual.compress}"
    for index in [0:wanted.size], value in found, want in wanted do
      expect value want s!"{place}.{index}"
  | _, _ => same actual expected place

/-- Run Vowfox for a program, which reads only stdout and the exit code. -/
def rows (args : Array String) (code : UInt32 := 0) (stdin : String := "")
    (cwd : Option System.FilePath := none) : IO (Array Json) := do
  let binary ← IO.FS.realPath ".lake/build/bin/vowfox"
  let out ← run {cmd := binary.toString, args := #["--json"] ++ args, cwd} code stdin
  let rows ← (out.stdout.trimAscii.toString.splitOn "\n").toArray.mapM parse
  let mut worst := 0
  for row in rows do
    same (← get row "command") (toJson args[0]?) "command"
    discard <| items row "diagnostics"
    worst := max worst (← IO.ofExcept (← get row "exitCode").getNat?)
  require (worst == code.toNat) s!"the rows report exit code {worst}, the process {code}"
  return rows

def one (args : Array String) (code : UInt32 := 0) (stdin : String := "")
    (cwd : Option System.FilePath := none) : IO Json := do
  let #[row] ← rows args code stdin cwd
    | throw <| IO.userError s!"{args} should print one row"
  return row

private def runCase (name : String) (test : IO Unit) : IO Bool := do
  let start ← IO.monoMsNow
  try
    test
    IO.println s!"{name} passed in {(← IO.monoMsNow) - start}ms"
    return true
  catch err =>
    IO.println s!"{name} FAILED: {err}"
    return false

def runCases (cases : IO (List Case)) : IO UInt32 := do
  -- Lean runs at most one of these tasks per core.
  let tasks ← (← cases).mapM fun (name, test) => IO.asTask (runCase name test)
  let results ← tasks.mapM fun task => do IO.ofExcept (← IO.wait task)
  let failed := results.count false
  IO.println s!"{results.length - failed} passed, {failed} failed"
  return if failed == 0 then 0 else 1

end CLITests
