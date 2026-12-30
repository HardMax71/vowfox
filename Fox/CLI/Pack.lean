import Fox.Portable.Call

/- Bundle the reviewed input bytes, including transitive dependencies.
   Loading resolves just this closed set. No source path, Lean code, solver
   invocation or generated target-language handler comes from the bundle. -/
namespace Fox.CLI.Pack
open Lean (Json toJson)
open Recorded

def format := "vowfox.turn/3"

def encode (source : String) (files : List String) : Json :=
  Json.mkObj [("format",toJson format),("source",toJson source),("dependencies",.arr (files.map Json.str).toArray)]

private def dependencies (data : Json) : Check (List String) := do
  let values ← (← data.getObjVal? "dependencies").getArr?
  values.toList.mapM Json.getStr?

def load (data : Json) : Check Portable.Policy := do
  let version : String ← readAs data "format"
  if version == "vowfox.turn/1" then throw "v0.3.0 plan: repack the approved .fox sources with this version"
  -- A version 2 bundle may have omitted a parenthesised child assertion.
  -- Loading trusts a prior check, so require a fresh pack before readiness.
  if version == "vowfox.turn/2" then
    throw "v0.3.1 plan: recheck nested flow assertions and repack the approved .fox sources with this version"
  unless version == format do throw s!"unsupported plan format, expected {format}"
  fieldsOnly data ["format","source","dependencies"]
  Portable.prepare (← readAs data "source") (← dependencies data)

private theorem strings (files : List String) :
    (files.map Json.str).mapM Json.getStr? = .ok files := by
  induction files with
  | nil => rfl
  | cons x xs ih =>
    simp [List.mapM_cons, Json.getStr?, ih]
    rfl

-- The packaged entry point implements the source entry point for every
-- policy and request. The statement starts at JSON values, before printing.
theorem load_encode (source : String) (files : List String) :
    load (encode source files) = Portable.prepare source files := by
  have deps : dependencies (encode source files) = .ok files := by
    change (files.map Json.str).toArray.toList.mapM Json.getStr? = .ok files
    rw [List.toList_toArray, strings]
  unfold load
  rw [deps]
  rfl

def run (path : String) (ready : Bool) : IO UInt32 := do
  let policy ← IO.ofExcept (Json.parse (← readSource path) >>= load)
  let input ← IO.getStdin
  let output ← IO.getStdout
  if ready then
    output.putStrLn (Json.mkObj [("ready",toJson true)]).compress
    output.flush
  let mut code := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let result := Json.parse line >>= fun request => policy.decide request
    match result with
    | .ok response => output.putStrLn response.compress
    | .error msg =>
      code := 1
      output.putStrLn (Json.mkObj [("error", toJson msg)]).compress
    output.flush
  return code

end Fox.CLI.Pack
