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
  rw [List.mapM_map]
  simpa only [List.map_id] using! (List.mapM_pure (m := Except String) (l := files) (f := id))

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

-- Use the checked snapshot as the only source of executable data. There
-- is no second parse of a compared bundle or second read of its path.
def bytes (s : Snapshot) : ByteArray :=
  ((encode s.source s.libraries).compress ++ "\n").toUTF8

def against (s : Snapshot) (candidate : ByteArray) : Check Portable.Policy :=
  if candidate == bytes s then load (encode s.source s.libraries)
  else .error "saved plan differs from the checked source"

theorem against_iff {s : Snapshot} {candidate : ByteArray} {p : Portable.Policy} :
    against s candidate = .ok p ↔
      candidate = bytes s ∧ Portable.prepare s.source s.libraries = .ok p := by
  simp only [against,beq_iff_eq,load_encode]
  split <;> simp_all

-- Only the startup path chooses the worker mode. Its acknowledgement and
-- the description both report that mode, independently of request data.
inductive Worker where
  | loaded (policy : Portable.Policy)
  | rechecked (policy : Portable.Policy)

def Worker.policy : Worker → Portable.Policy
  | .loaded p | .rechecked p => p

def Worker.sourceCertified : Worker → Bool
  | .loaded _ => false
  | .rechecked _ => true

def Worker.serve (worker : Worker) (ready : Bool) : IO UInt32 := do
  let policy := worker.policy
  let input ← IO.getStdin
  let output ← IO.getStdout
  if ready then
    let fields := if worker.sourceCertified then [("sourceCertified",toJson true)] else []
    output.putStrLn (Json.mkObj (("ready",toJson true) :: fields)).compress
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
