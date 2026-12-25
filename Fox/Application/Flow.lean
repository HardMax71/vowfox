import Fox.Application
import Fox.Application.FlowExtract
import Fox.Application.FlowGenerate

namespace Fox.Application
open System

-- Read the executable declarations first. Regeneration is a separate
-- integrity check on the worker definitions, dependencies and adapter.
def recoverFlow (text : String) : Check (String × List String) := do
  let pair ← Extract.Flow.recover text
  unless (← FlowGenerate.render pair.1 pair.2) == text do throw "unexpected flow application edit"
  return pair

def emitFlow (v : Flow.Verification) : Check String :=
  match FlowGenerate.render v.source v.files with
  | .error msg => .error msg
  | .ok library =>
    match recoverFlow library with
    | .error msg => .error msg
    | .ok pair =>
      if pair = (v.source,v.files) then .ok library
      else .error "flow recovery differs from the original sources"

theorem flow_roundtrip {v text} (ok : emitFlow v = .ok text) :
    Extract.Flow.recover text = .ok (v.source,v.files) ∧
    recoverFlow text = .ok (v.source,v.files) := by
  unfold emitFlow at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  rename_i pair recovered
  split at ok
  · rename_i same
    cases ok
    subst pair
    refine ⟨?_,recovered⟩
    unfold recoverFlow at recovered
    cases raw : Extract.Flow.recover text <;>
      simp [raw,Bind.bind,Except.bind,Pure.pure,Except.pure] at recovered
    (repeat' split at recovered) <;> grind
  · contradiction

private def analyzeFlow (path : FilePath) (source : String) :=
  Flow.analyzeFile (path.parent.getD ".") source path.toString

def generate (dir : FilePath) (source file : String) : IO String := do
  if (← IO.ofExcept (Parser.parse source)).kind != "flow" then return ← write dir source file
  let v ← analyzeFlow file source
  let name := FlowGenerate.name v.name
  let library ← IO.ofExcept (emitFlow v)
  for (_,r) in v.participants do r.write dir true
  let app := dir / (name ++ ".lean")
  let cert := dir / (name ++ ".proof.lean")
  IO.FS.writeFile app library
  kernelCheck app
  IO.FS.writeFile cert (v.certificate (some (name,library)))
  kernelCheck cert
  return name ++ ".lean"

def extractFile (text : String) (against : Option String) : IO String := do
  if text.startsWith "import Fox.Flow\n" then
    let (src,deps) ← IO.ofExcept (recoverFlow text)
    if let some file := against then
      let v ← analyzeFlow file (← readSource file)
      unless (v.source,v.files) == (src,deps) do
        throw <| IO.userError "recovered flow or dependencies differ from supplied source"
    return src
  let input ← against.mapM fun (file : String) => do
    loadSnapshot ((FilePath.mk file).parent.getD ".") (← readSource file)
  IO.ofExcept (extractSnapshot text input)

end Fox.Application
