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

-- Read the two previous host layouts as data only. Require an exact
-- adapter match. A changed worker, extra declaration or edited adapter
-- must not pass merely because the source strings look plausible.
private def arrayHost := "
def start (n : Nat) : Option Fox.Flow.Population :=
  if n ∈ Fox.Flow.sizes claims then some (Fox.Flow.initial boundModel n) else none
def available := Fox.Flow.Host.available boundModel
def dispatch := Fox.Flow.Host.dispatch boundModel
theorem dispatchStep {pop a b} (ok : dispatch pop a = .ok (some b)) :
    Fox.Flow.Host.Step boundModel pop b.population := Fox.Flow.Host.dispatch_step ok
"

private def readLibrary (text : String) : Check (String × List String) := do
  if text.contains "\nfox_flow\n" then
    let [_,body] := text.splitOn "\nfox_flow\n" | throw "ambiguous flow model"
    let lines := (body.splitOn "\n").takeWhile (·.startsWith "\"")
    let src :: deps ← lines.mapM (fun line => do (← Lean.Json.parse line).getStr?)
      | throw "missing flow source"
    let doc ← Parser.parse src
    let ns := FlowGenerate.name (doc.word 1)
    let args := (src :: deps).map fun s => (Lean.toJson s).compress
    let expected := "import Fox.Flow\n" ++ Flow.options ++ "\nnamespace " ++ ns ++ "\nfox_flow\n" ++
      String.intercalate "\n" args ++ arrayHost ++ "end " ++ ns ++ "\n"
    unless text == expected do throw "unexpected flow application edit"
    discard <| Flow.bindTrees (doc :: (← deps.mapM Parser.parse))
    return (src,deps)
  let previous := arrayHost ++ "
def startIndexed (n : Nat) : Option (Fox.Flow.Host.Runtime boundModel) :=
  if n ∈ Fox.Flow.sizes claims then some (Fox.Flow.Host.Runtime.start boundModel n) else none
"
  recoverFlow (text.replace previous FlowGenerate.adapter)

def extractFile (text : String) (against : Option String) : IO String := do
  if text.startsWith "import Fox.Flow\n" then
    let (src,deps) ← IO.ofExcept (readLibrary text)
    if let some file := against then
      let v ← analyzeFlow file (← readSource file)
      unless (v.source,v.files) == (src,deps) do
        throw <| IO.userError "recovered flow or dependencies differ from supplied source"
    return src
  let input ← against.mapM fun (file : String) => do
    loadSnapshot ((FilePath.mk file).parent.getD ".") (← readSource file)
  IO.ofExcept (extractSnapshot text input)

end Fox.Application
