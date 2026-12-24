import Fox.Application
import Fox.Flow

namespace Fox.Application
open System

private def flowName (name : String) := "App_" ++ name ++ "_Flow"

-- The quoted arguments are the executable macro's inputs. Read the literal
-- strings as data without importing, evaluating or elaborating a user file.
private def flowLibrary (name : String) (sources : List String) : String :=
  let inputs := sources.map fun s => (Lean.toJson s).compress
  "import Fox.Flow\n" ++ Flow.options ++ "\nnamespace " ++ flowName name ++ "\nfox_flow\n" ++
    String.intercalate "\n" inputs ++ "
def start (n : Nat) : Option Fox.Flow.Population :=
  if n ∈ Fox.Flow.sizes claims then some (Fox.Flow.initial boundModel n) else none
def available := Fox.Flow.Host.available boundModel
def dispatch := Fox.Flow.Host.dispatch boundModel
theorem dispatchStep {pop a b} (ok : dispatch pop a = .ok (some b)) :
    Fox.Flow.Host.Step boundModel pop b.population := Fox.Flow.Host.dispatch_step ok
end " ++ flowName name ++ "\n"

def recoverFlow (text : String) : Check (String × List String) := do
  let [_,body] := text.splitOn "\nfox_flow\n" | throw "missing flow model"
  let lines := (body.splitOn "\n").takeWhile (·.startsWith "\"")
  let src :: deps ← lines.mapM (fun line => do (← Lean.Json.parse line).getStr?)
    | throw "missing flow source"
  let doc ← Parser.parse src
  ensure doc (doc.kind == "flow") "expected flow"
  unless flowLibrary (doc.word 1) (src :: deps) == text do throw "unexpected flow application edit"
  discard <| Flow.reconstruct src deps
  return (src,deps)

def emitFlow (v : Flow.Verification) : Check String :=
  let library := flowLibrary v.name (v.source :: v.files)
  match recoverFlow library with
  | .error msg => .error msg
  | .ok pair =>
    if pair = (v.source,v.files) then .ok library
    else .error "flow recovery differs from the original sources"

theorem flow_roundtrip {v text} (ok : emitFlow v = .ok text) :
    recoverFlow text = .ok (v.source,v.files) := by
  unfold emitFlow at ok
  dsimp only at ok
  split at ok
  · contradiction
  · rename_i pair recovered
    split at ok
    · rename_i same
      cases ok
      exact same ▸ recovered
    · contradiction

private def analyzeFlow (path : FilePath) (source : String) :=
  Flow.analyzeFile (path.parent.getD ".") source path.toString

def generate (dir : FilePath) (source file : String) : IO String := do
  if (← IO.ofExcept (Parser.parse source)).kind != "flow" then return ← write dir source file
  let v ← analyzeFlow file source
  let name := flowName v.name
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
