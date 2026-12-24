import Fox.Check
import Fox.Application.Generate
import Fox.Application.Extract

/- Driver for two independent translations. Recovery runs first on its own.
   The driver checks canonical form in both directions and certifies the
   actual emitted function before publishing any application artifacts. -/
namespace Fox.Application

private def process (text : String) : Check (Node × Program) := do
  let tree ← Sets.expand (← Parser.parse text)
  ensure tree (tree.kind == "unit" && !tree.has "include")
    "unsupported application target, expected a self-contained process"
  return (tree, ← compile tree)

def normalize (text : String) : Check String := do
  let (tree,m) ← process text
  Generate.normalize tree m

def extract (text : String) (against : Option String := none) : Check String := do
  let recovered ← Extract.recover text
  let (tree,m) ← process recovered
  -- Enforce exact target layout too. In particular a declaration in retained
  -- metadata cannot inject a missing branch or replace a constructor.
  unless Generate.application m (← Generate.body tree m) == text do
    throw "unrecognized application edit or inconsistent declarations"
  unless (← Generate.normalize tree m) == recovered do
    throw "noncanonical recovery"
  if let some source := against then
    unless (← normalize source) == recovered do
      throw "recovered decisions or declarations differ from the supplied Fox source"
  return recovered

def emit (source : String) : Check (String × String) := do
  let (tree,m) ← process source
  let app := Generate.application m (← Generate.body tree m)
  discard <| extract app (some source)
  return (Generate.moduleName m,app)

def write (dir : System.FilePath) (source : String) (file := "") : IO String := do
  let (name,app) ← IO.ofExcept (emit source)
  let r ← analyzeSnapshot ⟨source,[]⟩ file
  let library := name ++ ".lean"
  let cert := name ++ ".proof.lean"
  let proof := Proof.generate r.snapshot r.program r.findings (some (name,app))
  IO.FS.withTempDir fun tmp => do
    IO.FS.writeFile (tmp / library) app
    IO.FS.writeFile (tmp / cert) proof
    kernelCheck (tmp / library)
    kernelCheck (tmp / cert)
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / library) app
  IO.FS.writeFile (dir / cert) proof
  return library

end Fox.Application
