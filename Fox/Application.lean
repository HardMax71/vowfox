import Fox.Check
import Fox.Application.Generate
import Fox.Application.Extract

/- Driver for two independent translations. Recovery runs first on its own.
   The driver checks canonical form in both directions and certifies the
   actual emitted function before publishing any application artifacts. -/
namespace Fox.Application

private def process (input : Snapshot) : Check (Node × Program) := do
  let (tree,_) ← input.resolve
  return (tree, ← compile tree)

def normalizeSnapshot (input : Snapshot) : Check String := do
  let (tree,m) ← process input
  Generate.normalize tree m (← Generate.notes input)

def normalize (text : String) := normalizeSnapshot ⟨text,[]⟩

private def render (input : Snapshot) : Check (String × String) := do
  let (tree,m) ← process input
  return (Generate.moduleName m, Generate.application m (← Generate.body tree m (← Generate.notes input)))

def extractSnapshot (text : String) (against : Option Snapshot := none) : Check String := do
  let recovered ← Extract.recover text
  -- Reject edits to executable plumbing, declarations and generated adapters.
  unless (← render ⟨recovered,[]⟩).2 == text do
    throw "unrecognized application edit or inconsistent declarations"
  unless (← normalize recovered) == recovered do
    throw "noncanonical recovery"
  if let some source := against then
    unless (← normalizeSnapshot source) == recovered do
      throw "recovered decisions or declarations differ from the supplied Fox source"
  return recovered

def extract (text : String) (against : Option String := none) :=
  extractSnapshot text (against.map fun s => ⟨s,[]⟩)

def emitSnapshot (input : Snapshot) : Check (String × String) :=
  match render input with
  | .error msg => .error msg
  | .ok pair =>
    match extract pair.2, normalizeSnapshot input with
    | .ok actual, .ok expected =>
      if actual = expected then .ok pair else .error "generated decisions or declarations differ from source"
    | .error msg, _ | _, .error msg => .error msg

def emit (source : String) := emitSnapshot ⟨source,[]⟩

/-- A successful generator call always has an independent, successful
    recovery. Equality of two failures could never meet this contract. -/
theorem roundtrip {input name text} (ok : emitSnapshot input = .ok (name,text)) :
    ∃ normalized, normalizeSnapshot input = .ok normalized ∧
      Extract.recover text = .ok normalized ∧ extract text = .ok normalized := by
  unfold emitSnapshot at ok
  split at ok
  · contradiction
  split at ok
  · rename_i actual expected recovered normal
    split at ok
    · rename_i equal
      cases ok
      subst expected
      refine ⟨actual,normal,?_,recovered⟩
      unfold extract extractSnapshot at recovered
      cases raw : Extract.recover text <;>
        simp [raw,Bind.bind,Except.bind,Pure.pure,Except.pure] at recovered
      (repeat' split at recovered) <;> grind
    · contradiction
  · contradiction
  · contradiction

def writeReport (dir : System.FilePath) (r : Report) : IO String := do
  let (name,app) ← IO.ofExcept (emitSnapshot r.snapshot)
  let library := name ++ ".lean"
  let cert := name ++ ".proof.lean"
  let proof := r.certificate (some (name,app))
  IO.FS.withTempDir fun tmp => do
    IO.FS.writeFile (tmp / library) app
    IO.FS.writeFile (tmp / cert) proof
    kernelCheck (tmp / library)
    kernelCheck (tmp / cert)
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / library) app
  IO.FS.writeFile (dir / cert) proof
  return library

def write (dir : System.FilePath) (source : String) (file := "") : IO String := do
  let input ← loadSnapshot ((System.FilePath.mk file).parent.getD ".") source
  writeReport dir (← analyzeSnapshot input file)

end Fox.Application
