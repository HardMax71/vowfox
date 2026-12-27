import Fox.Application
import Fox.Codegen.Python
import Fox.Codegen.Rust
import Fox.Codegen.Scala
import Fox.Codegen.Recover
import Fox.Codegen.Tests

namespace Fox.Codegen
open System

def select (s : String) : Option (List Target) :=
  if s == "lean" then some [] else if s == "all" then some targets
  else (targets.find? (·.name == s)).map (fun t => [t])

def targetOf (file : FilePath) := targets.find? (fun t => some t.ext == file.extension)

def checkInput (input : Snapshot) : Check Unit := do
  let unit ← input.surface
  unless unit.kind == "unit" do throw "native targets require a process"
  for d in unit.all "declaration" do
    if let some dom := d.find? "domain" then
      if ["set","optional","sequence"].contains (dom.word 0) then
        throw "native targets require scalar fields, use --target lean for collections and options"
  if (unit.all "annotation").any (·.has "journal") then
    throw "native targets do not support journals yet, use --target lean"

private def render (t : Target) (m : Program) (normalized : String) : Check String := do
  checkSupported m
  -- Handwritten source comments may use the reserved '// fox ' prefix.
  -- Never copy line terminators or Unicode escapes through a line comment.
  unless normalized.toList.all (fun c => c == '\n' || (' ' ≤ c && c ≤ '~' && c != '\\')) do
    throw "unsupported character in native descriptor"
  let notes := (normalized.splitOn "\n").filter (·.startsWith "// fox ")
  let code := match t with
    | .python => Python.render m notes
    | .scala => Scala.render m notes
    | .rust => Rust.render m notes
  let marker := if t == .python then "# " else "// "
  let body := (normalized.splitOn "\n").dropLast.map (fun line => marker ++ "| " ++ line)
  return code ++ "\n" ++ lines ([marker ++ "BEGIN FOX"] ++ body ++ [marker ++ "END FOX",""])

def extract (t : Target) (text : String) (against : Option Snapshot := none) : Check String := do
  let source ← descriptor text
  let input : Snapshot := ⟨source,[]⟩
  checkInput input
  unless (← Application.normalizeSnapshot input) == source do throw "noncanonical Fox descriptor"
  unless (← render t (← input.compile) source) == text do
    throw "generated code differs from its Fox descriptor, regenerate in a fresh directory"
  if let some original := against then
    unless (← Application.normalizeSnapshot original) == source do
      throw "recovered decisions or declarations differ from the supplied Fox source"
  return source

def emit (t : Target) (m : Program) (normalized : String) : Check String := do
  let text ← render t m normalized
  match extract t text with
  | .error msg => throw msg
  | .ok actual =>
    if actual = normalized then return text
    else throw "native roundtrip changed the normalized process"

/-- Recovery of the saved model and byte consistency, with no assertion
    about the semantics of a third-party language or compiler. -/
theorem roundtrip {t m normalized text} (ok : emit t m normalized = .ok text) :
    extract t text = .ok normalized := by
  unfold emit at ok
  cases h : render t m normalized with
  | error e => simp [h,Bind.bind,Except.bind] at ok
  | ok s =>
    simp [h,Bind.bind,Except.bind] at ok
    split at ok
    · contradiction
    · split at ok
      · cases ok
        subst_vars
        assumption
      · contradiction

def writeTarget (dir : FilePath) (t : Target) (m : Program) (spec : String)
    (cases : List Scenario) : IO Unit := do
  let code ← IO.ofExcept (emit t m spec)
  IO.FS.writeFile (dir / (Generate.moduleName m ++ "." ++ t.ext)) code
  IO.FS.writeFile (dir / t.testName m) (Tests.render t m cases)

def writeReport (dir : FilePath) (r : Report) (requested : List Target) : IO String := do
  let library ← Application.writeReport dir r
  if !requested.isEmpty then
    -- Read the actual companion with the independent Lean reader.
    let spec ← IO.ofExcept (Application.extractSnapshot (← readSource (dir / library)) (some r.snapshot))
    let cases ← IO.ofExcept (scenarios r.program r.findings)
    for t in requested do writeTarget dir t r.program spec cases
  return library

/-- A frozen core is published once. A repeat with identical bytes is a
    no-op, even across checkouts. Build replacements in a different directory
    so failed checks cannot invalidate a previously deployed version. -/
def publish (dir : FilePath) (build : FilePath → IO α) : IO α := do
  IO.FS.createDirAll dir
  let tmp := dir / s!".vow-stage-{← IO.monoNanosNow}"
  IO.FS.createDir tmp
  try
    let result ← build tmp
    let mut pending := #[]
    for e in ← tmp.readDir do
      let path := dir / e.fileName
      if ← path.pathExists then
        unless (← IO.FS.readBinFile path) == (← IO.FS.readBinFile e.path) do
          throw <| IO.userError s!"refusing to overwrite {path}, generate into a new directory and review the diff"
      else pending := pending.push e
    let mut installed := #[]
    try
      for e in pending do
        let path := dir / e.fileName
        let data ← IO.FS.readBinFile e.path
        let handle ← IO.FS.Handle.mk path .writeNew
        installed := installed.push path
        handle.write data
        handle.flush
    catch err =>
      for path in installed do IO.FS.removeFile path
      throw err
    return result
  finally
    IO.FS.removeDirAll tmp

end Fox.Codegen
