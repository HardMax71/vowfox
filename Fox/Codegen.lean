import Fox.Application
import Fox.Codegen.Python
import Fox.Codegen.Rust
import Fox.Codegen.Scala
import Fox.Codegen.Recover
import Fox.Codegen.Tests

namespace Fox.Codegen
open System

def targets := [Python.target, Scala.target, Rust.target]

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

/-- File names with their text, the entry first. -/
abbrev Files := List (String × String)

private def render (t : Target) (m : Program) (normalized : String) : Check Files := do
  checkSupported m
  -- Handwritten source comments may use the reserved '// fox ' prefix.
  -- Never copy line terminators or Unicode escapes through a line comment.
  unless normalized.toList.all (fun c => c == '\n' || (' ' ≤ c && c ≤ '~' && c != '\\')) do
    throw "unsupported character in native descriptor"
  let source := (normalized.splitOn "\n").dropLast
  let notes := source.filter (·.startsWith "// fox ")
  let saved := source.map (fun line => t.comment ++ "| " ++ line)
  let entry := lines ([header t.toSyntax m notes, t.entry m, "", t.comment ++ "BEGIN FOX"] ++ saved ++
    [t.comment ++ "END FOX", ""])
  let modules := t.modules.map fun (_,print) => lines [header t.toSyntax m [], print m, ""]
  return (t.files (Generate.moduleName m)).zip (entry :: modules)

def extract (t : Target) (files : Files) (against : Option Snapshot := none) : Check String := do
  let some (_,entry) := files.head? | throw "missing Fox descriptor"
  let source ← descriptor entry
  let input : Snapshot := ⟨source,[]⟩
  checkInput input
  unless (← Application.normalizeSnapshot input) == source do throw "noncanonical Fox descriptor"
  let expected ← render t (← input.compile) source
  unless files == expected do
    let changed := (expected.filter (!files.contains ·)).map Prod.fst
    throw s!"generated code in {comma changed} differs from its Fox descriptor, regenerate in a fresh directory"
  if let some original := against then
    unless (← Application.normalizeSnapshot original) == source do
      throw "recovered decisions or declarations differ from the supplied Fox source"
  return source

def emit (t : Target) (m : Program) (normalized : String) : Check Files := do
  let files ← render t m normalized
  match extract t files with
  | .error msg => throw msg
  | .ok actual =>
    if actual = normalized then return files
    else throw "native roundtrip changed the normalized process"

/-- Recovery of the saved model and byte consistency, with no assertion
    about the semantics of a third-party language or compiler. -/
theorem roundtrip {t m normalized files} (ok : emit t m normalized = .ok files) :
    extract t files = .ok normalized := by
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

/-- Read an entry file together with the modules next to it. -/
def readFiles (t : Target) (entry : FilePath) : IO Files := do
  discard <| IO.ofExcept (descriptor (← readSource entry))
  (t.files (entry.fileStem.getD "")).mapM fun name => return (name, ← readSource (entry.withFileName name))

def writeTarget (dir : FilePath) (t : Target) (m : Program) (spec : String)
    (cases : List Scenario) : IO Unit := do
  for (name,text) in ← IO.ofExcept (emit t m spec) do IO.FS.writeFile (dir / name) text
  IO.FS.writeFile (dir / t.testName m) (Tests.render t.toSuite m cases)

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
  let tmp := dir / s!".vowfox-stage-{← IO.monoNanosNow}"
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
