import Std

/- A run owns its outputs even if a later edit breaks the module header.
   Keep the index outside the staged set. Never interpret entries as paths. -/
namespace Fox.Artifacts
open System

private def artifact (s : String) : Bool :=
  [".proof.lean",".lean",".review.md",".smt2"].any fun ext =>
    let stem := (s.dropEnd ext.length).toString
    s.endsWith ext && !stem.isEmpty &&
      stem.toList.all (fun c => c.isAlphanum || c == '_' || c == '-')

-- An earlier Lean-only run may still own the index for a companion
-- that was subsequently frozen with a native application.
private def frozen (dir : FilePath) (name : String) : IO Bool := do
  unless name.startsWith "App_" && name.endsWith ".lean" do return false
  let ext := if name.endsWith ".proof.lean" then ".proof.lean" else ".lean"
  let stem := (name.dropEnd ext.length).toString
  for suffix in [".py", ".rs", ".scala"] do
    if ← (dir / (stem ++ suffix)).pathExists then return true
  return false

private def remove (path : FilePath) : IO Unit := do
  if ← path.pathExists then IO.FS.removeFile path

private def invalidate (dir index : FilePath) : IO Unit := do
  unless ← index.pathExists do return
  for line in (← IO.FS.readFile index).splitOn "\n" do
    let [name,stamp] := line.splitOn " " | continue
    unless artifact name do continue
    if ← frozen dir name then continue
    let path := dir / name
    if ← path.pathExists then
      -- A later, unrelated run may have superseded a shared participant.
      if toString (hash (← IO.FS.readBinFile path)) == stamp then remove path
  remove index

/-- Publish only after every dependent check has succeeded. Renames stay on
    one filesystem. Remove partially installed files if a rename fails. -/
def update (dir file : FilePath) (application : Bool) (build : FilePath → IO α) : IO α := do
  IO.FS.createDirAll dir
  let parent := file.parent.getD "."
  let root ← try IO.FS.realPath parent catch _ => pure parent
  let id := hash ((root / (file.fileName.getD "")).toString, application)
  let index := dir / s!".vowfox-{id}"
  let tmp := dir / s!".vowfox-stage-{← IO.monoNanosNow}"
  IO.FS.createDir tmp
  try
    invalidate dir index
    let result ← build tmp
    let entries ← tmp.readDir
    let mut stamps := #[]
    for e in entries do
      unless artifact e.fileName do throw <| IO.userError s!"unexpected output {e.fileName}"
      if ← frozen dir e.fileName then
        throw <| IO.userError s!"{e.fileName} belongs to a frozen application, use a new directory"
      stamps := stamps.push s!"{e.fileName} {hash (← IO.FS.readBinFile e.path)}"
    IO.FS.writeFile index (String.intercalate "\n" stamps.toList)
    try
      for review in [false,true] do
        for e in entries do
          if e.fileName.endsWith ".review.md" == review then
            IO.FS.rename e.path (dir / e.fileName)
    catch e =>
      invalidate dir index
      throw e
    return result
  finally
    IO.FS.removeDirAll tmp

end Fox.Artifacts

/-- Compare regenerated, kernel-checked code without executing supplied files. -/
def Fox.Artifacts.verify (certificate : System.FilePath)
    (build : System.FilePath → IO String) (companions : List String := []) : IO Unit := IO.FS.withTempDir fun tmp => do
  let name ← build tmp
  let dir := certificate.parent.getD "."
  unless certificate.fileName == some name do
    throw <| IO.userError s!"expected certificate {name}"
  for entry in ← tmp.readDir do
    if entry.fileName.endsWith ".lean" || entry.fileName == name || companions.contains entry.fileName then
      let path := dir / entry.fileName
      unless ← path.pathExists do throw <| IO.userError s!"missing artifact {path}"
      unless (← IO.FS.readBinFile entry.path) == (← IO.FS.readBinFile path) do
        throw <| IO.userError s!"stale or changed artifact {path}, regenerate from current source and dependencies"
