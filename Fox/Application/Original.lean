import Fox.Application

namespace Fox.Original
open System

/-- Only the integer byte arrays in the generated witness are data. Decode
    each line separately to preserve CRLF, UTF-8 and the final newline. -/
def readOriginal (text : String) : Check Snapshot := do
  let marker := "\ndef snapshotBytes : List (List (List Nat)) := "
  let [_, tail] := text.splitOn marker | throw "expected a certificate with a single input snapshot"
  let [data, _] := tail.splitOn "\ntheorem exactInput " | throw "missing exact input witness"
  let chunks ← (Lean.Json.parse data >>= Lean.fromJson? : Check (List (List (List Nat))))
  let files ← chunks.mapM fun rows => do
    let decoded ← rows.mapM fun row => do
      unless row.all (fun n => n < 256 && n != 10) do throw "invalid byte in saved source"
      let some line := String.fromUTF8? ⟨(row.map Nat.toUInt8).toArray⟩ | throw "invalid UTF-8 in saved source"
      return line
    return String.intercalate "\n" decoded
  let source :: libs := files | throw "missing process source"
  return ⟨source, libs⟩

/-- Recover from the proof alone. Compare it with the reconstructed
    certificate and check only code that we generated ourselves. -/
def original (path : FilePath) : IO Snapshot := do
  let text ← readSource path
  let input ← IO.ofExcept (readOriginal text)
  let r ← analyzeSnapshot input "" (some path)
  let app ← IO.ofExcept (Application.emitSnapshot input)
  unless r.certificate (some app) == text do
    throw <| IO.userError "certificate differs from the regenerated proof"
  IO.FS.withTempDir fun dir => discard <| Application.writeReport dir r
  return input

def originalFiles (input : Snapshot) : Check (Table String) := do
  let (unit, libs) ← input.trees
  let names := (unit :: libs).map fun doc => (doc.arg 1).text ++ ".fox"
  unless names.eraseDups.length == names.length do throw "duplicate module names in saved inputs"
  return names.zip (input.source :: input.libraries)

/-- Publish recovered sources and recertified proofs once. A repeat with identical bytes is a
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

end Fox.Original
