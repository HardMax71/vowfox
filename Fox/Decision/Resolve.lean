import Fox.Decision.Scalar
import Fox.Decision.Boolean
import Fox.Decision.Compile
import Fox.Decision.Collections

namespace Fox

/-- A proof carries the actual input text, including the selected libraries. -/
structure Snapshot where
  source : String
  libraries : List String := []

/-- An optional label on the source. It never selects a reader or orders migrations. -/
def Node.policyVersion (doc : Node) : Option Nat :=
  (doc.find? "versionLabel").bind fun n => numeral (n.word 1)

def surfaceTrees (unit : Node) (libs : List Node) : Check (Node × Table String) := do
  ensure unit (unit.kind == "unit") "expected process module"
  let mut libraries := []
  for lib in libs do
    ensure lib (lib.kind == "library") "expected library"
    libraries ← insert lib libraries (lib.arg 1).text lib
  let mut declarations := #[]
  let mut origins := []
  let mut imports := []
  for inc in unit.all "include" do
    let path := (inc.one "path").text
    let lib ← lookup inc libraries path
    for sel in inc.all "selection" do
      let name := sel.word 0
      let dest := sel.parts.back!.kind
      let [d] := (lib.all "declaration").filter (·.word 1 == name)
        | throw s!"missing or ambiguous {path}.{name}"
      imports ← insert sel imports (path ++ "." ++ name) (dest,d,path)
      unless d.has "variant" do origins ← insert sel origins dest (path ++ "." ++ name)
  for (_,(dest,d,path)) in imports do
    let mut parts := d.parts.set! 1 (.mk dest d.line #[])
    if let some dom := d.find? "domain" then
      if ["set","optional","sequence"].contains (dom.word 0) && dom.word 2 != "Bool" then
        let (key,_,_) ← lookup dom imports (path ++ "." ++ dom.word 2)
        parts := parts.set! 3 (.mk "domain" dom.line (dom.parts.set! 2 (.mk key dom.line #[])))
    if d.has "variant" then
      for i in [:parts.size] do
        let v := parts[i]!
        if v.kind != "variant" || !v.has "fields" then continue
        let fs := v.one "fields"
        let mut fields := fs.parts
        for j in [:fields.size] do
          let f := fields[j]!
          if f.kind != "field" || f.word 2 == "Bool" then continue
          let (ty,_,_) ← lookup f imports (path ++ "." ++ f.word 2)
          fields := fields.set! j (.mk "field" f.line (f.parts.set! 2 (.mk ty f.line #[])))
        parts := parts.set! i (.mk "variant" v.line (v.parts.set! 2 (.mk "fields" fs.line fields)))
    declarations := declarations.push (.mk "declaration" d.line parts)
  for d in unit.all "declaration" do
    unless d.has "variant" do
      origins ← insert d origins (d.word 1) ((unit.arg 1).text ++ "." ++ d.word 1)
  let rest := (unit.parts.extract 2 unit.parts.size).filter (·.kind != "include")
  let resolved := Node.mk "unit" unit.line (unit.parts.extract 0 2 ++ declarations ++ rest)
  return (resolved,origins)

def resolveTrees (unit : Node) (libs : List Node) : Check (Node × Table String) := do
  let (resolved,origins) ← surfaceTrees unit libs
  let mut origins := origins
  let expanded ← Collections.expand resolved
  if Boolean.present expanded then origins ← insert unit origins Boolean.storage "Bool"
  return (← Scalar.expand (← Boolean.expand expanded),origins)

def Snapshot.trees (s : Snapshot) : Check (Node × List Node) := do
  return (← Parser.parse s.source, ← s.libraries.mapM Parser.parse)

def Snapshot.surface (snapshot : Snapshot) : Check Node := do
  let (unit,libs) ← snapshot.trees
  return (← surfaceTrees unit libs).1

def Snapshot.resolve (snapshot : Snapshot) : Check (Node × Table String) := do
  let (unit,libs) ← snapshot.trees
  resolveTrees unit libs

def Snapshot.compile (snapshot : Snapshot) : Check Program := do
  Fox.compile (← snapshot.resolve).1

def readSource (file : System.FilePath) : IO String := do
  let bytes ← IO.FS.readBinFile file
  let some text := String.fromUTF8? bytes | throw <| IO.userError s!"invalid UTF-8 in {file}"
  return text

-- The build scope for a CLI entry file is its directory, without recursion.
def dependencies (dir : System.FilePath) (documents : List String)
    (kinds : List String := ["unit","library"]) : IO (Table (System.FilePath × String)) := do
  if documents.isEmpty then return []
  let mut found := []
  let mut others := []
  for entry in ← dir.readDir do
    if entry.path.extension != some "fox" then continue
    let src ← readSource entry.path
    let .ok doc := Parser.parse src | continue
    let name := (doc.arg 1).text
    if !documents.contains name then continue
    if kinds.contains doc.kind then found ← IO.ofExcept (insert doc found name (entry.path,src))
    else others := (name,doc.kind) :: others
  for name in documents do
    if (found.lookup name).isSome then continue
    let hint := match others.lookup name with
      | some "flow" => s!". {name} is a flow there, `use` takes it without `finish`"
      | some "unit" => s!". {name} is a process there, `use` takes it with `finish`"
      | _ => ""
    throw <| IO.userError s!"missing dependency {name} in {dir}{hint}"
  return found.mergeSort (fun a b => a.1 ≤ b.1)

def loadSnapshot (dir : System.FilePath) (src : String) : IO Snapshot := do
  let doc ← IO.ofExcept (Parser.parse src)
  let paths := (doc.all "include").map fun n => (n.one "path").text
  let libs ← dependencies dir paths
  return ⟨src,libs.map (·.2.2)⟩

end Fox
