import Fox.Check.Solver
import Lean.Data.Json

/- The only data read from a saved certificate are lists of integers and
   exclusions. Rebuild variable names, formulas and Lean syntax from Fox. -/
namespace Fox.Proof

private def marker := "-- vowfox evidence "

def tape (fs : Array Finding) : String :=
  let answers := fs.map fun f => if f.sat then some (f.values.map Prod.snd) else none
  marker ++ (Lean.toJson answers).compress ++ "\n"

def replay (path : System.FilePath) (run : Ask → IO α) : IO α := do
  unless ← path.pathExists do throw <| IO.userError s!"missing artifact {path}"
  let file ← IO.FS.Handle.mk path .read
  let header ← file.getLine
  unless header.startsWith marker do
    throw <| IO.userError s!"missing evidence in {path}, regenerate the certificate"
  let .ok answers := (Lean.Json.parse (header.dropPrefix marker).toString >>= Lean.fromJson? :
      Except String (Array (Option (List Int))))
    | throw <| IO.userError s!"invalid evidence in {path}"
  let cursor ← IO.mkRef 0
  let ask : Ask := fun qs => do
    let mut fs := #[]
    let mut i ← cursor.get
    for q in qs do
      let some answer := answers[i]? | throw <| IO.userError s!"incomplete evidence in {path}"
      let mut env := []
      if let some values := answer then
        let names := q.formula.names
        env := names.zip values
        unless names.length == values.length && q.formula.holds env do
          throw <| IO.userError s!"invalid witness for {q.label} in {path}"
      fs := fs.push ⟨q,answer.isSome,env⟩
      i := i+1
    cursor.set i
    return fs
  let result ← run ask
  unless (← cursor.get) == answers.size do throw <| IO.userError s!"extra evidence in {path}"
  return result

end Fox.Proof
