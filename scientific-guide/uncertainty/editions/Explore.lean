import Fox.Flow
open Fox Fox.Flow

-- Enumerate the complete transition relation on reachable triples.
def visit (label : String) (m : Model) : IO Unit := do
  let mut seen := #[initial m 3]
  let mut current := 0
  while current < seen.size do
    let p := seen[current]!
    unless allowed m p do throw (IO.userError "bad source population")
    let showTags := fun (q : Population) =>
      String.intercalate "," (q.toList.map fun c => (c.lookup "Pass").get!.state.tag)
    for i in [0:3] do
      for ep in m.accepts do
        let a := Host.Attempt.mk i p[i]! (Host.message m ep [])
        let word := s!"{label} {showTags p} {i} {ep.2}"
        match Host.dispatch m p a with
        | .error msg => throw (IO.userError msg)
        | .ok none => IO.println s!"{word} - -"
        | .ok (some batch) =>
          unless seen.contains batch.population do seen := seen.push batch.population
          let [("Pass",w)] := batch.work | throw (IO.userError "expected one operation")
          unless w.fields.isEmpty do throw (IO.userError "unexpected payload")
          IO.println s!"{word} {showTags batch.population} {w.tag}"
    current := current + 1
  let showTags := fun (q : Population) => q.toList.map fun c => (c.lookup "Pass").get!.state.tag
  unless (seen.map showTags).toList.eraseDups.length == seen.size do
    throw (IO.userError "visible tags lose information")

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected working directory")
  for label in ["Original","Smaller","Reserved"] do
    let file := System.FilePath.mk dir / (label ++ ".fox")
    let v ← Fox.Flow.analyze dir (← IO.FS.readFile file)
    visit label v.model
