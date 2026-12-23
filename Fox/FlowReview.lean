import Fox.Flow

namespace Fox.Flow

private def populationView (pop : Population) :=
  String.intercalate " / " (pop.toList.zipIdx.map fun (c,i) =>
    let states := c.map fun (alias,slot) =>
      let fields := slot.state.fields.map fun (name,value) => s!"{name} = {value.val []}"
      let args := if fields.isEmpty then "" else "(" ++ String.intercalate ", " fields ++ ")"
      let age := if slot.age == 0 then "" else s!" at {slot.age} ms"
      alias ++ "." ++ slot.state.tag ++ args ++ age
    s!"[{i+1}] " ++ String.intercalate ", " states)

private def reachView (m : Model) (g : Reach) : String := Id.run do
  let mut lines := #["| ID | Cases | Status | Successor IDs | One shortest path |",
    "| --- | --- | --- | --- | --- |"]
  for pop in g.nodes, targets in g.edges, i in [:g.nodes.size] do
    let status := if pop.all m.finished then "finished"
      else if targets.isEmpty then "deadlock" else "active"
    let succ := if targets.isEmpty then "none" else String.intercalate ", " (targets.map toString)
    let path := g.paths[i]!.replace "|" "\\|"
    lines := lines.push s!"| {i} | {populationView pop} | {status} | {succ} | {path} |"
  return String.intercalate "\n" lines.toList

def Verification.writeReviewed (v : Verification) (dir : System.FilePath) (prove : Bool) : IO Unit := do
  let report := dir / (v.name ++ "-Flow.review.md")
  if ← report.pathExists then IO.FS.removeFile report
  v.write dir prove
  let doc ← IO.ofExcept (Parser.parse v.source)
  let status := if prove then "Lean checked the participant and flow certificates."
    else "The checker explored the reachable configurations and evaluated the assertions."
  let scope := if v.inlets.isEmpty then "No external inputs."
    else "External inputs — " ++ String.intercalate ", " v.inlets
  let mut sections := #[
    "# " ++ v.name ++ " flow review", status, scope,
    "An offer fixes a single payload. An accepted port admits every typed payload. Edges represent successful batches. Paths have no fairness assumption and stutter at sinks. A deadlock is an unfinished sink.",
    "## Participants"]
  for (name,r) in v.participants do
    let file := (r.program.name.replace "." "_") ++ ".review.md"
    let aliases := (v.model.roles.filter (·.2.program.name == name)).map Prod.fst
    sections := sections.push s!"[{name}]({file}) as {String.intercalate ", " aliases} — {r.reviewSummary}."
  sections := sections.push "## Assertions from fresh"
  if v.checks.isEmpty then sections := sections.push "No temporal assertions declared."
  for n in doc.all "assertion", (k,_) in v.checks do
    let assertion := (n.one "proposition").fold fun op _ children =>
      if children.isEmpty then op else String.intercalate " " children
    let assertion := assertion.replace " . " "." |>.replace "( " "(" |>.replace " )" ")"
      |>.replace " [ " "[" |>.replace " ]" "]"
    sections := sections.push s!"L{n.line} passed for population {k} — `{assertion}`."
  sections := sections.push "## Reachable configurations"
    |>.push "Case indices start at one. Key values are equality representatives scoped to a case. Each path shows one way to reach a configuration. Successors include all destinations before sink stuttering."
  for g in v.graphs do
    sections := sections.push s!"### Population {g.size} with {g.nodes.size} reachable configurations"
      |>.push (reachView v.model g)
  sections := sections.push "## Flow snapshot" |>.push (Review.sourceBlock v.source)
  IO.FS.createDirAll dir
  IO.FS.writeFile report (String.intercalate "\n\n" sections.toList ++ "\n")

end Fox.Flow
