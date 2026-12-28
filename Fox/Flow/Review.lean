import Fox.Flow.Evidence

namespace Fox.Flow

private def intervalLabels (n : Numeric.Node) : Zone.Trace.Labels := fun alias r =>
  match n.parts.find? (·.name == alias) with
  | none => concreteRecord r
  | some p =>
    let fmt : Display := { field := fun _ field value =>
      if p.shape.fields.lookup field == some .key || p.range.lo == p.range.hi then toString value
      else s!"{p.range.lo}..{p.range.hi}" }
    fmt.record r

private def reachView (m : Model) (g : Reach) (plan : Option Numeric.Plan) : String := Id.run do
  let mut lines := #["| ID | Cases | Status | Successor IDs | One shortest path |",
    "| --- | --- | --- | --- | --- |"]
  for pop in g.nodes, targets in g.edges, i in [:g.nodes.size] do
    let status := if pop.all m.finished then "finished"
      else if targets.isEmpty then "deadlock" else "active"
    let succ := if targets.isEmpty then "none" else String.intercalate ", " (targets.map toString)
    let path := g.paths[i]!.replace "|" "\\|"
    let cases := match plan with
      | none => populationView pop
      | some numeric => populationView pop (intervalLabels numeric.nodes[i]!)
    lines := lines.push s!"| {i} | {cases} | {status} | {succ} | {path} |"
  return String.intercalate "\n" lines.toList

def Verification.writeReviewed (v : Verification) (dir : System.FilePath) (prove : Bool) : IO Unit := do
  let report := dir / (v.name ++ "-Flow.review.md")
  if ← report.pathExists then IO.FS.removeFile report
  v.write dir prove
  let status := if prove then "Lean checked the participant and flow certificates."
    else if v.zones.isSome then "The checker evaluated the assertions using clock zones."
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
  if !v.openInputs.isEmpty then sections := sections.push "## Inner flows"
  for (name,path,inlets) in v.openInputs do
    let inputs := if inlets.isEmpty then "none" else String.intercalate ", " inlets
    sections := sections.push s!"{name} is the flow {path}. Open inputs: {inputs}."
  for (path,checks) in v.leftOut do
    sections := sections.push s!"Not carried over from {path}: {String.intercalate ", " (checks.map fun c => s!"`{c}`")}."
  sections := sections.push "## Assertions from fresh"
  if v.checks.isEmpty then sections := sections.push "No temporal assertions declared."
  let queries := Flow.queries v.model v.checks
  for n in v.nested.flat.all "assertion", (k,a) in v.checks, (width,_) in queries do
    let assertion := assertionText n
    sections := sections.push s!"L{n.line} passed for population {k} — `{assertion}`."
    if k != width then sections := sections.push (cutoffSummary a k width ++ ".")
  if let some tables := v.zones then
    sections := sections.push "## Clock zones"
      |>.push "The checker worked backward from each assertion. Each control state stores the participants’ records, including undo history and journal credits. Clock bounds describe the ages that satisfy the assertion. Some control states may be unreachable."
    for k in sizes queries do
      let some (_,cs) := tables.find? (·.1 == Zone.width v.model k) | continue
      if Zone.factored v.model k then
        sections := sections.push s!"The {k} cases share a table of {cs.size} control states. A pending expiry still blocks new work across all cases."
      else if let some pins := Zone.symmetry queries k then
        let kept := if pins.isEmpty then "All cases are interchangeable."
          else "Fixed case indices are " ++ String.intercalate ", " (pins.map (fun i => toString (i+1))) ++ "."
        sections := sections.push s!"Population {k} has {cs.size} control states after symmetry reduction. {kept} Each timer stays with its case."
      else
        sections := sections.push s!"Population {k} has {cs.size} control states."
  else
    sections := sections.push "## Reachable configurations"
      |>.push "Case indices start at one. Key values are equality representatives scoped to a case. Each path shows one way to reach a configuration. Successors include all destinations before sink stuttering."
  if v.numeric.isSome then
    sections := sections.push "Each range includes both endpoints in storage units. Amounts on a path show one example."
  for g in v.graphs do
    sections := sections.push s!"### Population {g.size} with {g.nodes.size} reachable configurations"
      |>.push (reachView v.model g v.numeric)
  sections := sections.push "## Flow snapshot" |>.push (Review.sourceBlock v.source)
  for (_,_,src) in v.flows do sections := sections.push (Review.sourceBlock src)
  IO.FS.createDirAll dir
  IO.FS.writeFile report (String.intercalate "\n\n" sections.toList ++ "\n")

end Fox.Flow
