import Fox.CLI.Diff.Contracts

/- Search for a short consequence of a changed decision.
   Only report a concrete replay from fresh. No negative result
   from this search is a claim of equivalence or unreachability. -/
namespace Fox.CLI.Diff
open Lean (toJson Json)

private def alphabet (m : Program) : Check (List Record) := do
  let mut events := []
  for n in m.annotations.filter (·.kind == "example") do
    let (env,_) ← exampleStart m n
    for st in n.all "step" do
      if st.has "wake" || st.has "undo" then continue
      let e ← sample m env m.events (st.one "request")
      if !events.contains e then events := e :: events
      if events.length == 64 then return events.reverse
  for (tag,fs) in m.events do
    if fs.isEmpty && tag != "after" then events := {tag} :: events
  return events.reverse.eraseDups.take 64

private structure Step where
  input : Record
  old : Answer
  new : Answer
  fell : Bool

private def successor (s : Record) : Answer → Record
  | .reject _ => s
  | .commit t _ => t

private def story (m : Program) (root : Node) (fmt : Display) (path : List Step) : Check Change := do
  let types := Scalar.literalTypes root
  let mut trace := #[]
  let title := if path.any (·.fell) then "From fresh, the new default leads to different work:"
    else "From fresh, the two handlers request different work:"
  let mut lines := [title]
  for step in path do
    let e ← recordOf m types [] m.events "port" step.input
    trace := trace.push <| Json.mkObj [("event",e),("before",Diagnostic.answerJson step.old),
      ("after",Diagnostic.answerJson step.new),("fellThrough",toJson step.fell)]
    let answers := if step.old == step.new then fmt.answer step.old
      else s!"before {fmt.answer step.old} / after {fmt.answer step.new}"
    let mark := if step.fell then " (now uses the default)" else ""
    lines := s!"  {fmt.record step.input}{mark}: {answers}" :: lines
  return change "work_trace" (String.intercalate "\n" lines.reverse)
    [("start",toJson "fresh"),("steps",.arr trace)]

private def traceable (m : Program) : Bool :=
  m.timers.isEmpty && !Recorded.journaled m && !m.annotations.any (·.kind == "undo") &&
    !(m.events ++ m.states ++ m.sinks).any (fun (_,fs) =>
      fs.any fun (_,ty) => m.types.lookup ty == some .key)

private def search (m n : Program) (root : Node) (fmt : Display)
    (events : List Record) (requireFallback : Bool) : Check (Option Change) := do
  let start := (Record.mk "fresh" [], Record.mk "fresh" [], false)
  let mut seen := #[start]
  let mut queue := #[(start, ([] : List Step))]
  for i in [:512] do
    let some ((x,y,diverged),path) := queue[i]? | break
    if path.length >= 8 then break
    for e in events do
      let a ← decideStep m x e
      let b ← decideStep n y e
      let fell := !diverged && a != b && (← m.route x.tag e.tag).explicit && !(← n.route y.tag e.tag).explicit
      -- Require the first difference to be caused by this specific edit.
      if requireFallback && !diverged && a != b && !fell then continue
      let changed := diverged || a != b
      let next := (successor x a,successor y b,changed)
      let steps := Step.mk e a b fell :: path
      if a.work != b.work then return some (← story m root fmt steps.reverse)
      if seen.size < 512 && !seen.contains next then
        seen := seen.push next
        queue := queue.push (next,steps)
  return none

def workTrace (m n : Program) (root : Node) (fmt : Display)
    (fallback : Bool) (seeds : List Record) : Check Change := do
  if !traceable m || !traceable n then
    return change "work_search" "No history search for processes with timers, keys in records, undo or journals."
      [("status",toJson "unsupported")]
  let events := (((← alphabet m) ++ (← alphabet n) ++ seeds).eraseDups).take 128
  if fallback then
    if let some trace ← search m n root fmt events true then return trace
  if let some trace ← search m n root fmt events false then return trace
  return change "work_search" "No different work found in the bounded search. Reachable effects remain inconclusive."
    [("status",toJson "inconclusive"),("inputCount",toJson events.length),
     ("maxSteps",toJson 8),("maxNodes",toJson 512)]

end Fox.CLI.Diff
