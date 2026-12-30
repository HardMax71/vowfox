import TestSupport.CLI

open Lean

namespace CLITests

private def release := "docs/examples/review/release.fox"

/-- Run a test in a copy of the folder that holds the Release example. -/
private def withReview (test : System.FilePath → IO Unit) : IO Unit := IO.FS.withTempDir fun dir => do
  let copy := dir / "review"
  discard <| run {cmd := "cp", args := #["-R", "docs/examples/review", copy.toString]}
  test copy

private def openInputs : IO Unit := do
  let text ← vowfox #["check", release]
  contains text "Images is the flow Publication. Open inputs: accept Images.Editorial.Reviewer.Sign, \
    accept Images.Legal.Reviewer.Sign\n"
  contains text "Not carried over from Publication: possible (Legal.Pending), possible (finished)\n"
  expect (← one #["check", release]) <| json% {
    graphs: [{cases: 1, configurations: 6}],
    innerFlows: [{alias: "Text", module: "Publication"}, {alias: "Images", module: "Publication",
      inlets: ["accept Images.Editorial.Reviewer.Sign", "accept Images.Legal.Reviewer.Sign"]}],
    notCarriedOver: [{module: "Publication", checks: ["possible (Legal.Pending)", "possible (finished)"]}]}
  expect (← one #["check", "docs/examples/review/flow.fox"]) <| json% {innerFlows: [], notCarriedOver: []}

private def threeLevels : IO Unit := withReview fun dir => do
  let season := s!"{dir}/season.fox"
  IO.FS.writeFile season "flow Season {
  use Release as Spring
  use Release as Autumn
  link Spring.Images.Legal.Approval.Signed -> Autumn.Text.Editorial.Desk.Submit
  check always(Autumn.Images.Legal.Signed implies Spring.Text.Editorial.Signed)
}\n"
  expect (← one #["check", season]) <| json% {
    graphs: [{configurations: 10}],
    innerFlows: [{alias: "Spring"}, {alias: "Autumn", inlets: ["accept Autumn.Text.Editorial.Reviewer.Sign",
      "accept Autumn.Text.Legal.Reviewer.Sign", "accept Autumn.Images.Editorial.Reviewer.Sign",
      "accept Autumn.Images.Legal.Reviewer.Sign"]}],
    notCarriedOver: [{module: "Release", checks: ["possible (finished)"]}, {module: "Publication"}]}

/-- An inner check is checked again, and a failure points at the `use` that brought it. -/
private def failedInnerCheck : IO Unit := withReview fun dir => do
  let inner := dir / "flow.fox"
  let src ← IO.FS.readFile inner
  for claim in ["always(not Legal.Signed)","((always(not Legal.Signed)))","(AG(not Legal.Signed))"] do
    IO.FS.writeFile inner (← swap src "check possible(finished)" ("check " ++ claim))
    let text ← vowfox #["check", s!"{dir}/release.fox"] 1
    contains text "release.fox:2:3"
    contains text "Text.Legal.Reviewer.Sign"
  for claim in ["(always(not Legal.Signed) or Editorial.Pending)", "((always(not deadlock)))",
      "(always(Legal.Signed implies AX(Editorial.Signed)))", "(always(not finished))"] do
    IO.FS.writeFile inner (← swap src "check possible(finished)" ("check " ++ claim))
    let result ← one #["check", s!"{dir}/release.fox"]
    require ((← items result "notCarriedOver.0.checks").size == 2) "global or compound child assertion moved"
    require ((← items result "innerFlows.0.carriedChecks").size == 1) "missing local check"
    contains (← string result "innerFlows.1.carriedChecks.0") "Images.Legal.Signed"

/-- A proof depends on the inner flow, not only on the processes. -/
private def staleInnerFlow : IO Unit := withReview fun dir => do
  let source := s!"{dir}/release.fox"
  let proof := s!"{dir}/proof/Release-Flow.lean"
  discard <| vowfox #["prove", "--out", s!"{dir}/proof", source]
  discard <| vowfox #["verify", source, proof]
  IO.FS.withFile (dir / "flow.fox") .append (·.putStr "// changed\n")
  contains (← vowfox #["verify", source, proof] 1) "stale or changed artifact"

private def refused (body : String) (parts : List String) : IO Unit := withReview fun dir => do
  IO.FS.writeFile (dir / "first.fox") "flow First { use Second as Next check possible(finished) }\n"
  IO.FS.writeFile (dir / "second.fox") "flow Second { use First as Next check possible(finished) }\n"
  let source := s!"{dir}/outer.fox"
  IO.FS.writeFile source s!"flow Outer \{\n{body}\n  check possible(finished)\n}\n"
  let text ← vowfox #["check", source] 1
  for part in parts do contains text part

/-- A flow and a process may have the same name, because only a process takes `finish`. -/
private def sameName : IO Unit := withReview fun dir => do
  IO.FS.writeFile (dir / "step.fox")
    (← swap (← IO.FS.readFile (dir / "step.fox")) "module Publishing.Review" "module Publication")
  IO.FS.writeFile (dir / "flow.fox")
    (← swap (← IO.FS.readFile (dir / "flow.fox")) "use Publishing.Review" "use Publication")
  expect (← one #["check", s!"{dir}/release.fox"]) <| json% {graphs: [{configurations: 6}]}

private def coverage : IO Unit := do
  let text ← vowfox #["replay", "--exact", "--coverage", release, "docs/examples/replay/release.json",
    "docs/examples/replay/release.jsonl"]
  contains text "Text.Editorial (Publishing.Review): 2/3 explicit branches"
  contains text "Images.Legal (Publishing.Review): 2/3 explicit branches"

def nested : List Case := [
  ("open inputs of an inner flow", openInputs),
  ("three levels of flows", threeLevels),
  ("failed inner check", failedInnerCheck),
  ("changed inner flow", staleInnerFlow),
  ("flow and process with one name", sameName),
  ("branch coverage inside inner flows", coverage),
  ("flow that contains itself", refused "  use First as Loop"
    ["flow contains itself: First in Second in First in Outer", "outer.fox:2:3"]),
  ("finish after a flow", refused "  use Publication as Text finish Signed"
    ["Publication is a flow there, `use` takes it without `finish`"]),
  ("process without finish", refused "  use Publishing.Review as Text"
    ["Publishing.Review is a process there, `use` takes it with `finish`"]),
  ("alias used twice", refused "  use Publication as Text\n  use Release as Text"
    ["duplicate `Text`", "outer.fox:3"]),
  ("offer for an inner input", refused
    "  use Publication as Text\n  offer Text.Legal.Reviewer.Sign(document = \"d\")"
    ["offer can't set an input inside Text yet, write it in the inner flow", "outer.fox:3:3"]),
  ("link into a closed input", refused
    "  use Release as All\n  link All.Text.Legal.Approval.Signed -> All.Images.Editorial.Desk.Submit"
    ["All.Images.Editorial.Desk.Submit is not an open input of the inner flow", "outer.fox:3:3"])
]

end CLITests

def main : IO UInt32 := CLITests.runCases (pure CLITests.nested)
