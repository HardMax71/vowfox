import TestSupport.CLI

open Lean

namespace CLITests

private abbrev pipes : IO.Process.StdioConfig := {stdin := .piped, stdout := .piped}

private structure Session where
  server : IO.Process.Child pipes
  nextId : IO.Ref Nat

private def Session.send (session : Session) (message : Json) : IO Unit := do
  session.server.stdin.putStrLn message.compress
  session.server.stdin.flush

/-- Read up to the answer to one request. Notifications in between have no id. -/
private partial def Session.answer (session : Session) (id : Nat) : IO Json := do
  let line ← session.server.stdout.getLine
  require (!line.isEmpty) s!"the server stopped before it answered request {id}"
  let message ← parse line
  if field? message "id" == some (toJson id) then get message "result"
  else session.answer id

private def Session.request (session : Session) (method : String) (params : Json) : IO Json := do
  let id ← session.nextId.modifyGet fun id => (id, id + 1)
  session.send <| json% {jsonrpc: "2.0", id: $id, method: $method, params: $params}
  session.answer id

private def withServer (test : Session → IO Unit) : IO Unit := do
  let binary ← IO.FS.realPath ".lake/build/bin/vowfox"
  let server ← IO.Process.spawn {
    toStdioConfig := pipes, cmd := "uv", args := #["run", "--script", "integrations/vowfox_mcp.py"],
    env := #[("VOWFOX_BIN", some binary.toString)], setsid := true}
  let session := {server, nextId := ← IO.mkRef 1}
  try
    discard <| session.request "initialize" <| json% {
      protocolVersion: "2025-06-18", capabilities: {},
      clientInfo: {name: "cli-tests", version: "1"}}
    session.send <| json% {jsonrpc: "2.0", method: "notifications/initialized"}
    test session
  finally
    server.kill
    discard server.wait

private def Session.call (session : Session) (tool : String) (arguments : Json) : IO Json := do
  let reply ← session.request "tools/call" <| json% {name: $tool, arguments: $arguments}
  same (← get reply "isError") false s!"error flag of {reply.compress}"
  get reply "structuredContent"

private def limitProject : IO Json := do
  return json% {files: {"limit.fox": $(← IO.FS.readFile limit)}, entry: "limit.fox"}

private def recorded (name : String) : IO Json := do
  let mapping ← parse (← IO.FS.readFile s!"docs/examples/replay/{name}.json")
  let log ← IO.FS.readFile s!"docs/examples/replay/{name}.jsonl"
  return json% {mapping: $mapping, log: $log}

private def listTools : IO Unit := withServer fun session => do
  let tools ← items (← session.request "tools/list" (json% {})) "tools"
  let names ← tools.mapM (string · "name")
  require (names.toList.mergeSort ==
    ["ask", "check", "decide", "describe", "diff", "prove", "replay", "replay_history", "review_migration"])
    s!"unexpected tools {names}"

private def checkAndProve (tool status : String) : IO Unit := withServer fun session => do
  expect (← session.call tool (← limitProject)) <| json% {status: $status}

private def protectedRewrite : IO Unit := withServer fun session => do
  let project ← limitProject
  let approved ← get project "files"
  let changed := (← IO.FS.readFile limit).replace " 5000" " 5001"
  let check := project.mergeObj (json% {approved: $approved})
  expect (← session.call "check" check) <| json% {status: "ok", obligationsUnchanged: true}
  let other := check.setObjVal! "files" (json% {"limit.fox": $changed})
  expect (← session.call "check" other) <| json% {status: "changed", obligationsUnchanged: false}

private def identicalProcesses : IO Unit := withServer fun session => do
  let files ← get (← limitProject) "files"
  let reply ← session.call "diff" <| json% {before: $files, after: $files, entry: "limit.fox"}
  expect reply <| json% {status: "unchanged"}

private def exactLoop : IO Unit := withServer fun session => do
  let old ← IO.FS.readFile "docs/examples/heartbeat.fox"
  let edit := old.replace "OneNotice" "SingleNotice"
  let reply ← session.call "diff" <| json% {
    before: {"loop.fox": $old}, after: {"loop.fox": $edit}, entry: "loop.fox", exact: true}
  expect reply <| json% {status: "equivalent", certified: false, contractsCompared: false}
  same (← get reply "checks.0.states") (toJson 3)

private def integerCells : IO Unit := withServer fun session => do
  let old ← IO.FS.readFile limit
  let edit := old.replace "when amount < 5000" "when amount < 4999 or amount == 4999"
  let reply ← session.call "diff" <| json% {
    before: {"limit.fox": $old}, after: {"limit.fox": $edit}, entry: "limit.fox", exact: true}
  expect reply <| json% {status: "equivalent", method: "symbolic guards", contractsCompared: false}
  same (← get reply "checks.0.cells") (toJson 3)
  same (← get reply "checks.0.excludedCells") (toJson 5)

private def checkoutChange : IO Unit := withServer fun session => do
  let flow ← IO.FS.readFile "docs/examples/advanced/checkout.fox"
  let old ← IO.FS.readFile "docs/examples/advanced/stripe.fox"
  let edit := (old.replace "30min" "31min").replace "1800001ms" "1860001ms"
  let project := fun (src : String) => json% {"checkout.fox": $flow, "stripe.fox": $src}
  let reply ← session.call "diff" <| json% {
    before: $(project old), after: $(project edit), entry: "checkout.fox"}
  expect reply <| json% {status: "changed", certified: false}
  let trace ← get reply "changes.0"
  expect trace <| json% {kind: "execution_trace", difference: "availability"}
  same (← get trace "afterScheduling.beforeWork.1.port") "Cart.Desk.Reconcile"
  same (← get trace "afterScheduling.afterWork.0.port") "Cart.Stock.Ship"

private def timedGuards : IO Unit := withServer fun session => do
  let dir : System.FilePath := "scientific-guide/uncertainty/cold-chain"
  let flow ← IO.FS.readFile (dir / "flow.fox")
  let old ← IO.FS.readFile (dir / "inspection.fox")
  let edit := (old.replace "5min" "300000ms").replace "when celsius < 8" "when not (celsius >= 8)"
  let project := fun (src : String) => json% {"flow.fox": $flow, "inspection.fox": $src}
  let result ← session.call "diff" <| json% {
    before: $(project old), after: $(project edit), entry: "flow.fox", exact: true}
  expect result <| json% {status: "equivalent", method: "linked decision agreement", contractsCompared: false}
  same (← get result "checks.0.cells") (Lean.toJson 2)

private def substitution : IO Unit := withServer fun session => do
  let overlay : System.FilePath := "scientific-guide/uncertainty/substitution"
  let sales : System.FilePath := "docs/examples/dispatch"
  let common ← ["sale.fox","types.fox"].mapM fun (file : String) => do
    pure (file,toJson (← IO.FS.readFile (sales / file)))
  let flow ← IO.FS.readFile (overlay / "flow.fox")
  let project := fun dir => do
    let pack ← IO.FS.readFile (dir / "pack.fox")
    pure (Json.mkObj (("pack.fox",toJson pack) :: ("flow.fox",toJson flow) :: common))
  let result ← session.call "diff" <| json% {
    before: $(← project sales), after: $(← project overlay), entry: "flow.fox", exact: true}
  expect result <| json% {status: "equivalent", method: "child substitution"}
  same (← get result "checks.0.localTransitions") (Lean.toJson 8)
  same (← get result "checks.0.deliveries.0.event.fields.parcel") "X"
  let paired := overlay / "paired"
  let inputs ← ["types.fox","sale.fox","relay.fox"].mapM fun (file : String) => do
    pure (file,toJson (← IO.FS.readFile (paired / file)))
  for (entry,method) in [("flow.fox","child substitution"),("via-relay.fox","case closure")] do
    let flow ← IO.FS.readFile (paired / entry)
    let bundle := fun dir => do
      let pack ← IO.FS.readFile (dir / "pack.fox")
      pure (Json.mkObj (("pack.fox",toJson pack) :: ("flow.fox",toJson flow) :: inputs))
    let pairedResult ← session.call "diff" <| json% {
      before: $(← bundle paired), after: $(← bundle overlay), entry: "flow.fox", exact: true}
    expect pairedResult <| json% {status: "equivalent", method: $(toJson method)}
    if entry == "flow.fox" then
      same (← get pairedResult "checks.0.maxInputBlock") (toJson 2)
      same (← get pairedResult "checks.0.children.1.inputBlocks.0.0.fields.parcel")
        (← get pairedResult "checks.0.children.1.inputBlocks.0.1.fields.parcel")
    else
      same (← get pairedResult "checks.0.caseTransitions") (toJson 6)

private def journal : IO Unit := withServer fun session => do
  let core ← before (← IO.FS.readFile "docs/examples/printing.fox") "history Recount"
  let files := fun (src : String) => Json.mkObj [("orders.fox",toJson src)]
  let old := files core
  let info ← session.call "describe" <| json% {files: $old, entry: "orders.fox"}
  expect info <| json% {protocol: "journal", prior: ["history", "checkpoint"], scope: ["caseId", "edition"]}
  let rewrite := files (core.replace "left = event.left)" "left = event.left + 0)")
  let changed := files (core.replace "correct by Press" "correct by Desk")
  let exact ← session.call "diff" <| json% {
    before: $old, after: $rewrite, entry: "orders.fox", exact: true}
  expect exact <| json% {status: "equivalent", method: "journal decision agreement"}
  same (← get exact "checks.0.authorities.correct") (toJson "Press")
  same (← get exact "checks.0.outputCells") (toJson 1)
  let saved ← session.call "decide" <| json% {files: $old, entry: "orders.fox", request: {
    scope: {caseId: "A", edition: "1"},
    history: [{id: "open", revision: 0, event: {port: "Desk.Start", fields: {job: "J", total: 12}}}],
    id: "count", revision: 1, event: {port: "Press.Count", fields: {job: "J", left: 8}}}}
  let batch := json% {edition: 1, rows: [{caseId: "A", revision: 2, saved: $(← get saved "checkpoint")}]}
  let review := fun (target : Json) => session.call "review_migration" <| json% {
    before: $old, after: $target, entry: "orders.fox",
    snapshot: {roster: ["A"], reviewed: $batch, current: $batch, targetEdition: 2}}
  expect (← review rewrite) <| json% {status: "eligible", installed: false}
  let loss ← review changed
  expect loss <| json% {status: "retained", rootCaseId: "A", installed: false}
  same (← get loss "witness.steps.0.event.fields.receipt") (toJson "count")
  same (← get loss "witness.retryChecks.0.reason") (toJson "Duplicate")
  same (← get loss "witness.after.reason") (toJson "Unauthorized")
  require (field? loss "replacement" == none) "exposed a partial migration"

private def askAtLimit : IO Unit := withServer fun session => do
  let old ← IO.FS.readFile limit
  let edit := (old.replace "< 5000" "<= 5000").replace ">= 5000" "> 5000"
  let files := fun src => Json.mkObj [("limit.fox",Json.str src)]
  let args := json% {candidates: [$(files old),$(files edit)], entry: "limit.fox",
    panel: [{request: {state: "fresh", event: {port: "Desk.Request", fields: {amount: 5000}}}}]}
  let reply ← session.call "ask" args
  expect reply <| json% {status: "ask", inputLine: 1, worstCaseQuestions: 1}
  same (← get reply "possibleReplies.0.files") <| json% ["candidate1/limit.fox"]

  let generated ← session.call "ask" <| json% {
    candidates: [$(files old),$(files edit)], entry: "limit.fox", auto: true}
  expect generated <| json% {status: "ask", suggestedFact: "state"}
  same (← get generated "request.event.fields.amount") (Lean.toJson 5000)
  let answer := json% {request: $(← get generated "request"), confirmed: {state: "Review"},
    provenance: {kind: "client", ref: "meeting 2"}}
  let done ← session.call "ask" <| json% {
    candidates: [$(files old),$(files edit)], entry: "limit.fox", auto: true, panel: [$answer]}
  expect done <| json% {status: "one_remaining", survivors: ["candidate1/limit.fox"]}
  same (← get done "evidenceComparison.baseline") "candidate1/limit.fox"
  same (← get done "evidenceComparison.changes.0") <| json% {
    candidate: "candidate2/limit.fox", line: 1, matchedBefore: true, matchedAfter: false,
    lost: ["state"], gained: [], provenance: {kind: "client", ref: "meeting 2"}}
  same (← get done "evidenceComparison.bySource.0") <| json% {
    provenance: {kind: "client", ref: "meeting 2"}, lines: [1],
    candidates: [
      {candidate: "candidate1/limit.fox", unmatchedLines: [], lostLines: [], gainedLines: []},
      {candidate: "candidate2/limit.fox", unmatchedLines: [1], lostLines: [1], gainedLines: []}]}
  let log := json% {request: $(← get generated "request"), confirmed: {state: "Auto"},
    provenance: {kind: "log", ref: "trace 7"}}
  let conflict ← session.call "ask" <| json% {
    candidates: [$(files old),$(files edit)], entry: "limit.fox", panel: [$answer, $log]}
  expect conflict <| json% {status: "contradiction", conflictLines: [1,2], certified: false}
  same (← get conflict "evidenceComparison.changes.1") <| json% {
    candidate: "candidate2/limit.fox", line: 2, matchedBefore: false, matchedAfter: true,
    lost: [], gained: ["state"], provenance: {kind: "log", ref: "trace 7"}}

private def reviewLive : IO Unit := withServer fun session => do
  let src ← IO.FS.readFile "docs/examples/heartbeat.fox"
  let files := Json.mkObj [("heartbeat.fox",Json.str src)]
  let batch := json% {edition: 1, rows: [
    {caseId: "A", revision: 3, saved: {state: "Waiting", fields: {}, ageMs: 42, stack: []}}]}
  let reply ← session.call "review_migration" <| json% {
    before: $files, after: $files, entry: "heartbeat.fox",
    source: {roster: ["A"], current: $batch},
    snapshot: {roster: ["A"], reviewed: $batch, current: $batch, targetEdition: 2}}
  expect reply <| json% {status: "eligible", installed: false, sourceCompared: true}
  same (← get reply "replacement.edition") (Lean.toJson 2)

private def reviewLayout : IO Unit := withServer fun session => do
  let dir : System.FilePath := "docs/examples/upgrade"
  let before ← IO.FS.readFile (dir / "before.fox")
  let after ← IO.FS.readFile (dir / "after.fox")
  let layout ← IO.FS.readFile (dir / "map.fox")
  let batch := json% {edition: 1, rows: [
    {caseId: "A", revision: 3, saved: {state: "Waiting", fields: {job: "J"}, ageMs: 300000, stack: []}}]}
  let args := json% {
    before: {"job.fox": $before}, after: {"job.fox": $after}, entry: "job.fox", layout: $layout,
    snapshot: {roster: ["A"], reviewed: $batch, current: $batch, targetEdition: 2}}
  let reply ← session.call "review_migration" args
  same (← get reply "replacement.rows.0.saved") <| json% {
    state: "Submitted", fields: {job: "J"}, ageMs: 300000, stack: []}
  let modDir : System.FilePath := "scientific-guide/uncertainty/instalments"
  let old ← IO.FS.readFile (modDir / "filing-1.fox")
  let manual ← IO.FS.readFile (modDir / "manual.fox")
  let split ← IO.FS.readFile (modDir / "split.fox")
  let saved := json% {state: "Waiting", fields: {round: 1, left: 7787}, ageMs: 299990, stack: []}
  let cut := json% {edition: 1, rows: [{caseId: "A", revision: 3, saved: $saved}]}
  let timed ← session.call "review_migration" <| json% {
    before: {"job.fox": $old}, after: {"job.fox": $manual}, entry: "job.fox", layout: $split,
    snapshot: {roster: ["A"], reviewed: $cut, current: $cut, targetEdition: 2,
      callGapMs: {min: 1, max: 1}}}
  expect timed <| json% {status: "retained", installed: false, callGapMs: {min: 1, max: 1}}
  same (← get timed "witness.steps.10.afterMs") (Lean.toJson 1)
  same (← get timed "witness.steps.10.beforeRequest.ageMs") (Lean.toJson 300000)
  let both := args.setObjVal! "entitlements" (.str layout)
  let refused ← session.request "tools/call" <| json% {name: "review_migration", arguments: $both}
  expect refused <| json% {isError: true}

private def reviewEntitlements : IO Unit := withServer fun session => do
  let dir : System.FilePath := "scientific-guide/uncertainty/entitlements"
  let project := fun name => do
    let text ← IO.FS.readFile (dir / name)
    pure (Json.mkObj [("club.fox",Json.str text)])
  let old ← project "before.fox"
  let snapshot ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "holders.json")))
  let review := fun rule name => do
    let rights ← IO.FS.readFile (dir / rule)
    let proposal ← project name
    session.call "review_migration" <| json% {
      before: $old, after: $proposal, entry: "club.fox", snapshot: $snapshot, entitlements: $rights}
  let ok ← review "promise.fox" "approved.fox"
  expect ok <| json% {status: "eligible", installed: false}
  same (← get ok "replacement.edition") (Lean.toJson 2)
  let loss ← review "promise.fox" "loss.fox"
  expect loss <| json% {status: "retained", rootCaseId: "member-3", installed: false}
  same (← get loss "witness.violation.contract") (Json.str "Bonus")
  let rebalanced ← review "paired.fox" "rebalanced.fox"
  expect rebalanced <| json% {status: "eligible", installed: false}
  same (← get rebalanced "entitlements.clauses.0.perRequests") (Lean.toJson 2)
  let missed ← review "paired.fox" "loss.fox"
  expect missed <| json% {status: "retained", rootCaseId: "member-3"}
  same (← get missed "witness.violation.after") (Lean.toJson 21)

private def describeDeadline : IO Unit := withServer fun session => do
  let source ← IO.FS.readFile "docs/examples/deadline.fox"
  let project := json% {entry: "ticket.fox", files: {"ticket.fox": $source}}
  let info ← session.call "describe" project
  expect info <| json% {
    status: "described", protocol: "ordinary", wireFormat: "vowfox.jsonl/1",
    sourceCertified: false, certified: false}
  let some ready := field? (← get info "events") "Agent.Ready"
    | throw <| IO.userError "missing public event"
  expect (← get ready "fields.attempt") <| json% {kind: "integer", min: 1, max: 2}
  let due ← get info "states.Waiting.firstExpiryMs"
  same due (toJson 300001)
  let result ← session.call "decide" <| project.mergeObj <| json% {request: {
    state: "Waiting", fields: {attempt: 1}, ageMs: $due, event: "Desk.Retry"}}
  expect result <| json% {decision: "reject", state: "Queued", requests: [
    {port: "AI.Cancel"}, {port: "People.Assign"}]}
  let requests ← get info "requests"
  for item in ← items result "requests" do
    let port ← string item "port"
    require (field? requests port).isSome s!"undeclared work {port}"

private def refusedDescription : IO Unit := withServer fun session => do
  let source ← IO.FS.readFile "docs/examples/credit.fox"
  let files := json% {"credit.fox": $source}
  let reply ← session.call "describe" <| json% {files: $files, entry: "credit.fox"}
  expect reply <| json% {status: "failed", exitCode: 1}
  require (field? reply "events" == none) "published an interface with missing coverage"
  let invalid ← session.request "tools/call" <| json% {
    name: "describe", arguments: {files: $files, entry: "missing.fox"}}
  expect invalid <| json% {isError: true}

private def decisionAtLimit : IO Unit := withServer fun session => do
  let request := (← limitProject).mergeObj <| json% {
    request: {state: "fresh", event: {port: "Desk.Request", fields: {amount: 5000}}}}
  expect (← session.call "decide" request) <| json% {state: "Review"}
  let explained ← session.call "decide" <| request.mergeObj <| json% {explain: true}
  same (← get explained "explanations.0.contracts.0.name") "AtLimitOrMore"

private def replayProcess : IO Unit := withServer fun session => do
  let request := (← limitProject).mergeObj (← recorded "limit")
  expect (← session.call "replay" request) <| json% {matched: 3}
  let covered ← session.call "replay" <| request.mergeObj <| json% {coverage: true}
  expect covered <| json% {branchCoverage: {covered: 2}}

private def replayHistory : IO Unit := withServer fun session => do
  let src ← IO.FS.readFile "docs/examples/deadline.fox"
  let invoke := fun (data : String) => session.call "replay_history" <| json% {
    files: {"deadline.fox": $src}, entry: "deadline.fox", history: $data}
  let result ← invoke (← IO.FS.readFile "docs/examples/replay/race.json")
  expect result <| json% {status: "ambiguous", possible: true, universal: false}
  for key in ["matching","contrary"] do
    require ((← items result key).size == 2) s!"incomplete {key} schedule"
  expect (← invoke "{}") <| json% {status: "invalid", exitCode: 2}
  let raw ← IO.ofExcept (Json.parse (← IO.FS.readFile "docs/examples/replay/race.json"))
  let batch := json% {cases: [$(raw.setObjVal! "caseId" (toJson "A")),
    $(raw.setObjVal! "caseId" (toJson "B"))]}
  let both ← invoke batch.compress
  expect both <| json% {status: "ambiguous", possible: true, universal: false}
  require ((← items both "cases").size == 2) "missing case report"

private def replayFlow : IO Unit := withServer fun session => do
  let mut files := []
  for file in ← System.FilePath.readDir "docs/examples/dispatch" do
    if file.path.extension == some "fox" then
      files := (file.fileName, toJson (← IO.FS.readFile file.path)) :: files
  let project := json% {files: $(Json.mkObj files), entry: "flow.fox"}
  let info ← session.call "describe" project
  expect info <| json% {protocol: "flow", scope: ["populationId", "edition"]}
  let events ← get info "events"
  require (field? events "Sale.Store.Purchase").isSome "public sale port missing"
  require (field? events "Pack.Warehouse.Prepare" == none) "internal link exposed as a caller input"
  let request := ((← recorded "dispatch").mergeObj project).setObjVal! "coverage" (toJson true)
  let coverage ← get (← session.call "replay" request) "branchCoverage"
  same (← get coverage "blocked") <| json% {capacity: 1, refusal: 1, finished: 0}
  expect coverage <| json% {participants: {Pack: {covered: 3}}}

private def invalidFilename (name : String) : IO Unit := withServer fun session => do
  let files := Json.mkObj [(name, ← IO.FS.readFile limit)]
  let reply ← session.request "tools/call" <| json% {
    name: "check", arguments: {entry: $name, files: $files}}
  expect reply <| json% {isError: true}

def mcp : List Case := [
  ("list tools", listTools),
  ("check", checkAndProve "check" "ok"),
  ("protected-rewrite", protectedRewrite),
  ("prove", checkAndProve "prove" "proved"),
  ("identical processes", identicalProcesses),
  ("exact loop comparison", exactLoop),
  ("integer guard cells", integerCells),
  ("compare checkout dependencies", checkoutChange),
  ("timed participant decisions", timedGuards),
  ("child substitution", substitution),
  ("journal comparison and live retry", journal),
  ("ask at the limit", askAtLimit),
  ("review a live edition", reviewLive),
  ("review a live layout", reviewLayout),
  ("review a promised bonus", reviewEntitlements),
  ("describe a deadline and use its first expiry", describeDeadline),
  ("refuse partial or missing source descriptions", refusedDescription),
  ("decision at the limit", decisionAtLimit),
  ("replay a process", replayProcess),
  ("replay overlapping calls", replayHistory),
  ("replay a flow", replayFlow)
] ++ ["../escape.fox", "/outside.fox", "--help", "data.lean"].map fun name =>
  (s!"invalid filename {name}", invalidFilename name)

end CLITests

def main : IO UInt32 := CLITests.runCases (pure CLITests.mcp)
