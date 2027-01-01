import Fox.CLI.LiveTrace.Proof

open Lean (toJson Json)
open Fox Fox.CLI Fox.Migration Fox.Equivalence Fox.CLI.LiveTrace

#print axioms Call.prepared
#print axioms Trace.refutes
#print axioms Trace.requests
#print axioms Trace.answers
#print axioms Answers.conforms
#print axioms timed_sound
#print axioms schedule_sound
#print axioms schedule_impossible

private def expect (ok : Bool) (why : String) : IO Unit := do
  unless ok do throw (IO.userError why)

private def load (file : String) (delay := "5min") : IO DecisionPolicy := do
  let src ← IO.FS.readFile ("scientific-guide/uncertainty/instalments/" ++ file ++ ".fox")
  let .ordinary p ← IO.ofExcept (Portable.prepare (src.replace "5min" delay) []) | throw (IO.userError file)
  return {p with machine := p.program.runtime}

private def move : FrameMap.Map
  | ⟨"Waiting",[("round",.num n),("left",left)]⟩ =>
    ⟨if n == 1 then "Initial" else "Appeal",[("left",left)]⟩
  | s => s

private def file (n : Int) : Ordinary.Event :=
  .event ⟨"Office.File",[("round",.num n),("amount",.num 7777)]⟩
private def accept : Ordinary.Event := .event ⟨"Office.Accept",[]⟩
private def gap : ClockWindow.Range := ⟨1,2,by decide⟩
private def fresh (age : Nat) : Diff.Execution.Frame :=
  {saved := Json.mkObj [("state",toJson "fresh"),("ageMs",toJson age)]}

private def evidence (a b : DecisionPolicy) (word : Distinguish.Word) (ds : List Nat) :=
  Timing.verify gap a.machine b.machine move Ordinary.start 17 word ds

def main : IO Unit := do
  let a ← load "filing-1"
  let b ← load "manual"
  let start := (fresh 17,fresh 17)
  let path : Distinguish.Word := [(0,file 1),(0,accept)]
  let some ev := evidence a b path [3,1] | throw (IO.userError "missing typed witness")
  let some j := timed a b start ev | throw (IO.userError "missing public witness")
  let rows := steps j
  expect (rows.length == 2) "lost a public request"
  for (p,side) in [(a,"before"),(b,"after")] do
    let mut decoded := []
    for item in rows do
      let req := item.getObjValD (side ++ "Request")
      let reply := item.getObjValD (side ++ "Reply")
      let plan := Portable.Policy.ordinary {p with machine := Prepared.machine p.program}
      expect ((← IO.ofExcept (plan.decide req)) == reply) "prepared reply mismatch"
      decoded := (← IO.ofExcept (LiveTrace.read p side item)) :: decoded
    expect (decide (decoded.reverse = [(3,20,file 1),(1,1,accept)])) "wrong clock after filing"
  -- The new side is still fresh, but its saved age is off by one.
  -- Both clocks would reset on filing and both policies would still differ.
  expect (timed a b (fresh 17,fresh 18) ev).isNone "accepted wrong request age"
  let some shifted := Timing.verify gap a.machine b.machine move Ordinary.start 18 path [3,1]
    | throw (IO.userError "shifted history failed")
  let some later := timed a b (fresh 18,fresh 18) shifted
    | throw (IO.userError "shifted replay failed")
  for key in ["beforeReply","afterReply"] do
    let replies := fun j => (steps j).map (·.getObjValD key)
    expect (replies j == replies later) "the reset must hide the drift from both replies"
  let stale := Json.mkObj [("state",toJson "Done"),("ageMs",toJson 17)]
  expect (timed a b (fresh 17,{saved := stale}) ev).isNone "accepted a different root"
  -- Both rounds lead to Manual. Even comparing the last refusal and all
  -- delays would miss a substituted filing in the first request.
  let other : Distinguish.Word := [(0,file 2),(0,accept)]
  let some alt := evidence a b other [3,1] | throw (IO.userError "second refusal missing")
  expect (timed a b start alt).isSome "round two must replay"
  let some inputs := Diff.Exact.ordinaryWord a alt.word Ordinary.start 17
    | throw (IO.userError "input encoding failed")
  let result ← IO.ofExcept (LiveTrace.replay a b move Ordinary.start 17 start inputs)
  expect (confirm alt.deliveries result).isSome "correct round declined"
  expect (confirm ev.deliveries result).isNone "substituted round"
  expect (confirm [(3,20,file 2),(2,2,accept)] result).isNone "substituted gap"
  -- A separator is true as soon as the policies disagree. A complete
  -- public history also needs to account for every remaining delivery.
  let some longer := evidence a b (path ++ [(0,.wake)]) [3,1,1]
    | throw (IO.userError "early difference must still separate the typed path")
  expect (timed a b start longer).isNone "truncated history"
  -- Directly perturb the encoder boundary. Both fields are well typed
  -- and yield the same decision. Decoding the JSON restores schema order.
  let swapped : Ordinary.Event := .event ⟨"Office.File",[("amount",.num 7777),("round",.num 1)]⟩
  let reordered : Distinguish.Word := [(0,swapped),(0,accept)]
  let some perm := evidence a b reordered [3,1] | throw (IO.userError "field lookup changed")
  expect (timed a b start perm).isNone "noncanonical event passed exact replay"
  let attempt := fun word => schedule a b move Ordinary.start 17 gap word (fun _ => .ok start)
  let .ok _ := attempt path | throw (IO.userError "actual schedule failed")
  for word in [reordered,path ++ [(0,.wake)]] do
    let .error .replay := attempt word | throw (IO.userError "misclassified replay failure")
  let late : Distinguish.Word := [(0,file 1),(300001,.wake)]
  let .error .noSchedule := schedule a b move Ordinary.start 17 gap late
    (fun _ => .error "not needed") | throw (IO.userError "missing negative clock verdict")
  -- A changed deadline is visible as soon as the first filing has
  -- entered Waiting. Starting in Waiting needs no additional call.
  let slower ← load "manual" "6min"
  let .ok entered := schedule a slower move Ordinary.start 17 gap [(0,file 1)] (fun _ => .ok start)
    | throw (IO.userError "deadline after filing missing")
  let [step] := steps entered | throw (IO.userError "extra call before deadline difference")
  expect (step.getObjValD "difference" == toJson "deadline") "wrong final difference"
  let waiting : Ordinary.State := ⟨⟨"Waiting",[("round",.num 1),("left",.num 7777)]⟩,[]⟩
  let saved := fun (side : String) =>
    let reply := step.getObjValD (side ++ "Reply")
    let record := Json.mkObj (["state","fields","ageMs","stack"].map fun k => (k,reply.getObjValD k))
    ({saved := record} : Diff.Execution.Frame)
  let .ok initial := schedule a slower move waiting 0 gap []
    (fun _ => .ok (saved "before",saved "after")) | throw (IO.userError "initial deadline missing")
  expect ((steps initial).isEmpty && initial.getObjValD "beforeMs" == toJson 300000 &&
    initial.getObjValD "afterMs" == toJson 360000) "incorrect initial deadlines"
  IO.println "A reset hides a 1 ms drift from every reply. Deadline changes need one or zero calls."
  IO.println "Both rounds replay to Manual. Swapped inputs, clock drift, wrong roots and extra calls declined."
  IO.println "A reordered record separates the typed policies but fails exact decoding. A late wake has no schedule."
