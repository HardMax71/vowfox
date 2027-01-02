import TestSupport.Proof
import Fox.Portable.DecisionProof
import Fox.CLI.LiveLayout.Continuation

open Lean (toJson Json)
open Fox Fox.Recorded Fox.CLI

#print axioms Reply.Scalar.whole
#print axioms Reply.Scalar.boolean
#print axioms Reply.Scalar.key
#print axioms Reply.Scalar.choice
#print axioms Reply.fixed_decimal
#print axioms Reply.Scalar.decimal
#print axioms Reply.writable_iff
#print axioms Reply.Restorable.fields
#print axioms Reply.Ready.save
#print axioms Reply.render_iff
#print axioms Reply.render
#print axioms Reply.printed
#print axioms Reply.Checked.turn
#print axioms Reply.Checked.decide
#print axioms Portable.Implements.ordinary
#print axioms EventDecoder.append
#print axioms LiveLayout.resume
#print axioms LiveLayout.Related.invalid
#print axioms LiveLayout.Related.step
#print axioms LiveLayout.Verified.ofCertificate
#print axioms LiveLayout.eligible_replay

private def program : Program :=
  { name := "Desk", types := [("Person",.key),(Boolean.storage,.number 0 1)]
    states := [("Open",[("owner","Person")]),("Flag",[("seen",Boolean.storage)])] }

private def desk : DecisionPolicy := ⟨program,default,[],program.runtime⟩
private def owner : Record := ⟨"Open",[("owner",.num (keyValue "\"A\""))]⟩
private def flag (v : Int) : Record := ⟨"Flag",[("seen",.num v)]⟩
private def render (s : Record) (ks : Keys := []) :=
  replyJson desk ks [] ⟨s,[]⟩ 0

-- A bounded key with no table entry cannot be printed. With a wrong
-- spelling the renderer succeeds but reloads a different identity.
#guard (render owner).toOption.isNone
private def roundtrip (s : Record) (ks : Keys := []) : Bool := Id.run do
  let .ok j := render s ks | return false
  let .ok (u,_) := decodeFrame desk j | return false
  return decide (u = ⟨s,[]⟩)

#guard roundtrip owner [(keyValue "\"A\"","\"A\"")]
#guard !(roundtrip owner [(keyValue "\"A\"","\"B\"")])
#guard roundtrip (flag 1)
#guard (render (flag 2)).isOk && !roundtrip (flag 2)

-- A decision restricted only by the widened domain could return 2.
-- Reject the policy before the first call, even if it has no history.
#guard desk.ordinary.isOk
#guard !({desk with program := {program with types := [(Boolean.storage,.number 0 2)]}}).ordinary.isOk

-- Exhibit a restorable frame with both an active key and an undo record.
private def names : Keys := [(keyValue "\"A\"","\"A\"")]
private def reversible := {desk with machine := {desk.machine with canUndo := true}}

example : Reply.Ready reversible names ⟨owner,[flag 1]⟩ := by
  constructor
  · exact ⟨[("owner","Person")],rfl,by decide,
      .cons ⟨rfl,_,rfl,.key (text := "A") rfl rfl rfl⟩ .nil,rfl⟩
  · intro r mem
    change r ∈ [flag 1] at mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨rfl,[("seen",Boolean.storage)],rfl,by decide,
      .cons ⟨rfl,_,rfl,.boolean true rfl rfl⟩ .nil,rfl⟩

open TestSupport (expect)

-- The second key is used only by work. Looking up outgoing keys in
-- the *saved* frame would lose it altogether.
private def recipients : IO Unit := do
  let .ordinary p ← IO.ofExcept (Portable.prepare "module Letters
key Person
source Desk = Open(owner: Person) | Forward(person: Person)
sink Post = Deliver(recipient: Person)
process Letters by Person {
  state Open(owner: Person) | Sent
  start Desk.Open(owner) -> Open(owner)
  in Open {
    on Desk.Forward -> Sent emit Post.Deliver(recipient = event.person)
  }
  otherwise reject Closed
}" []) | throw (IO.userError "expected ordinary process")
  let request := json% {state: "Open", fields: {owner: "A"},
    event: {port: "Desk.Forward", fields: {person: "B"}}}
  let reply ← IO.ofExcept ((Portable.Policy.ordinary p).decide request)
  let (_,remaining) ← IO.ofExcept (decodeFrame p reply)
  let work := json% [{port:"Post.Deliver",fields:{recipient:"B"}}]
  expect (remaining.isEmpty && reply.getObjValD "requests" == work) "work lost the event-only key"

-- Compare the typed answers and entry time with the fields a caller
-- actually saves when expiry and a late event share one turn.
private def expiry : IO Unit := do
  let .ordinary p ← IO.ofExcept (Portable.prepare
      (← IO.FS.readFile "scientific-guide/uncertainty/permits/before.fox") [])
    | throw (IO.userError "expected ordinary process")
  let initial := json% {state: "Waiting", fields: {round: 1}, ageMs: 300001, event: "Office.Accept"}
  let expected : List Answer := [.commit ⟨"Done",[]⟩ [⟨"Clerk.Escalate",[("round",.num 1)]⟩],
    .reject "Closed"]
  for explain in [false,true] do
    let (out,t) ← IO.ofExcept (decideTurn p explain initial)
    let (s,_) ← IO.ofExcept (decodeFrame p out)
    let work := json% [{port:"Clerk.Escalate", fields:{round:1}}]
    let age : Nat ← IO.ofExcept (readAs out "ageMs")
    expect (decide (t.answers = expected) && decide (s = t.frame) && t.entered == 300001)
      "the typed expiry or final refusal changed"
    expect (age == 0 && out.getObjValD "requests" == work && out.getObjValD "decision" == toJson "reject")
      "the last answer hid the expiry work or clock reset"
    let data ← IO.ofExcept (frameData out)
    let req := data.request (age + 37) (.str "Office.Accept")
    let next ← IO.ofExcept ((LiveLayout.packed p).decide req)
    let (again,_) ← IO.ofExcept (decodeFrame p next)
    expect (decide (s = again) && next.getObjValD "state" == toJson "Done" &&
        next.getObjValD "decision" == toJson "reject" && next.getObjValD "reason" == toJson "Closed" &&
        next.getObjValD "requests" == .arr #[] && next.getObjValD "ageMs" == toJson 37)
      "unexpected work or age on resume"

-- After the split each policy must resume its own row. Deadline equality
-- belongs to the event, and a refusal one tick later must reset the age.
private def migration : IO Unit := do
  let wake := Json.str "wake"
  let invalid := Json.str "Office.Missing"
  let accept := Json.str "Office.Accept"
  let start := json% {state:"Waiting", fields:{round:2}, ageMs:299999, stack:[]}
  let moved := json% {state:"Appeal", fields:{}, ageMs:299999, stack:[]}
  for (edition,row) in [("before",start),("after",moved)] do
    let path := s!"scientific-guide/uncertainty/permits/{edition}.fox"
    let .ordinary p ← IO.ofExcept (Portable.prepare (← IO.FS.readFile path) [])
      | throw (IO.userError "expected ordinary process")
    let send := LiveLayout.submit p
    let atLimit ← IO.ofExcept (send (.ok row) (1,wake))
    expect (atLimit.getObjValD "state" == row.getObjValD "state" &&
      atLimit.getObjValD "ageMs" == toJson 300000) "lost state or expired at equality"
    let refused ← IO.ofExcept (send (.ok atLimit) (1,accept))
    let work := json% [{port:"Clerk.Escalate", fields:{round:2}}]
    expect (refused.getObjValD "requests" == work &&
      refused.getObjValD "decision" == toJson "reject") "lost mapped expiry"
    let next ← IO.ofExcept ([(1,wake),(1,accept),(13,wake)].foldl send (.ok row))
    expect (next.getObjValD "ageMs" == toJson 13 && next.getObjValD "state" == toJson "Done")
      "replay stopped at a business refusal or reused the old age"
    for bad in [invalid,Json.str "undo"] do
      let .error why := send (.ok atLimit) (1,bad)
        | throw (IO.userError "expected a failed call")
      let .error same := [(1,wake),(1,bad),(13,accept)].foldl send (.ok row)
        | throw (IO.userError "replay continued after a failed call")
      expect (why == same) "the first failure changed"

def main : IO Unit := do
  migration
  recipients
  expiry
  let text ← IO.FS.readFile "tests/cases/signing.fox"
  let .ordinary p ← IO.ofExcept (Portable.prepare (text ++ "\nundo { reversible in Waiting on Desk.Sign }\n") [])
    | throw (IO.userError "expected ordinary process")
  let msg := json% {state: "Waiting", fields: {person: "A", total: 80},
                     event: {port: "Desk.Sign", fields: {person: "B", extra: 70}}}
  let input ← IO.ofExcept (decodeTurn p msg)
  for explain in [false,true] do
    let (reply,t) ← IO.ofExcept (decideTurn p explain msg)
    let (s,live) ← IO.ofExcept (decodeFrame p reply)
    expect (decide (s = t.frame)) "the typed stack or current record changed"
    expect (input.keys.length == 2 && live == [(keyValue "\"A\"","\"A\"")]) "an event-only key survived"
    let age : Nat ← IO.ofExcept (readAs reply "ageMs")
    let data ← IO.ofExcept (frameData reply)
    let req := data.request (age + 7) (.str "undo")
    let restored ← IO.ofExcept ((LiveLayout.packed p).decide req)
    let (original,_) ← IO.ofExcept (decodeFrame p restored)
    expect (decide (original = input.frame)) "undo lost the saved owner"
  IO.println "Checked expiry before refusal, clock reset, work, key retention and undo."
