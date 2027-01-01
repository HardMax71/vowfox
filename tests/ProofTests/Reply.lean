import Fox.CLI.Decision.Scalars
import Fox.CLI.LiveLayout.Resume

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
#print axioms EventDecoder.append
#print axioms LiveLayout.resume
#print axioms LiveLayout.Related.invalid
#print axioms LiveLayout.Related.step
#print axioms LiveLayout.eligible_calls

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

-- Exhibit a restorable frame with both an active key and an undo record.
private def names : Keys := [(keyValue "\"A\"","\"A\"")]
private def reversible := {desk with machine := {desk.machine with canUndo := true}}

example : Reply.Ready reversible names ⟨owner,[flag 1]⟩ := by
  constructor
  · exact ⟨[("owner","Person")],rfl,by decide,
      .cons rfl (.key (text := "A") rfl rfl rfl) .nil,rfl⟩
  · intro r mem
    change r ∈ [flag 1] at mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨rfl,[("seen",Boolean.storage)],rfl,by decide,
      .cons rfl (.boolean true rfl rfl) .nil,rfl⟩

private def expect (ok : Bool) (why : String) : IO Unit := unless ok do throw (IO.userError why)

def main : IO Unit := do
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
  IO.println "Checked reply rendering, key retention and resumption after a reversible decision."
