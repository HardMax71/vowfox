import Fox.CLI.Decision

namespace Fox.CLI.Diff
open Lean (toJson Json)
open Expr

/-- A typed solver model need not be a valid saved case. Only offer a
    ready-to-use question if both actual wire decoders and turns accept it. -/
def probe (m n : Program) (root : Node) (s e : Record) (age : Nat) :
    List (String × Json) := Id.run do
  if Recorded.journaled m || Recorded.journaled n then return []
  let types := Scalar.literalTypes root
  -- Key values in solver models are abstract equality classes.
  let keys := (s.fields ++ e.fields).map fun (_,v) =>
    let k := v.val []
    (k,s!"\"key{k}\"")
  let .ok saved := recordOf m types keys m.states "state" s | return []
  let .ok event := (if e.tag == "after" then .ok (toJson "wake")
    else recordOf m types keys m.events "port" e) | return []
  let request := saved.mergeObj (Json.mkObj [("event",event),("ageMs",toJson age)])
  let .ok a := CLI.decide ⟨m,root,types,m.runtime⟩ false request | return []
  let .ok b := CLI.decide ⟨n,root,types,n.runtime⟩ false request | return []
  return [("probe",Json.mkObj [("request",request)]),("replyChanged",toJson (a != b)),
    ("beforeReply",a),("afterReply",b)]

def stepProbe (m n : Program) (root : Node) (s e : Record) :=
  let age := if e.tag == "after" then ((m.timers.lookup s.tag).getD 0)+1 else 0
  probe m n root s e age

-- Earliest disagreement of the two due predicates. The scheduling hints
-- can already differ on entry. Search the common invariant for a witness.
def deadlineProbe (m n : Program) (root : Node) (state : String) (tick : Nat) :
    IO (List (String × Json)) := do
  let some r := (m.route state "after").toOption <|> (n.route state "after").toOption
    | return []
  let query := VC.exclude r "joint deadline input" (conj (m.inv state) (n.inv state))
  let #[f] ← solve #[query] | return []
  if !f.sat then return []
  let fs := (m.states.lookup state).getD []
  let s := (Record.mk state (fieldVars "state" fs)).evaluate f.values
  return probe m n root s {tag := "after"} tick

end Fox.CLI.Diff
