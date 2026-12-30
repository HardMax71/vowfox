import Fox.CLI.Diff.Inputs

namespace Fox.CLI.Diff.Receipts
open Lean (toJson Json)
open Portable (Policy)

-- Only candidates that both decoders accept and both policies replay
-- from the same committed prefix can witness a difference.
structure Witness (a b : Policy) where
  request : Json
  left : Json
  right : Json
  before : a.decide request = .ok left
  after : b.decide request = .ok right
  disagree : left ≠ right

theorem distinct {a b : Policy} (w : Witness a b) :
    a.decide w.request ≠ b.decide w.request := by
  rw [w.before,w.after]
  exact fun h => w.disagree (Except.ok.inj h)

private def depth := 6
private def nodeLimit := 128
private def attempts := 4096

private structure Prefix where
  history : Array Json := #[]
  credits : List Json := []

private def edits (a b : Journal.Spec) (credits : List Json) : List Json := Id.run do
  let mut out := #[]
  for (kind,actor) in (a.roles ++ b.roles).eraseDups do
    let targets := if kind == "amend" then [Json.null] else credits
    for target in targets do
      let base := Json.mkObj [("actor",toJson actor)]
      let base := if kind == "amend" then base else base.setObjVal! "receipt" (target.getObjValD "receipt")
      let amounts := if kind == "reverse" then [0] else [1,2,min a.high b.high]
      for amount in amounts.eraseDups do
        let fs := if kind == "reverse" then base else base.setObjVal! "amount" (toJson amount)
        out := out.push (Json.mkObj [("port",toJson kind),("fields",fs)])
  return out.toList

private def posts (s : Prefix) (events : List Json) : List Json := Id.run do
  let n := s.history.size
  let head := Json.mkObj [("id",toJson s!"p{n}"),("revision",toJson n)]
  let mut trials := #[]
  if let some previous := s.history.back? then
    trials := trials.push previous
    trials := trials.push (previous.setObjVal! "revision" (toJson n))
    trials := trials.push ((head.setObjVal! "revision" (toJson (n-1))).setObjVal!
      "event" (previous.getObjValD "event"))
    if let some changed := events.find? (· != previous.getObjValD "event") then
      trials := trials.push (previous.setObjVal! "event" changed)
  return trials.toList ++ events.map (head.setObjVal! "event")

private def report {a b : Policy} (w : Witness a b) (stats : Json) : Change :=
  let event := (w.request.getObjValD "event").compress
  let count := (w.request.getObjValD "revision").compress
  let summary := fun reply : Json =>
    ((reply.getObjVal? "reason").toOption.getD (reply.getObjValD "decision")).compress
  change "journal_trace"
    s!"At revision {count}, {event} gives {summary w.left} before and {summary w.right} after."
    [("start",toJson "fresh"),("probe",Json.mkObj [("request",w.request)]),
      ("beforeReply",w.left),("afterReply",w.right),("search",stats)]

-- History is retained verbatim. Two equal balances may have different
-- outstanding receipts and duplicate-command obligations.
def compare (a b : Policy) : Option Change := do
  let (.journal x j _,.journal y k _) := (a,b) | none
  let ordinary := ((Execution.events (.ordinary x) ++ Execution.events (.ordinary y)).eraseDups).take
    Execution.eventLimit
  let mut queue := #[({} : Prefix)]
  let mut tried := 0
  let mut visited := 0
  for i in [:nodeLimit] do
    let some s := queue[i]? | break
    visited := visited+1
    let alphabet := edits j k s.credits ++ ordinary
    for post in posts s alphabet do
      if tried == attempts then break
      tried := tried+1
      let req := post.setObjVal! "history" (.arr s.history)
      match ha : a.decide req, hb : b.decide req with
      | .ok l,.ok r =>
        if ne : l.compress ≠ r.compress then
          let w : Witness a b := ⟨req,l,r,ha,hb,fun h => ne (congrArg Json.compress h)⟩
          return report w (Json.mkObj [("attempts",toJson tried),("visited",toJson visited),
            ("maxSteps",toJson depth),("maxNodes",toJson nodeLimit),("maxAttempts",toJson attempts)])
        if l.getObjValD "decision" != toJson "commit" || queue.size ≥ nodeLimit then continue
        let some history := (l.getObjValD "history").getArr?.toOption | continue
        if history.size ≥ depth then continue
        let credits := ((l.getObjValD "credits").getArr?.toOption.getD #[]).toList
        queue := queue.push ⟨history,credits⟩
      | _,_ => continue
    if tried == attempts then break
  return change "journal_search" "No distinguishing journal request found in the bounded search."
    [("status",toJson "inconclusive"),("attempts",toJson tried),("visited",toJson visited),
     ("maxSteps",toJson depth),("maxNodes",toJson nodeLimit),("maxAttempts",toJson attempts)]

end Fox.CLI.Diff.Receipts
