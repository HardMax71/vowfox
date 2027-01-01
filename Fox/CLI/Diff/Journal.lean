import Fox.CLI.Diff.Inputs
import Fox.Migration.Population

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
def attempts := 4096
private def receiptLimit := 16

private def bare (quoted : String) := ((quoted.drop 1).dropEnd 1).toString

abbrev Root := Journal.Book × Recorded.Keys

private structure Prefix where
  root : Root
  steps : Array Json := #[]

-- A legal target can be older than the last command, or already reversed.
-- Sampling limits only the questions. Never discard an entry from the book.
private def edits (a b : Journal.Spec) (credits : Table Int) : List Json := Id.run do
  let mut out := #[]
  let targets := ((credits.find? (·.2 > 0)).toList ++ credits.take receiptLimit ++
    credits.getLast?.toList).eraseDups
  for (kind,actor) in (a.roles ++ b.roles).eraseDups do
    for (id,_) in (if kind == "amend" then [("",0)] else targets) do
      let base := Json.mkObj [("actor",toJson actor)]
      let base := if kind == "amend" then base else base.setObjVal! "receipt" (toJson (bare id))
      let amounts := if kind == "reverse" then [0] else [1,2,min a.high b.high]
      for amount in amounts.eraseDups do
        let fs := if kind == "reverse" then base else base.setObjVal! "amount" (toJson amount)
        out := out.push (Json.mkObj [("port",toJson kind),("fields",fs)])
  return out.toList

-- Reconstruct the original post, including an adjustment's actual actor.
-- In particular, do not infer an old author from the proposed policy.
private def original (p : DecisionPolicy) (root : Root) (id : String) : Option Json := do
  let (rev,cmd) ← root.1.accepted.lookup id
  let event ← match cmd with
    | .ordinary e => (recordOf p.program p.types root.2 p.program.events "port" e).toOption
    | .adjust kind actor target amount => do
      let mut fields := Json.mkObj [("actor",toJson actor)]
      if kind != "amend" then fields := fields.setObjVal! "receipt" (toJson (bare target))
      if kind != "reverse" then fields := fields.setObjVal! "amount" (toJson amount)
      pure (Json.mkObj [("port",toJson kind),("fields",fields)])
  return Json.mkObj [("id",toJson (bare id)),("revision",toJson rev),("event",event)]

private def posts (p : DecisionPolicy) (s : Prefix) (events : List Json) : List Json := Id.run do
  let log := s.root.1.accepted
  let n := log.length
  -- The caller may already have used p<n>. Choose one common unused ID.
  let mut name := s!"p{n}"
  if (log.lookup ("\"" ++ name ++ "\"")).isSome then
    let ids := Std.HashSet.ofList (log.map Prod.fst)
    for i in [:n+1] do
      name := s!"p{n}_{i}"
      if !ids.contains ("\"" ++ name ++ "\"") then break
  let head := Json.mkObj [("id",toJson name),("revision",toJson n)]
  let mut trials := #[]
  if let some previous := log.head?.bind (fun x => original p s.root x.1) then
    trials := trials.push previous
    trials := trials.push (previous.setObjVal! "revision" (toJson n))
    trials := trials.push ((head.setObjVal! "revision" (toJson (n-1))).setObjVal!
      "event" (previous.getObjValD "event"))
    if let some changed := events.find? (· != previous.getObjValD "event") then
      trials := trials.push (previous.setObjVal! "event" changed)
  return trials.toList ++ events.map (head.setObjVal! "event")

-- Specialise ordinary input probes to the actual case. A synthetic key K1
-- alone cannot exercise a guard requiring the saved job or customer.
private def withKeys (p : DecisionPolicy) (root : Root) (raw : Json) : Option Json := do
  let tag ← (raw.getObjValD "port").getStr?.toOption
  let schema ← p.program.events.lookup tag
  let mut fields := raw.getObjValD "fields"
  for (name,ty) in schema do
    if p.program.types.lookup ty != some .key then continue
    let some v := root.1.state.fields.lookup name | continue
    let some key := root.2.lookup (v.val []) | continue
    fields := fields.setObjVal! name (toJson (bare key))
  return raw.setObjVal! "fields" fields

private def trial (p : DecisionPolicy) (j : Journal.Spec) (root : Root) (x : Json) :=
  (Portable.Receipts.turn p j (.ok root) x).toOption

-- These two refusals can be tried immediately before the distinguishing
-- edit. They are never appended to the committed prefix.
private def retries (a b : DecisionPolicy) (j k : Journal.Spec) (root : Root) (post : Json) :
    Option Json := do
  let e := post.getObjValD "event"
  let target ← ((e.getObjValD "fields").getObjValD "receipt").getStr?.toOption
  let old ← original a root (← (Recorded.quotedKey "receipt" target).toOption)
  let mut checks := #[]
  for (row,reason) in [(old,"Duplicate"),(old.setObjVal! "event" e,"ConflictingId")] do
    let x ← trial a j root row
    let y ← trial b k root row
    guard (!x.committed && !y.committed && x.reply == y.reply && x.reply.getObjValD "reason" == toJson reason)
    checks := checks.push (Json.mkObj [("post",row),("reason",toJson reason)])
  return .arr checks

private structure Candidate where
  prior : Prefix
  post : Json
  checks : Json

-- Search only the common committed prefix. Rejected calls do not change
-- the book. A mismatch must still pass independent public replay below.
private def search (a b : DecisionPolicy) (j k : Journal.Spec) (root : Root) (limit : Nat) :
    Option Candidate × Json := Id.run do
  let ordinary := ((Execution.events (.ordinary a) ++ Execution.events (.ordinary b)).eraseDups).take
    Execution.eventLimit
  let mut queue := #[({root} : Prefix)]
  let mut tried := 0
  let mut visited := 0
  let stats := fun n v => Json.mkObj [("attempts",toJson (n : Nat)),("visited",toJson (v : Nat)),
    ("maxSteps",toJson depth),("maxNodes",toJson nodeLimit),("maxAttempts",toJson limit)]
  for i in [:nodeLimit] do
    let some s := queue[i]? | break
    visited := visited+1
    let extra := [a,b].flatMap fun p => Execution.savedEvents p s.root.1.state
    let inputs := extra ++ ordinary
    let events := ((inputs.filterMap (withKeys a s.root) ++ inputs).eraseDups).take Execution.eventLimit
    for post in posts a s (edits j k s.root.1.credits ++ events) do
      if tried == limit then break
      tried := tried+1
      let some l := trial a j s.root post | continue
      let some r := trial b k s.root post | continue
      if l.reply != r.reply then
        let checks := (retries a b j k s.root post).getD (.arr #[])
        return (some ⟨s,post,checks⟩,stats tried visited)
      if !l.committed || !r.committed || queue.size ≥ nodeLimit || s.steps.size+1 ≥ depth then continue
      if l.keys != r.keys || l.book ≠ r.book then continue
      queue := queue.push ⟨(l.book,l.keys),s.steps.push post⟩
    if tried == limit then break
  return (none,stats tried visited)

private def report {a b : Policy} (w : Witness a b) (stats checks : Json) : Change :=
  let event := (w.request.getObjValD "event").compress
  let count := (w.request.getObjValD "revision").compress
  let key := (["reason","decision","requests","fields","state","credits","answers","revision"].find?
    fun k => w.left.getObjValD k != w.right.getObjValD k).getD "reply"
  let summary := fun reply : Json =>
    if key == "reply" then reply.compress else (reply.getObjValD key).compress
  change "journal_trace"
    s!"At revision {count}, {event} changes {key} from {summary w.left} to {summary w.right}."
    [("start",toJson "fresh"),("probe",Json.mkObj [("request",w.request)]),
      ("beforeReply",w.left),("afterReply",w.right),("search",stats),("retryChecks",checks)]

def compare (a b : Policy) : Option Change := do
  let (.journal x j _,.journal y k _) := (a,b) | none
  let (found,stats) := search x y j k ({},[]) attempts
  if let some c := found then
    let req := c.post.setObjVal! "history" (.arr c.prior.steps)
    match ha : a.decide req, hb : b.decide req with
    | .ok l,.ok r =>
      if ne : l.compress ≠ r.compress then
        let w : Witness a b := ⟨req,l,r,ha,hb,fun h => ne (congrArg Json.compress h)⟩
        return report w stats c.checks
    | _,_ => pure ()
  return change "journal_search" "No distinguishing journal request found in the bounded search."
    (("status",toJson "inconclusive") :: (stats.getObj?.toOption.getD {}).toList)

-- Use each edition's actual wire codec, including the scope and the check
-- on every new checkpoint. Checkpoint stamps themselves are not decisions.
private def replay (p : Policy) (start : Json) (c : Candidate) : Option Json := do
  let mut frame := start
  for row in c.prior.steps do
    let result ← (p.decide (frame.mergeObj row)).toOption
    guard (result.getObjValD "decision" == toJson "commit")
    frame := frame.setObjVal! "checkpoint" (← (result.getObjVal? "checkpoint").toOption)
  let reply ← (p.decide (frame.mergeObj c.post)).toOption
  return .obj ((← reply.getObj?.toOption).erase "checkpoint")

def live (a b : Policy) (root : Root) (left right : Json) (limit : Nat) : Option Json := do
  let (.journal x j _,.journal y k _) := (a,b) | none
  let (some c,stats) := search x y j k root limit | none
  let l ← replay a left c
  let r ← replay b right c
  guard (l != r)
  return Json.mkObj [("steps",.arr (c.prior.steps.push c.post)),("before",l),("after",r),
    ("retryChecks",c.checks),("search",stats)]

end Fox.CLI.Diff.Receipts
