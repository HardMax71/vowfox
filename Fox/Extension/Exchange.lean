import Fox.Extension.Query

namespace Fox

structure Exchange where
  name : String
  send : String
  cancel : Option String
  keys : List String
  pending : List String
  replies : List String
  deriving Inhabited

def exchange (m : Program) (n : Node) : Check Exchange := do
  let ports := (n.all "port").map Node.text
  let send := ports.head!
  let cancel := if n.has "cancel" then ports.getLast? else none
  let replies := (ports.drop 1).take (ports.length-1-cancel.toList.length)
  let keys := (n.one "names").names
  let states := (n.one "tags").names
  ensure n (ports.eraseDups == ports && keys.eraseDups == keys) "repeated port or key"
  let fields ← lookup n m.sinks send
  let schemas ← (cancel.toList.mapM (lookup n m.sinks))
  let schemas := schemas ++ (← states.mapM (lookup n m.states)) ++ (← replies.mapM (lookup n m.events))
  for k in keys do
    let ty ← lookup n fields k
    ensure n (schemas.all (fun fs => fs.lookup k == some ty)) s!"incompatible exchange key {k}"
  return ⟨n.word 1, send, cancel, keys, states, replies⟩

namespace Exchange
open Expr Extension

private def requireWork (required : Bool) (keys : List String) (target : String → Expr)
    (messages : List Record) : Expr :=
  if required then
    match messages with
    | [msg] => same keys (field msg) target
    | _ => no
  else .truth messages.isEmpty

def obligation (x : Exchange) (r : Route) (d : Answer) : Expr :=
  let before := x.pending.contains r.state
  let reply := x.replies.contains r.event
  let accepts := if before && reply then same x.keys prev event else no
  match d with
  | .reject _ => not' accepts
  | .commit t ws =>
    let after := x.pending.contains t.tag
    every [
      if reply then conj accepts (.truth (!after)) else yes,
      if before && after then same x.keys prev (field t) else yes,
      requireWork (!before && after) x.keys (field t) (ws.filter (·.tag == x.send)),
      requireWork (before && !after && !reply && x.cancel.isSome)
        x.keys prev (ws.filter (fun w => some w.tag == x.cancel))]

-- Filter the concrete work by port before checking its multiplicity.
-- Unrelated work neither satisfies nor interferes with an exchange.
def Work (required : Bool) (keys : List String) (target : String → Int)
    (messages : List Record) :=
  if required then ∃ msg, messages = [msg] ∧ EqualOn keys (read msg) target
  else messages = []

def Satisfied (x : Exchange) (r : Route) (ρ : Assignment) (d : Answer) : Prop :=
  let before := x.pending.contains r.state
  let reply := x.replies.contains r.event
  let old := fun k => (prev k).val ρ
  let incoming := fun k => (event k).val ρ
  let accepts := before ∧ reply ∧ EqualOn x.keys old incoming
  match d with
  | .reject _ => ¬ accepts
  | .commit t ws =>
    let after := x.pending.contains t.tag
    (reply → accepts ∧ ¬after) ∧
    (before → after → EqualOn x.keys old (read t)) ∧
    Work (!before && after) x.keys (read t) (ws.filter (·.tag == x.send)) ∧
    Work (before && !after && !reply && x.cancel.isSome)
      x.keys old (ws.filter (fun w => some w.tag == x.cancel))

private theorem work_iff (b keys target ws ρ) :
    (requireWork b keys target ws).Holds ρ ↔
      Work b keys (fun k => (target k).val ρ) (ws.map (·.evaluate ρ)) := by
  cases b <;> cases ws with
  | nil => simp [requireWork,Work]
  | cons w tail =>
    cases tail <;> simp [requireWork,Work,same_iff,EqualOn,Extension.read,read_evaluated]

private theorem accepted (b c : Bool) (x : Exchange) (ρ) :
    (if b && c then same x.keys prev event else no).Holds ρ ↔
    b ∧ c ∧ EqualOn x.keys (fun k => (prev k).val ρ) (fun k => (event k).val ρ) := by
  cases b <;> cases c <;> simp [same_iff]

theorem obligation_correct (x r a ρ) :
    (obligation x r a).Holds ρ ↔ Satisfied x r ρ (evaluateAnswer ρ a) := by
  cases a with
  | reject => simp only [obligation,Satisfied,evaluateAnswer,not_holds,accepted]
  | commit t ws =>
    have tag : (t.evaluate ρ).tag = t.tag := rfl
    have readEq : read (t.evaluate ρ) = fun k => (field t k).val ρ :=
      funext (read_evaluated t ρ)
    have filter (p : String → Bool) :
        (ws.map (·.evaluate ρ)).filter (fun w => p w.tag) =
        (ws.filter (fun w => p w.tag)).map (·.evaluate ρ) := by
      rw [List.filter_map]
      rfl
    simp only [obligation,Satisfied,evaluateAnswer,tag,readEq,
      filter (fun t => t == x.send),filter (fun t => some t == x.cancel),
      every_holds,List.forall_mem_cons,List.not_mem_nil,
      work_iff]
    cases h : x.replies.contains r.event <;> cases p : x.pending.contains r.state <;>
      cases q : x.pending.contains t.tag <;> simp [same_iff]

end Exchange

def exchangeChecks (m : Program) (xs : List Exchange) : Array Query :=
  (xs.flatMap fun x => Extension.checks m ("exchange " ++ x.name) x.obligation).toArray

theorem exchange_iff (m xs) :
    AllSatisfied (exchangeChecks m xs).toList ↔
      ∀ x ∈ xs, Extension.Ensures m x.Satisfied := by
  simp only [exchangeChecks,List.toList_toArray,Extension.all_flatMap]
  exact forall_congr' fun x => imp_congr Iff.rfl (Extension.checks_iff (x.obligation_correct))

end Fox
