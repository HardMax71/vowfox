import Fox.Extension.Query

namespace Fox

def Node.afterWord (n : Node) (key : String) : String :=
  (n.words.dropWhile (· != key))[1]?.getD ""

structure Deadline where
  due : String
  inclusive : Bool
  clock : String
  now : String
  overdue : String
  occurred : String
  timely : String
  late : String
  deriving Inhabited, Repr, DecidableEq

structure Balance where
  progress : String
  left : String
  total : String
  deriving Inhabited, Repr, DecidableEq

structure Cancellation where
  fromTag : String
  event : String
  into : String
  replacement : String
  receipt : String
  finalTag : String
  deriving Inhabited, Repr, DecidableEq

structure Duty where
  name : String
  origin : String
  issue : String
  keep : List String
  pending : List String
  receipt : String
  settled : String
  balance : Option Balance
  deadline : Option Deadline
  cancel : Option Cancellation
  deriving Inhabited, Repr, DecidableEq

namespace Duty
open Expr

def quantities (d : Duty) := d.balance.toList.flatMap fun p => [p.total, p.left]
def terms (d : Duty) := d.keep ++ d.quantities ++ d.deadline.toList.map (·.due)
def closings (d : Duty) :=
  (if let some t := d.deadline then [t.timely,t.late] else [d.settled]) ++
    d.cancel.toList.flatMap fun c => [c.into] ++ (if c.finalTag == "" then [] else [c.finalTag])
def evidence (d : Duty) :=
  [d.receipt] ++ d.balance.toList.map (·.progress) ++ d.deadline.toList.map (·.clock) ++
  d.cancel.toList.flatMap (fun c => [c.event] ++ (if c.receipt == "" then [] else [c.receipt]))

def parse (m : Program) (n : Node) : Check Duty := do
  let ports := (n.all "port").map Node.text
  let origin := if n.word 4 == "in" then n.word 5 else "fresh"
  let balance := if n.has "partial" then
    some (Balance.mk ports[1]! (n.afterWord "remaining") (n.afterWord "from")) else none
  let deadline := (n.find? "deadline").map fun t =>
    Deadline.mk (t.word 1) (t.word 2 == "inclusive") (t.one "port").text
      (t.afterWord "at") (t.afterWord "overdue") (t.word 13) (t.afterWord "timely") (t.afterWord "late")
  let cancel := (n.find? "cancellation").map fun c =>
    let replacement := c.afterWord "compensate"
    Cancellation.mk (c.afterWord "in") (c.one "port").text (c.afterWord "into") replacement
      (if replacement == "" then "" else (c.all "port").getLast!.text)
      (if replacement == "" then "" else c.parts.back!.kind)
  let d : Duty := ⟨n.word 1,origin,ports.head!,(n.one "names").names,(n.one "tags").names,
    ports.getLast!,n.afterWord "into",balance,deadline,cancel⟩
  let states := d.pending ++ d.closings
  let allTags := origin :: states
  ensure n (allTags == allTags.eraseDups && d.terms == d.terms.eraseDups)
    "overlapping commitment states or terms"
  let before ← lookup n m.states origin
  let issue ← lookup n m.events d.issue
  let mut protectedFields := []
  for f in d.terms do
    let field := if let some b := balance then (if f == b.left then b.total else f) else f
    let [ty] := (before.lookup field).toList ++ (issue.lookup field).toList
      | throw s!"line {n.line}: expected exactly one issue binding for {field}"
    protectedFields := (f,ty) :: protectedFields
    for s in states do
      let fs ← lookup n m.states s
      ensure n (fs.lookup f == some ty) s!"{s} must preserve {f} of type {ty}"
  if let some b := balance then
    let .number lo _ ← lookup n m.types (protectedFields.lookup b.total).get!
      | throw s!"line {n.line}: partial quantities require a positive integer type"
    ensure n (lo > 0) "partial quantities must be positive"
  for e in d.evidence do
    let es ← lookup n m.events e
    if deadline.any (·.clock == e) then continue
    for f in d.keep ++ balance.toList.map (·.left) do
      ensure n (es.lookup f == protectedFields.lookup f) s!"receipt {e} must echo {f}"
  if let some t := deadline then
    let ty := (protectedFields.lookup t.due).get!
    ensure n (d.pending.contains t.overdue && m.types.lookup ty == some .instant)
      "invalid overdue state or due time"
    ensure n (!d.terms.contains t.occurred) "receipt time conflicts with a protected field"
    for (fields,f) in [(m.events.lookup t.clock,t.now),(m.events.lookup d.receipt,t.occurred),
                       (m.states.lookup t.timely,t.occurred),(m.states.lookup t.late,t.occurred)] do
      ensure n (fields.get!.lookup f == some ty) s!"{f} must use the same instant type as {t.due}"
  if let some c := cancel then
    ensure n (c.fromTag == "" || d.pending.contains c.fromTag) "invalid cancellation state"
  return d

def collect (m : Program) : Check (List Duty) := do
  let nodes := m.annotations.filter (·.kind == "commitment")
  let ds ← nodes.mapM (parse m)
  let events := ds.flatMap evidence
  unless events.eraseDups == events && ds.all (fun d => !events.contains d.issue) do
    throw "commitment evidence ports must be distinct from each other and all issues"
  let names := (m.annotations.filter (fun n => !["undo","completeness","journal"].contains n.kind)).map (·.word 1)
  let allNames := names ++ (ds.flatMap fun d => d.cancel.toList.map (·.replacement) |>.filter (· != ""))
  unless allNames == allNames.eraseDups do throw "duplicate compensation name"
  return ds

open Extension

-- Resolve a route's role in the life of one commitment. This depends on
-- names only and is independent of the handler's guards and result.
inductive Phase where
  | issue
  | reject
  | progress (balance : Balance)
  | clock (deadline : Deadline)
  | dated (deadline : Deadline)
  | finish (tag : String)
  | closed (extra : List String)
  | pending
  | outside

def phase (d : Duty) (s e : String) : Phase := Id.run do
  if e == d.issue then return if s == d.origin then .issue else .reject
  if !d.pending.contains s then
    if let some c := d.cancel then
      if c.receipt != "" && s == c.into && e == c.receipt then return .finish c.finalTag
    if d.evidence.contains e then return .reject
    if d.closings.contains s then
      if let some t := d.deadline then
        if s == t.timely || s == t.late then return .closed [t.occurred]
      return .closed []
    return .outside
  if let some b := d.balance then
    if e == b.progress then return .progress b
  if let some t := d.deadline then
    if e == t.clock then return if s == t.overdue then .reject else .clock t
    if e == d.receipt then return .dated t
  if e == d.receipt then return .finish d.settled
  if let some c := d.cancel then
    if e == c.event then
      if c.fromTag != "" && c.fromTag != s then return .reject
      return .finish c.into
    if e == c.receipt then return .reject
  return .pending

def echo (d : Duty) := d.keep ++ d.balance.toList.map (·.left)

def issueBinding (m : SchemaSet) (d : Duty) (f : String) :=
  let k := match d.balance with | some b => if f == b.left then b.total else f | none => f
  if ((m.events.lookup d.issue).getD []).lookup k |>.isSome then event k else prev k

private def decision (m : SchemaSet) (d : Duty) (s : String) (p : Phase) (a : Answer) :=
  let t := match a with | .commit t _ => t | .reject _ => {tag := ""}
  let refused := match a with | .commit .. => false | .reject _ => true
  let value := field t
  let must := fun test post => if refused then not' test else conj test post
  let go := fun tag => Expr.truth (t.tag == tag)
  let retained := same d.terms prev value
  match p with
  | .issue =>
    if refused then no else
    conj (.truth (d.pending.contains t.tag && !(d.deadline.any (fun (u : Deadline) => u.overdue == t.tag))))
      (same d.terms (issueBinding m d) value)
  | .reject => .truth refused
  | .progress b =>
    let valid := conj (same d.keep prev event) (.op "<" (event b.left) (prev b.left))
    must valid (every [go s,same (d.terms.erase b.left) prev value,
      .op "==" (value b.left) (event b.left)])
  | .clock u =>
    must (.op (if u.inclusive then ">" else ">=") (event u.now) (prev u.due))
      (conj (go u.overdue) retained)
  | .dated u =>
    let timely := Expr.op (if u.inclusive then "<=" else "<") (event u.occurred) (prev u.due)
    let classify := disj (conj timely (go u.timely)) (conj (not' timely) (go u.late))
    must (same d.echo prev event) (every [retained,classify,.op "==" (event u.occurred) (value u.occurred)])
  | .finish tag => must (same d.echo prev event) (conj (go tag) retained)
  | .closed extra => if refused then yes else every [go s,retained,same extra prev value]
  | .pending =>
    let marker := d.deadline.all fun (u : Deadline) => (u.overdue == s) == (u.overdue == t.tag)
    if refused then yes else conj (.truth (marker && d.pending.contains t.tag)) retained
  | .outside =>
    if refused then yes else .truth (!d.pending.contains t.tag && !d.closings.contains t.tag)

def allows (m : SchemaSet) (d : Duty) (s e : String) (a : Answer) : Expr :=
  decision m d s (d.phase s e) a

-- Concrete decision contract. Read the actual saved values and compare
-- receipt timestamps against the duty's due date, even after escalation.
def Required (m : SchemaSet) (d : Duty) (s : String) (p : Phase)
    (ρ : Assignment) (a : Answer) : Prop :=
  let old := fun k => (prev k).val ρ
  let incoming := fun k => (event k).val ρ
  let accepted := fun (enabled : Prop) (post : Record → Prop) =>
    match a with | .reject _ => ¬enabled | .commit t _ => enabled ∧ post t
  let retain := fun t => EqualOn d.terms old (read t)
  let matched := EqualOn d.echo old incoming
  match p with
  | .issue => match a with
    | .reject _ => False
    | .commit t _ =>
      t.tag ∈ d.pending ∧ (∀ u ∈ d.deadline, u.overdue ≠ t.tag) ∧
        EqualOn d.terms (fun k => (issueBinding m d k).val ρ) (read t)
  | .reject => match a with | .reject _ => True | .commit .. => False
  | .progress b =>
    accepted (EqualOn d.keep old incoming ∧ incoming b.left < old b.left) fun t =>
      t.tag = s ∧ EqualOn (d.terms.erase b.left) old (read t) ∧
      read t b.left = incoming b.left
  | .clock u =>
    accepted (if u.inclusive then incoming u.now > old u.due else incoming u.now ≥ old u.due)
      fun t => t.tag = u.overdue ∧ retain t
  | .dated u =>
    let timely := if u.inclusive then incoming u.occurred ≤ old u.due else incoming u.occurred < old u.due
    accepted matched fun t => retain t ∧
      ((timely ∧ t.tag = u.timely) ∨ (¬timely ∧ t.tag = u.late)) ∧
      incoming u.occurred = read t u.occurred
  | .finish tag => accepted matched fun t => t.tag = tag ∧ retain t
  | .closed extra => match a with
    | .reject _ => True
    | .commit t _ => t.tag = s ∧ retain t ∧ EqualOn extra old (read t)
  | .pending => match a with
    | .reject _ => True
    | .commit t _ =>
      (∀ u ∈ d.deadline, u.overdue = s ↔ u.overdue = t.tag) ∧ t.tag ∈ d.pending ∧ retain t
  | .outside => match a with
    | .reject _ => True
    | .commit t _ => t.tag ∉ d.pending ∧ t.tag ∉ d.closings

private theorem eq_iff (a b : Expr) (ρ) : (op "==" a b).Holds ρ ↔ a.val ρ = b.val ρ := by
  simp [Holds,val]

private theorem lt_iff (a b : Expr) (ρ) : (op "<" a b).Holds ρ ↔ a.val ρ < b.val ρ := by
  simp [Holds,val]

private theorem clock_iff (b : Bool) (x y : Expr) (ρ) :
    (op (if b then ">" else ">=") x y).Holds ρ ↔
      (if b then x.val ρ > y.val ρ else x.val ρ ≥ y.val ρ) := by
  cases b <;> simp [Holds,val]

private theorem time_iff (b : Bool) (x y : Expr) (ρ) :
    (op (if b then "<=" else "<") x y).Holds ρ ↔
      (if b then x.val ρ ≤ y.val ρ else x.val ρ < y.val ρ) := by
  cases b <;> simp [Holds,val]

private theorem tag_evaluated (t : Record) (ρ) : (t.evaluate ρ).tag = t.tag := rfl
private theorem fields_evaluated (t : Record) (ρ) :
    read (t.evaluate ρ) = fun k => (field t k).val ρ := funext (read_evaluated t ρ)

private theorem marker_iff (a b c : String) : ((a == b) = (a == c)) ↔ (a = b ↔ a = c) := by
  rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]

private theorem decision_iff (m d s p a ρ) :
    (decision m d s p a).Holds ρ ↔ Required m d s p ρ (evaluateAnswer ρ a) := by
  cases p <;> cases a <;>
    simp [decision,Required,evaluateAnswer,same_iff,tag_evaluated,fields_evaluated,
      eq_iff,lt_iff,clock_iff,time_iff,and_assoc] <;> cases d.deadline <;> simp [marker_iff]

-- Undo cannot issue, make partial progress, mark a deadline or close a duty.
inductive Status where
  | locked (state : String)
  | pending
  | absent
  deriving DecidableEq

def status (d : Duty) (tag : String) : Status :=
  if d.closings.contains tag || d.deadline.any (·.overdue == tag) then .locked tag
  else if d.pending.contains tag then .pending else .absent

def unchanged (d : Duty) (s : String) : Answer → Expr
  | .reject _ => yes
  | .commit t _ =>
    if d.status s != d.status t.tag then no
    else if !d.pending.contains s then yes
    else same d.terms prev (field t)

def Unchanged (d : Duty) (s : String) (ρ : Assignment) : Answer → Prop
  | .reject _ => True
  | .commit t _ => d.status s = d.status t.tag ∧
    (s ∈ d.pending → EqualOn d.terms (fun k => (prev k).val ρ) (read t))

private theorem unchanged_iff (d s a ρ) :
    (unchanged d s a).Holds ρ ↔ Unchanged d s ρ (evaluateAnswer ρ a) := by
  cases a with
  | reject => simp [unchanged,Unchanged,evaluateAnswer]
  | commit t ws =>
    by_cases h : d.status s = d.status t.tag <;> by_cases pending : s ∈ d.pending <;>
      simp [unchanged,Unchanged,evaluateAnswer,h,pending,same_iff,tag_evaluated,fields_evaluated]

def Satisfied (m : Program) (d : Duty) (r : Route) (ρ : Assignment) (a : Answer) :=
  d.Required m.toSchemaSet r.state (d.phase r.state r.event) ρ a ∧
    (r.reversible → d.Unchanged r.state ρ a)

def obligation (m : Program) (d : Duty) (r : Route) (a : Answer) :=
  let lifecycle := d.allows m.toSchemaSet r.state r.event a
  if r.reversible then conj lifecycle (d.unchanged r.state a) else lifecycle

theorem obligation_correct (m d r a ρ) :
    (obligation m d r a).Holds ρ ↔ Satisfied m d r ρ (evaluateAnswer ρ a) := by
  cases he : r.reversible <;> simp [obligation,allows,Satisfied,he,decision_iff,unchanged_iff]

def obligations (m : Program) (ds : List Duty) : Array Query :=
  (ds.flatMap fun d => checks m ("commitment " ++ d.name) (obligation m d)).toArray

theorem obligations_iff (m ds) :
    AllSatisfied (obligations m ds).toList ↔
      ∀ d ∈ ds, Ensures m (Satisfied m d) := by
  simp only [obligations,List.toList_toArray,all_flatMap]
  exact forall_congr' fun d => imp_congr Iff.rfl (checks_iff (obligation_correct m d))

end Duty
end Fox
