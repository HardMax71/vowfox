import Fox.Extension.Commitment
import Fox.Decision.Replay
import Fox.Decision.Normalize

namespace Fox.Journal
open Expr

structure Spec where
  duty : Duty
  qty : Balance
  high : Nat
  roles : Table String
  deriving Repr, DecidableEq

def resolve (m : Program) (duties : List Duty) : Check (Option Spec) := do
  let journals := m.annotations.filter (·.kind == "journal")
  if journals.isEmpty then
    if m.annotations.any (·.kind == "history") then throw "history requires a journal"
    return none
  let [n] := journals | throw "only one journal is allowed"
  ensure n (m.timers.isEmpty && !m.annotations.any (·.kind == "undo")) "journal with timers or undo"
  ensure n (m.types.lookup (n.word 3) == some .key) "journal requires a key"
  let some duty := duties.find? (·.name == n.word 1) | throw "unknown journal commitment"
  let some qty := duty.balance | throw "journal requires partial fulfillment"
  ensure n (!duty.quantities.any (fun f => (m.fixed.lookup f).isSome)) "fixed journal quantity"
  let fields ← lookup n m.states duty.pending.head!
  let .number 1 hi ← lookup n m.types (fields.lookup qty.left).get! | throw "journal quantity must start at one"
  for other in duties.filter (·.name != duty.name) do
    ensure n (!other.terms.any duty.quantities.contains) "journal quantities shared by another duty"
  for x in m.annotations.filter (·.kind == "exchange") do
    ensure n (!(x.one "names").names.any duty.quantities.contains) "adjustable exchange key"
  let roles := [("amend",n.word 7),("correct",n.word 10),("reverse",n.word 13)]
  for (_,role) in roles do
    ensure n (m.events.any fun (tag,_) => tag.startsWith (role ++ ".")) s!"unknown authority {role}"
  return some ⟨duty,qty,hi,roles⟩

inductive Command where
  | ordinary (input : Record)
  | adjust (kind actor receipt : String) (amount : Nat)
  deriving BEq, Inhabited, DecidableEq

structure Book where
  state : Record := {tag := "fresh"}
  -- Command identity includes the expected revision. Rejected posts never enter this log.
  accepted : Table (Nat × Command) := []
  credits : Table Int := []
  deriving Inhabited

-- A zero replacement is a reversal. Retain the receipt so a second
-- reversal is distinguishable from a reference to an unknown receipt.
structure Ledger where
  total : Int
  left : Int
  credits : Table Int

namespace Ledger

def progress (b : Ledger) (id : String) (remaining : Int) : Ledger :=
  {b with left := remaining, credits := (id,b.left - remaining) :: b.credits}

def amend (b : Ledger) (total : Int) : Ledger :=
  {b with total, left := b.left + (total - b.total)}

def replace (b : Ledger) (target : String) (old value : Int) : Ledger :=
  {b with left := b.left + (old - value),
          credits := b.credits.map (fun (k,v) => (k,if k = target then value else v))}

inductive Reachable : Ledger → Prop where
  | issue {total} : total > 0 → Reachable ⟨total,total,[]⟩
  | count {b id left} : Reachable b → id ∉ b.credits.map Prod.fst →
      0 < left → left < b.left → Reachable (b.progress id left)
  | amendment {b total} : Reachable b → 0 < (b.amend total).left → Reachable (b.amend total)
  | correction {b target old value} : Reachable b → (target,old) ∈ b.credits →
      0 < old → 0 ≤ value → 0 < (b.replace target old value).left →
      (b.replace target old value).left ≤ b.total → Reachable (b.replace target old value)

end Ledger

private def amount (s : Record) (k : String) := (s.fields.lookup k).get!.val []
private def updated (s : Record) (changes : Values) : Record :=
  {s with fields := s.fields.map (fun (k,v) => (k,(changes.lookup k).getD v))}

-- Low-level result used by the history proof. Call submit for checked journal posts.
def execute (m : Program) (j : Spec) (b : Book) (id : String) (cmd : Command) :
    Check (Answer × Table Int) := do
  let refuse := fun reason => (Result.reject reason,b.credits)
  let s := b.state
  let q := j.qty
  match cmd with
  | .ordinary e =>
    let d ← decideStep m s e
    if e.tag == q.progress then
      if let .commit t _ := d then
        let ledger := Ledger.mk (amount s q.total) (amount s q.left) b.credits
        return (d,(ledger.progress id (amount t q.left)).credits)
    return (d,b.credits)
  | .adjust kind _ target input =>
    if !j.duty.pending.contains s.tag then return refuse "NotPending"
    let ledger := Ledger.mk (amount s q.total) (amount s q.left) b.credits
    let newValue := (input : Int)
    let mut next := ledger.amend newValue
    if kind != "amend" then
      let some old := b.credits.lookup target | return refuse "UnknownReceipt"
      if old == 0 then return refuse "ReversedReceipt"
      if newValue == old then return refuse "Unchanged"
      next := ledger.replace target old newValue
    else if newValue == ledger.total then return refuse "Unchanged"
    if (kind != "reverse" && input == 0) || input > j.high || next.left ≤ 0 || next.left > next.total then
      return refuse "InvalidBalance"
    let t := updated s [(q.left,.num next.left),(q.total,.num next.total)]
    return (.commit t [], next.credits)

-- Revision and identity checks precede authorization and execution. This
-- lets a retry of an accepted post report Duplicate even after a later edit.
def Authorized (j : Spec) : Command → Bool
  | .ordinary _ => true
  | .adjust kind actor _ input =>
    j.roles.lookup kind == some actor && (kind != "reverse" || input == 0)

def Balanced (j : Spec) (s : Record) (cs : Table Int) :=
  (cs.map Prod.fst).Nodup ∧ (∀ p ∈ cs, 0 ≤ p.2) ∧
  (j.duty.pending.contains s.tag → 0 < amount s j.qty.left ∧
    amount s j.qty.left + (cs.map Prod.snd).sum = amount s j.qty.total)

-- Keep the direct list specification for kernel reduction in certificates.
-- Compiled replay and resumption use the equivalent set scan.
private def distinctIds (xs : List String) := decide xs.Nodup

private def scanIds (seen : Std.HashSet String) : List String → Bool
  | [] => true
  | x :: xs => if seen.contains x then false else scanIds (seen.insert x) xs

private theorem scanIds_iff (seen : Std.HashSet String) (xs : List String) :
    scanIds seen xs ↔ xs.Nodup ∧ ∀ x ∈ xs, x ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [scanIds]
  | cons x xs ih =>
    simp [scanIds,ih,Std.HashSet.contains_iff_mem,Std.HashSet.mem_insert,List.nodup_cons]
    grind

private def distinctFast (xs : List String) := scanIds ∅ xs

@[csimp] private theorem distinctIds_eq_fast : distinctIds = distinctFast := by
  funext xs
  apply Bool.eq_iff_iff.mpr
  simp [distinctIds,distinctFast,scanIds_iff]

def audit (j : Spec) (s : Record) (cs : Table Int) :=
  distinctIds (cs.map Prod.fst) && cs.all (fun p => 0 ≤ p.2) &&
    (!j.duty.pending.contains s.tag ||
      (decide (0 < amount s j.qty.left) &&
        amount s j.qty.left + (cs.map Prod.snd).sum == amount s j.qty.total))

private theorem audited {j s cs} (ok : audit j s cs) : Balanced j s cs := by
  simp only [audit,distinctIds,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',beq_iff_eq] at ok
  exact ⟨ok.1.1,ok.1.2,fun active => ok.2.resolve_left (by rw [active]; decide)⟩

def submit (m : Program) (j : Spec) (b : Book) (id : String) (rev : Nat) (cmd : Command) :
    Check (Answer × Book) :=
  let refuse := fun reason => Except.ok (Result.reject reason,b)
  match b.accepted.lookup id with
  | some prev => refuse (if prev = (rev,cmd) then "Duplicate" else "ConflictingId")
  | none =>
    if rev ≠ b.accepted.length then refuse "StaleRevision"
    else if !Authorized j cmd then refuse "Unauthorized"
    else match execute m j b id cmd with
    | .error msg => .error msg
    | .ok (.reject reason,_) => refuse reason
    | .ok (.commit s ws,cs) =>
      if !(m.inv s.tag).holds (s.assignment "state") then .error "journal invariant violation"
      else if !audit j s cs then .error "unbalanced receipt journal"
      else .ok (.commit s ws,⟨s,(id,(rev,cmd)) :: b.accepted,cs⟩)

theorem duplicate {m j} {b : Book} {id rev cmd} (old : b.accepted.lookup id = some (rev,cmd)) :
    submit m j b id rev cmd = .ok (.reject "Duplicate",b) := by simp [submit,old]

theorem conflict {m j} {b : Book} {id rev cmd prev} (old : b.accepted.lookup id = some prev)
    (diff : prev ≠ (rev,cmd)) :
    submit m j b id rev cmd = .ok (.reject "ConflictingId",b) := by simp [submit,old,diff]

theorem stale {m j} {b : Book} {id rev cmd} (fresh : b.accepted.lookup id = none) (wrong : rev ≠ b.accepted.length) :
    submit m j b id rev cmd = .ok (.reject "StaleRevision",b) := by simp [submit,fresh,wrong]

structure Consistent (m : Program) (j : Spec) (b : Book) : Prop where
  unique : (b.accepted.map Prod.fst).Nodup
  revisions : (b.accepted.map fun x => x.2.1).reverse = List.range b.accepted.length
  authority : ∀ p ∈ b.accepted, Authorized j p.2.2
  accounting : b.accepted ≠ [] → (m.inv b.state.tag).holds (b.state.assignment "state") ∧
    Balanced j b.state b.credits

theorem submit_sound {m j b id rev cmd d next}
    (prior : Consistent m j b) (ok : submit m j b id rev cmd = .ok (d,next)) :
    Consistent m j next ∧
    match d with
    | .reject _ => next = b
    | .commit s _ => next.state = s ∧ next.accepted = (id,(rev,cmd)) :: b.accepted := by
  simp only [submit] at ok
  split at ok
  · cases ok
    exact ⟨prior,rfl⟩
  rename_i fresh
  split at ok
  · cases ok
    exact ⟨prior,rfl⟩
  next revOk =>
    split at ok
    · cases ok
      exact ⟨prior,rfl⟩
    next auth =>
      split at ok
      · contradiction
      · cases ok
        exact ⟨prior,rfl⟩
      next s ws cs _ =>
        split at ok
        · contradiction
        next inv =>
          split at ok
          · contradiction
          next balanced =>
            cases ok
            refine ⟨⟨?_,?_,?_,?_⟩,rfl,rfl⟩
            · simp only [List.map_cons,List.nodup_cons]
              refine ⟨?_,prior.unique⟩
              intro mem
              obtain ⟨p,hp,eq⟩ := List.mem_map.mp mem
              have := List.lookup_eq_none_iff.mp fresh p hp
              simp [eq] at this
            · simp [prior.revisions,List.range_succ,Classical.byContradiction revOk]
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | mem
              · simpa using auth
              · exact prior.authority p mem
            · exact fun _ => ⟨by simpa using inv,audited (by simpa using balanced)⟩

private def parseCommand (m : Program) (n : Node) : Check Command := do
  if let some input := n.find? "request" then do
    pure (Command.ordinary (← sample m [] m.events input))
  else do
    let kind := n.word 3
    let actor := n.afterWord "by"
    ensure n (m.events.any fun (tag,_) => tag.startsWith (actor ++ ".")) s!"unknown authority {actor}"
    let qty := if kind == "reverse" then 0 else (numeral (n.afterWord "to")).get!
    pure (Command.adjust kind actor (if kind == "amend" then "" else n.word 4) qty)


private def posting (m : Program) (j : Spec) (b : Book) (n : Node) : Check Book := do
  let cmd ← parseCommand m n
  let id := n.word 0
  let rev := (numeral (n.word 2)).get!
  let (d,next) ← submit m j b id rev cmd
  expectResult m [] (n.one "result") d
  return next

def replay (m : Program) (j : Spec) (history : Node) : Check Book :=
  (history.all "posting").foldlM (posting m j) {}

private theorem posting_sound {m j b n next}
    (prior : Consistent m j b) (ok : posting m j b n = .ok next) : Consistent m j next := by
  cases parse : parseCommand m n with
  | error => simp [posting,parse,Bind.bind,Except.bind] at ok
  | ok cmd =>
    cases step : submit m j b (n.word 0) (numeral (n.word 2)).get! cmd with
    | error => simp [posting,parse,step,Bind.bind,Except.bind] at ok
    | ok result =>
      obtain ⟨answer,book⟩ := result
      cases expect : expectResult m [] (n.one "result") answer <;>
        simp [posting,parse,step,expect,Bind.bind,Except.bind,Pure.pure,Except.pure] at ok
      subst next
      exact (submit_sound prior step).1

theorem replay_sound {m j history b} (ok : replay m j history = .ok b) :
    Consistent m j b := by
  have preserve (ns : List Node) (start) (prior : Consistent m j start)
      (steps : ns.foldlM (posting m j) start = .ok b) : Consistent m j b := by
    induction ns generalizing start with
    | nil =>
      change Except.ok start = _ at steps
      cases steps
      exact prior
    | cons n ns ih =>
      rw [List.foldlM_cons] at steps
      cases step : posting m j start n with
      | error => simp [step,Bind.bind,Except.bind] at steps
      | ok next =>
        rw [step] at steps
        exact ih next (posting_sound prior step) steps
  exact preserve _ {} ⟨.nil,rfl,by simp,by simp⟩ ok

-- One replacement changes the sum by precisely new - old. IDs are unique.
theorem replaceCredit {α : Type} [DecidableEq α] (id : α) (v old : Int)
    (xs : List (α × Int)) (unique : (xs.map Prod.fst).Nodup) (entry : (id,old) ∈ xs) :
    (xs.map (fun x => if x.1 = id then v else x.2)).sum =
      (xs.map Prod.snd).sum + v - old := by
  induction xs with
  | nil => simp at entry
  | cons a xs ih =>
    simp only [List.map_cons, List.nodup_cons] at unique
    rcases List.mem_cons.mp entry with h | h
    · subst a
      have untouched : xs.map (fun x => if x.1 = id then v else x.2) = xs.map Prod.snd := by
        apply List.map_congr_left
        intro x hx
        have ne : x.1 ≠ id := by
          intro eq
          exact unique.1 (List.mem_map.mpr ⟨x,hx,eq⟩)
        simp [ne]
      simp [untouched]
      omega
    · have ne : a.1 ≠ id := by
        intro eq
        apply unique.1
        exact List.mem_map.mpr ⟨(id,old),h,eq.symm⟩
      simp only [List.map_cons,List.sum_cons,ite_eq_right ne,ih unique.2 h]
      omega

theorem Ledger.accounting {b : Ledger} (h : b.Reachable) :
    (b.credits.map Prod.fst).Nodup ∧ 0 < b.left ∧ b.left ≤ b.total ∧
      b.left + (b.credits.map Prod.snd).sum = b.total := by
  induction h with
  | issue pos => simp [pos]
  | count _ fresh pos less ih =>
    simp only [progress, List.map_cons, List.nodup_cons, List.sum_cons]
    exact ⟨⟨fresh,ih.1⟩,pos,by omega,by omega⟩
  | amendment _ pos ih =>
    simp only [amend] at pos ⊢
    exact ⟨ih.1,pos,by omega,by omega⟩
  | @correction b target old v _ entry _ _ pos room ih =>
    refine ⟨?_,pos,room,?_⟩
    · simpa [replace, List.map_map, Function.comp_def] using ih.1
    · simp only [replace, List.map_map, Function.comp_def]
      rw [replaceCredit target v old b.credits ih.1 entry]
      omega

-- Other credits stand for the sum of all receipts except the selected one.
inductive Adjustment where
  | amend | correct | reverse
  deriving DecidableEq

def Adjustment.name : Adjustment → String
  | .amend => "amend"
  | .correct => "correct"
  | .reverse => "reverse"

def query (m : Program) (j : Spec) (s : String) (mode : Adjustment) : Query :=
  let fields := (m.states.lookup s).getD []
  let left := var ("state_" ++ j.qty.left)
  let total := var ("state_" ++ j.qty.total)
  let old := var "receipt"
  let rest := var "otherCredits"
  let qty := var "quantity"
  let positive := fun v => op ">" v (.num 0)
  let room := fun v => conj (positive v) (op "<=" v (.num j.high))
  let change := mode != .amend
  let newCredit := if mode == .reverse then num 0 else qty
  let newTotal := if change then total else qty
  let next := op "+" left (if change then op "-" old newCredit else op "-" qty total)
  let base := every [m.bounds fields (variables "state" fields),m.inv s, op ">=" rest (.num 0),
    op "==" (op "+" left (if change then op "+" rest old else rest)) total,
    if change then positive old else yes, if mode == .reverse then yes else room qty,
    op "!=" newCredit (if change then old else total), room next, op "<=" next newTotal]
  let inv := replaceFields "state" [(j.qty.total,newTotal),(j.qty.left,next)] (m.inv s)
  let sum := if change then op "+" rest newCredit else rest
  let good := conj inv (op "==" (op "+" next sum) newTotal)
  ⟨s!"journal {j.duty.name} {s} {mode.name}",conj base (not' good),false⟩

def obligations (m : Program) (j : Spec) : Array Query :=
  (j.duty.pending.flatMap fun s =>
    [.amend,.correct,.reverse].map (query m j s)).toArray

-- An adjustment edits two state bindings simultaneously. Both the invariant
-- and the accounting equation must hold for the resulting balance.
def Adjustment.Preserves (m : Program) (j : Spec) (s : String) (mode : Adjustment)
    (ρ : Assignment) : Prop :=
  let fields := (m.states.lookup s).getD []
  let get := fun k => (ρ.lookup k).getD 0
  let left := get ("state_" ++ j.qty.left)
  let total := get ("state_" ++ j.qty.total)
  let other := get "otherCredits"
  let receipt := get "receipt"
  let qty := get "quantity"
  let room := fun (x : Int) => 0 < x ∧ x ≤ j.high
  let preserves := fun (before after nextTotal nextLeft : Int) =>
    left + before = total → room nextLeft → nextLeft ≤ nextTotal →
      (m.inv s).Holds (("state_" ++ j.qty.total,nextTotal) :: ("state_" ++ j.qty.left,nextLeft) :: ρ) ∧
        nextLeft + after = nextTotal
  (m.bounds fields (variables "state" fields)).Holds ρ →
    (m.inv s).Holds ρ → 0 ≤ other →
    match mode with
    | .amend => room qty → qty ≠ total →
      preserves other other qty (left + (qty - total))
    | .correct => 0 < receipt → room qty → qty ≠ receipt →
      preserves (other + receipt) (other + qty) total (left + (receipt - qty))
    | .reverse => 0 < receipt →
      preserves (other + receipt) other total (left + receipt)

def Safe (m : Program) (j : Spec) :=
  ∀ s ∈ j.duty.pending, ∀ mode ρ, Adjustment.Preserves m j s mode ρ

-- After normalisation the premises differ only in order. A reversal
-- also tests receipt ≠ 0, which follows from the positive receipt.
open Proof.Normalize in
theorem query_correct (m j s mode) :
    (query m j s mode).Valid ↔ ∀ ρ, Adjustment.Preserves m j s mode ρ := by
  cases mode <;>
    simp [query,Query.Valid,Adjustment.Preserves,holdsLe,holdsGt,holdsGe,holdsEq,holdsNe] <;>
    simp [Holds,replaceFields,subst_preserves_semantics,add,sub,Proof.Normalize.var,Proof.Normalize.num] <;>
    constructor <;> intro h ρ <;> intros <;> apply h ρ <;>
      first | assumption | apply Int.ne_of_lt; assumption

theorem obligations_iff (m j) : AllSatisfied (obligations m j).toList ↔ Safe m j := by
  simp only [obligations,List.toList_toArray,Extension.all_flatMap,Safe]
  apply forall_congr'
  intro s
  apply imp_congr Iff.rfl
  simp only [AllSatisfied,List.forall_mem_map,List.forall_mem_cons,List.not_mem_nil,
    false_implies,implies_true,and_true,query_correct]
  exact ⟨fun h mode => by cases mode; exact h.1; exact h.2.1; exact h.2.2,
    fun h => ⟨h .amend,h .correct,h .reverse⟩⟩

-- Location numbers and annotations are immaterial to execution. Removing
-- them makes the executable model stable across canonical formatting.
private def clear : Core.Decision → Core.Decision
  | .gate _ g r rest => .gate 0 g r (clear rest)
  | .choose bs d => .choose (bs.map fun b => {b with line := 0}) (d.map fun x => (0,x.2))

def executable (m : Program) : Program :=
  {m with annotations := [],routes := m.routes.map fun r => {r with handler := clear r.handler}}

-- Erasing source locations cannot change execution, including the unique
-- enabled branch test. Equal answers on two arms must remain two answers.
private def clearRule (b : Rule) := {b with line := 0}
private def clearRoute (r : Route) := {r with handler := clear r.handler}

private theorem clear_compile (d : Core.Decision) (p : Expr) :
    (clear d).compile p = (d.compile p).map clearRule := by
  induction d generalizing p with
  | gate _ _ _ _ ih => simp [clear,Core.Decision.compile,clearRule,ih]
  | choose bs d =>
    cases d <;> simp [clear,Core.Decision.compile,clearRule,List.map_map,Function.comp_def]

private theorem clear_route (m : Program) (s e : String) :
    (executable m).route s e = (m.route s e).map clearRoute := by
  simp only [Program.route,executable,List.find?_map,Function.comp_def]
  cases found : m.routes.find? (fun r => r.state == s && r.event == e) <;> rfl

theorem decide_executable (m : Program) (s e : Record) :
    decideStep (executable m) s e = decideStep m s e := by
  simp only [decideStep,clear_route]
  cases h : m.route s.tag e.tag with
  | error => rfl
  | ok r =>
    simp only [Except.map,Bind.bind,Except.bind,clearRoute,Route.rules,clear_compile,
      List.filter_map,Function.comp_def,clearRule]
    split
    · generalize List.filter (fun x : Rule => x.enabled.holds (s.assignment "state" ++ e.assignment "event"))
        (r.handler.compile Expr.yes) = bs
      cases bs with
      | nil => rfl
      | cons a bs => cases bs <;> rfl
    · rfl

theorem submit_executable (m : Program) (j : Spec) (b : Book) (id : String) (rev : Nat) (cmd : Command) :
    submit (executable m) j b id rev cmd = submit m j b id rev cmd := by
  have act : execute (executable m) j b id cmd = execute m j b id cmd := by
    cases cmd <;> simp only [execute,decide_executable]
  simp only [submit,act]
  rfl

-- External records must supply every declared field in order, as a value.
def wellFormed (m : Program) : Command → Bool
  | .adjust .. => true
  | .ordinary e =>
    match m.events.lookup e.tag with
    | none => false
    | some fs => fs.map Prod.fst == e.fields.map Prod.fst &&
      e.fields.all (fun (_,x) => match x with | .num _ => true | _ => false) &&
      (m.bounds fs e.fields).holds []

def submitChecked (m : Program) (j : Spec) (b : Book) (id : String) (rev : Nat) (cmd : Command) :=
  if wellFormed m cmd then submit m j b id rev cmd else .error "InvalidInput"

theorem checked_sound {m j b id rev cmd d next}
    (prior : Consistent m j b) (ok : submitChecked m j b id rev cmd = .ok (d,next)) :
    Consistent m j next ∧ submit m j b id rev cmd = .ok (d,next) := by
  unfold submitChecked at ok
  split at ok
  · exact ⟨(submit_sound prior ok).1,ok⟩
  · contradiction

end Fox.Journal
