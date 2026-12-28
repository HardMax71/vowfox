import Lean.Data.Json
import Fox.Decision.Rounding
import Fox.Timed

namespace Fox.Runtime
variable {S E W : Type}

/-- The host saves the entire returned store with a compare-and-swap on
    revision. Each position in the append-only outbox identifies one request. -/
structure Store (S W : Type) where
  frame : Frame S
  entered : Nat := 0
  clock : Nat := 0
  processed : List String := []
  outbox : List W := []

def Store.revision (b : Store S W) := b.processed.length

inductive Input (E : Type) where
  | event (e : E)
  | wake
  | undo

structure Machine (S E W : Type) where
  run : S → E → Option (Result S W)
  reversible : S → E → Bool
  sameStage : S → S → Bool
  canUndo : Bool
  delay : S → Option Nat := fun _ => none
  internal : E → Bool := fun _ => false
  expiry : Option E := none

/-- First millisecond at which the timer has expired. -/
def nextWake (m : Machine S E W) (b : Store S W) : Option Nat :=
  (m.delay b.frame.current).map fun d => b.entered + d + 1

theorem nextWake_due (m : Machine S E W) (b : Store S W) (now : Nat) :
    (nextWake m b).any (· ≤ now) = Timed.due m.delay b.frame.current (now - b.entered) := by
  unfold nextWake Timed.due
  cases m.delay b.frame.current <;> simp
  omega

structure Turn (S W : Type) where
  frame : Frame S
  entered : Nat
  answers : List (Result S W) := []

def step (m : Machine S E W) (t : Turn S W) (now : Nat) (e : E) : Option (Turn S W) := do
  let s := t.frame.current
  let d ← m.run s e
  let f := applyResult t.frame (m.reversible s e) d
  return ⟨f,if m.sameStage s f.current then t.entered else now,t.answers ++ [d]⟩

def expire (m : Machine S E W) (b : Store S W) (now : Nat) : Option (Turn S W) :=
  let start : Turn S W := ⟨b.frame,b.entered,[]⟩
  if Timed.due m.delay b.frame.current (now - b.entered) then
    m.expiry.bind (step m start now)
  else some start

def turn (m : Machine S E W) (b : Store S W) (now : Nat) (input : Input E) :
    Option (Turn S W) := do
  let t ← expire m b now
  match input with
  | .wake => return t
  | .event e =>
    guard (!m.internal e)
    step m t now e
  | .undo =>
    guard m.canUndo
    let d := match t.frame.stack with
      | [] => Result.reject "NothingToUndo"
      | s :: _ => Result.commit s []
    let f := Fox.undo t.frame
    return ⟨f,if m.sameStage t.frame.current f.current then t.entered else now,t.answers ++ [d]⟩

def save (b : Store S W) (id : String) (now : Nat) (t : Turn S W) : Store S W :=
  ⟨t.frame,t.entered,now,id :: b.processed,b.outbox ++ t.answers.flatMap Result.work⟩

def post (m : Machine S E W) (b : Store S W) (id : String) (rev now : Nat) (input : Input E) :
    Except String (List (Result S W) × Store S W) :=
  if id ∈ b.processed then .error "Duplicate"
  else if rev ≠ b.revision then .error "StaleRevision"
  else if now < b.clock then .error "StaleTime"
  else match turn m b now input with
    | none => .error "InvalidInput"
    | some t => .ok (t.answers,save b id now t)

theorem duplicate {m : Machine S E W} {b id rev now input} (seen : id ∈ b.processed) :
    post m b id rev now input = .error "Duplicate" := by simp [post,seen]

theorem atomic {m : Machine S E W} {b id rev now input ds next}
    (ok : post m b id rev now input = .ok (ds,next)) :
    id ∉ b.processed ∧ rev = b.revision ∧ b.clock ≤ now ∧
    next.revision = rev + 1 ∧ next.outbox = b.outbox ++ ds.flatMap Result.work ∧
    (∀ retry clock cmd, post m next id retry clock cmd = .error "Duplicate") ∧
    ∃ t, turn m b now input = some t ∧ t.answers = ds ∧ next = save b id now t := by
  unfold post at ok
  split at ok
  · contradiction
  rename_i fresh
  split at ok
  · contradiction
  rename_i revision
  split at ok
  · contradiction
  rename_i time
  split at ok
  · contradiction
  rename_i t run
  cases ok
  refine ⟨fresh,Classical.byContradiction revision,Nat.le_of_not_gt time,?_,rfl,?_,t,run,rfl,rfl⟩
  · simp [save,Classical.byContradiction revision,Store.revision]
  · exact fun _ _ _ => duplicate (by simp [save])

variable {m : Machine S E W} {spec : Model S E W}

/-- The concrete adapter must use the certified selection and undo policy. -/
structure Refines (m : Machine S E W) (spec : Model S E W) : Prop where
  decision : ∀ s e d, m.run s e = some d → spec.admits s e ∧ Selected (spec.rules s e) d
  policy : ∀ s e, m.reversible s e = spec.reversible s e

theorem step_sound (h : Refines m spec) {t next now e} (prior : Reachable spec t.frame)
    (ok : step m t now e = some next) : Reachable spec next.frame := by
  simp only [step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨d,run,rfl⟩ := ok
  obtain ⟨adm,sel⟩ := h.decision _ _ _ run
  simp only [h.policy]
  exact .forward prior adm sel

theorem turn_sound (h : Refines m spec) {b now input t} (prior : Reachable spec b.frame)
    (ok : turn m b now input = some t) : Reachable spec t.frame := by
  unfold turn at ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨u,first,rest⟩ := ok
  have reached : Reachable spec u.frame := by
    unfold expire at first
    split at first
    · simp only [Option.bind_eq_some_iff] at first
      obtain ⟨e,_,run⟩ := first
      exact step_sound h prior run
    · cases first
      exact prior
  cases input with
  | wake => cases rest; exact reached
  | event =>
    simp only [Option.bind_eq_some_iff] at rest
    obtain ⟨_,_,run⟩ := rest
    exact step_sound h reached run
  | undo =>
    simp only [Option.bind_eq_some_iff] at rest
    obtain ⟨_,_,out⟩ := rest
    cases out
    exact .back reached

theorem post_sound (h : Refines m spec) {b id rev now input ds next} (prior : Reachable spec b.frame)
    (ok : post m b id rev now input = .ok (ds,next)) :
    Reachable spec next.frame ∧ next.outbox = b.outbox ++ ds.flatMap Result.work := by
  obtain ⟨_,_,_,_,work,_,t,run,_,rfl⟩ := atomic ok
  exact ⟨turn_sound h prior run,work⟩

/-- A sequence of persisted turns, including refusals, wake-ups and undo.
    Failed posts produce no replacement store and therefore add no turn. -/
inductive Posts (m : Machine S E W) (base : Store S W) :
    Store S W → List String → List (Result S W) → Prop where
  | start : Posts m base base [] []
  | next {prior ids answers id revision now input ds after} :
      Posts m base prior ids answers →
      post m prior id revision now input = .ok (ds,after) →
      Posts m base after (ids ++ [id]) (answers ++ ds)

theorem posts_sound (h : Refines m spec) {base final ids answers}
    (started : Reachable spec base.frame) (run : Posts m base final ids answers) :
    Reachable spec final.frame ∧ final.outbox = base.outbox ++ answers.flatMap Result.work ∧
    final.processed = ids.reverse ++ base.processed ∧ ids.Nodup ∧
    ∀ id ∈ ids, ∀ rev now cmd, post m final id rev now cmd = .error "Duplicate" := by
  induction run with
  | start => simp [started]
  | @next prior ids answers id rev now input ds after _ ok ih =>
    obtain ⟨priorOk,outbox,processed,unique,_⟩ := ih
    obtain ⟨reached,work⟩ := post_sound h priorOk ok
    obtain ⟨fresh,_,_,_,_,_,t,_,_,rfl⟩ := atomic ok
    have unseen : id ∉ ids := by
      intro member
      exact fresh (by simp [processed,member])
    refine ⟨reached,?_,?_,?_,?_⟩
    · rw [work,outbox,List.flatMap_append,List.append_assoc]
    · simp [save,processed]
    · rw [List.nodup_append]
      exact ⟨unique,by simp,by simp; grind⟩
    · intro k mem rev now cmd
      apply duplicate
      simp [save,processed]
      simp at mem
      grind

structure Command (E : Type) where
  id : String
  revision : Nat
  now : Nat
  input : Input E

/-- The host decides how to read one case and atomically replace its
    store, outbox and wake time if the saved revision still matches. -/
structure Adapter (M : Type → Type) (Key S W : Type) where
  load : Key → M (Store S W)
  commit : Key → Nat → Store S W → Option Nat → M Bool

def Adapter.submit {M : Type → Type} [Monad M] {Key : Type}
    (host : Adapter M Key S W) (machine : Machine S E W) (key : Key) (c : Command E) :
    M (Except String (List (Result S W))) := do
  let store ← host.load key
  match post machine store c.id c.revision c.now c.input with
  | .error why => return .error why
  | .ok (answers,next) =>
    if ← host.commit key c.revision next (nextWake machine next) then return .ok answers
    return .error "StaleRevision"


def replay (m : Machine S E W) (b : Store S W) :
    List (Command E) → Except String (Store S W × List (List W))
  | [] => .ok (b,[])
  | c :: cs => do
    let (ds,next) ← post m b c.id c.revision c.now c.input
    let (last,rest) ← replay m next cs
    return (last,ds.flatMap Result.work :: rest)

private theorem replay_posts {m : Machine S E W} {base b ids ds cmds last batches}
    (prior : Posts m base b ids ds) (ok : replay m b cmds = .ok (last,batches)) :
    ∃ answers, Posts m base last (ids ++ cmds.map Command.id) answers ∧
      answers.flatMap Result.work = ds.flatMap Result.work ++ batches.flatten := by
  induction cmds generalizing b ids ds batches with
  | nil =>
    simp [replay] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact ⟨ds,by simpa using prior,by simp⟩
  | cons c cs ih =>
    cases h : post m b c.id c.revision c.now c.input with
    | error => simp [replay,h,Bind.bind,Except.bind] at ok
    | ok pair =>
      obtain ⟨step,next⟩ := pair
      cases rest : replay m next cs with
      | error => simp [replay,h,rest,Bind.bind,Except.bind] at ok
      | ok pair =>
        obtain ⟨t,ws⟩ := pair
        simp [replay,h,rest,Bind.bind,Except.bind,Pure.pure,Except.pure] at ok
        obtain ⟨rfl,rfl⟩ := ok
        obtain ⟨answers,posts,work⟩ := ih (.next prior h) rest
        exact ⟨answers,by simpa using posts,by simpa using work⟩

theorem replay_sound {m : Machine S E W} {spec b cmds last batches}
    (h : Refines m spec) (start : Reachable spec b.frame)
    (ok : replay m b cmds = .ok (last,batches)) :
    Reachable spec last.frame ∧ last.outbox = b.outbox ++ batches.flatten ∧
    last.processed = (cmds.map Command.id).reverse ++ b.processed ∧
    (cmds.map Command.id).Nodup := by
  obtain ⟨_,posts,work⟩ := replay_posts .start ok
  obtain ⟨reached,outbox,ids,unique,_⟩ := posts_sound h start posts
  exact ⟨reached,by simpa [work] using outbox,by simpa using ids,by simpa using unique⟩

def ordinary : Option E → Input E
  | none => .wake
  | some e => .event e

theorem timed_turn (m : Machine S E W) (valid : S → Bool) (expiry : E)
    (b : Store S W) (now : Nat) (input : Option E)
    (scheduled : m.expiry = some expiry) (admitted : valid b.frame.current = true) :
    (turn m b now (ordinary input)).map Turn.answers =
      Timed.run m.delay valid m.internal expiry m.run b.frame.current (now - b.entered) input := by
  cases input with
  | none =>
    cases due : Timed.due m.delay b.frame.current (now - b.entered) <;>
      cases run : m.run b.frame.current expiry <;>
      simp [turn,expire,ordinary,step,scheduled,Timed.run,admitted,guard,due,run]
  | some e =>
    cases due : Timed.due m.delay b.frame.current (now - b.entered)
    · cases internal : m.internal e <;> cases run : m.run b.frame.current e <;>
        simp [turn,expire,ordinary,step,Timed.run,admitted,guard,due,internal,run] <;> rfl
    · cases run : m.run b.frame.current expiry with
      | none =>
        cases internal : m.internal e <;>
          simp [turn,expire,ordinary,step,scheduled,Timed.run,admitted,guard,due,internal,run]
      | some a =>
        cases internal : m.internal e <;> cases a <;>
          simp [turn,expire,ordinary,step,scheduled,Timed.run,admitted,guard,due,internal,run,
            Result.after,applyResult] <;> split <;> rfl
end Fox.Runtime
