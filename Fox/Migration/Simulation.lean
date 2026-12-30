import Fox.Application.Runtime

/- When do old continuations survive a change of state representation?
   The new event type can include extra requests. The theorem quantifies
   over old events mapped into that type, preserving ordered work. -/
namespace Fox.Migration.Simulation
open Fox Fox.Runtime

variable {S T E F W : Type}

def answer (f : S → T) : Result S W → Result T W
  | .reject code => .reject code
  | .commit s ws => .commit (f s) ws

def frame (f : S → T) (v : Frame S) : Frame T := ⟨f v.current,v.stack.map f⟩
def batch (f : S → T) (t : Turn S W) : Turn T W :=
  ⟨frame f t.frame,t.entered,t.answers.map (answer f)⟩
def store (f : S → T) (b : Store S W) : Store T W :=
  ⟨frame f b.frame,b.entered,b.clock,b.processed,b.outbox⟩
def input (g : E → F) : Input E → Input F
  | .event e => .event (g e)
  | .wake => .wake
  | .undo => .undo
def command (g : E → F) (c : Command E) : Command F :=
  ⟨c.id,c.revision,c.now,input g c.input⟩

/-- Sufficient local obligations. No history enumeration enters the proof. -/
structure Agrees (m : Machine S E W) (n : Machine T F W) (f : S → T) (g : E → F) : Prop where
  run : ∀ s e, n.run (f s) (g e) = (m.run s e).map (answer f)
  reversible : ∀ s e, n.reversible (f s) (g e) = m.reversible s e
  stage : ∀ s t, n.sameStage (f s) (f t) = m.sameStage s t
  canUndo : n.canUndo = m.canUndo
  delay : ∀ s, n.delay (f s) = m.delay s
  internal : ∀ e, n.internal (g e) = m.internal e
  expiry : n.expiry = m.expiry.map g

variable {m : Machine S E W} {n : Machine T F W} {f : S → T} {g : E → F}

theorem wake (h : Agrees m n f g) (b : Store S W) :
    nextWake n (store f b) = nextWake m b := by
  simp [nextWake,store,frame,h.delay]

private theorem apply_eq (s : Frame S) (rev : Bool) (a : Result S W) :
    applyResult (frame f s) rev (answer f a) = frame f (applyResult s rev a) := by
  cases a <;> cases rev <;> rfl

theorem action (h : Agrees m n f g) (t : Turn S W) (now : Nat) (e : E) :
    step n (batch f t) now (g e) = (step m t now e).map (batch f) := by
  simp only [step,batch,show (frame f t.frame).current = f t.frame.current from rfl,
    h.run,h.reversible,Bind.bind]
  cases m.run t.frame.current e with
  | none => rfl
  | some a =>
    simp [apply_eq,batch]
    simp [frame,h.stage]

theorem expiration (h : Agrees m n f g) (b : Store S W) (now : Nat) :
    expire n (store f b) now = (expire m b now).map (batch f) := by
  have due : Timed.due n.delay (store f b).frame.current (now - (store f b).entered) =
      Timed.due m.delay b.frame.current (now - b.entered) := by
    simp [Timed.due,store,frame,h.delay]
  unfold expire
  rw [due,h.expiry]
  split
  · cases m.expiry with
    | none => rfl
    | some e => exact action h ⟨b.frame,b.entered,[]⟩ now e
  · rfl

theorem command_turn (h : Agrees m n f g) (b : Store S W) (now : Nat) (i : Input E) :
    turn n (store f b) now (input g i) = (turn m b now i).map (batch f) := by
  simp only [turn,expiration h,Bind.bind]
  cases expire m b now with
  | none => rfl
  | some t =>
    cases i with
    | wake => rfl
    | event e =>
      simp only [input,h.internal]
      cases m.internal e
      · exact action h t now e
      · rfl
    | undo =>
      simp only [input,h.canUndo]
      cases m.canUndo with
      | false => rfl
      | true =>
        cases stack : t.frame.stack <;>
          simp [batch,guard,frame,Fox.undo,h.stage,answer,List.map_append,stack]

private theorem work (ds : List (Result S W)) :
    (ds.map (answer f)).flatMap Result.work = ds.flatMap Result.work := by
  induction ds with
  | nil => rfl
  | cons a xs ih => cases a <;> simp [answer,Result.work,ih]

private theorem saved (b : Store S W) (id : String) (now : Nat) (t : Turn S W) :
    save (store f b) id now (batch f t) = store f (save b id now t) := by
  simp only [save,store,batch,work]

theorem stored_command (h : Agrees m n f g) (b : Store S W) (id : String) (rev now : Nat)
    (i : Input E) :
    post n (store f b) id rev now (input g i) =
      (post m b id rev now i).map (fun p => (p.1.map (answer f),store f p.2)) := by
  rw [post,post,command_turn h]
  simp only [Store.revision,show (store f b).processed = b.processed from rfl,
    show (store f b).clock = b.clock from rfl]
  by_cases dup : id ∈ b.processed
  · simp [dup,Except.map]
  by_cases revs : rev ≠ b.processed.length
  · simp [dup,revs,Except.map]
  by_cases stale : now < b.clock
  · simp [dup,revs,stale,Except.map]
  simp only [ite_eq_right dup,ite_eq_right revs,ite_eq_right stale]
  cases turn m b now i with
  | none => rfl
  | some t =>
    simp only [Option.map_some,saved]
    rfl

theorem all_commands (h : Agrees m n f g) (b : Store S W) (cs : List (Command E)) :
    replay n (store f b) (cs.map (command g)) =
      (replay m b cs).map (fun p => (store f p.1,p.2)) := by
  induction cs generalizing b with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons,replay,replay]
    simp only [command,stored_command h]
    cases post m b c.id c.revision c.now c.input with
    | error => rfl
    | ok pair =>
      obtain ⟨ds,t⟩ := pair
      simp only [Except.map,Bind.bind,Except.bind,ih,work]
      cases replay m t cs with
      | error => rfl
      | ok pair => cases pair; rfl

end Fox.Migration.Simulation
