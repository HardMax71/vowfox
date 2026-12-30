import Time
import Fox.Application.Runtime

/- Simulation of the released turn interpreter. Keep the entire frame,
   including any undo stack, and every answer in order. Only age is capped. -/
namespace RuntimeStudy
open Fox Fox.Runtime TurnTime

variable {S E W : Type} (m : Runtime.Machine S E W) (D : Nat)

structure View (S W : Type) where
  frame : Frame S
  age : Nat
  answers : List (Result S W)

def observe (now : Nat) (t : Turn S W) : View S W :=
  ⟨t.frame, cap D (now - t.entered), t.answers⟩

def instruction (v : View S W) (e : E) : Option (View S W) := do
  let s := v.frame.current
  let d ← m.run s e
  let f := applyResult v.frame (m.reversible s e) d
  return ⟨f, if m.sameStage s f.current then v.age else 0, v.answers ++ [d]⟩

theorem single (t : Turn S W) (now : Nat) (e : E) :
    (step m t now e).map (observe D now) = instruction m (observe D now t) e := by
  cases h : m.run t.frame.current e
  · simp [step, instruction, observe, h]
  · simp [step, instruction, observe, h]
    split <;> simp_all [cap]

def Bounded := ∀ s d, m.delay s = some d → d ≤ D

theorem trigger (b : Bounded m D) (s : S) (age : Nat) :
    Timed.due m.delay s (cap D age) = Timed.due m.delay s age := by
  cases h : m.delay s with
  | none => simp [Timed.due,h]
  | some d => simp [Timed.due,h,strict (b _ _ h)]

def before (v : View S W) :=
  if Timed.due m.delay v.frame.current v.age then
    m.expiry.bind (instruction m v)
  else some v

def start (store : Store S W) (now : Nat) : View S W :=
  ⟨store.frame, cap D (now - store.entered), []⟩

theorem expiring (b : Bounded m D) (store : Store S W) (now : Nat) :
    (expire m store now).map (observe D now) = before m (start D store now) := by
  simp only [expire, before, start, trigger m D b]
  split
  · cases h : m.expiry with
    | none => rfl
    | some e => exact single m D ⟨store.frame,store.entered,[]⟩ now e
  · rfl

def second (i : Input E) (v : View S W) : Option (View S W) :=
  match i with
  | .wake => some v
  | .event e => if m.internal e then none else instruction m v e
  | .undo =>
    if m.canUndo then
      let d := match v.frame.stack with
        | [] => Result.reject "NothingToUndo"
        | s :: _ => Result.commit s []
      let f := Fox.undo v.frame
      some ⟨f,if m.sameStage v.frame.current f.current then v.age else 0,v.answers ++ [d]⟩
    else none

def boundedTurn (v : View S W) (i : Input E) :=
  (before m v).bind (second m i)

theorem simulation (b : Bounded m D) (store : Store S W) (now : Nat) (i : Input E) :
    (turn m store now i).map (observe D now) = boundedTurn m (start D store now) i := by
  unfold boundedTurn
  rw [← expiring m D b store now]
  unfold turn
  cases h : expire m store now with
  | none => rfl
  | some t =>
    cases i with
    | wake => rfl
    | event e =>
      cases h' : m.internal e
      · exact (by simpa [second,guard,h'] using single m D t now e)
      · simp [second,h',guard]
    | undo =>
      cases h' : m.canUndo
      · simp [second,h',guard]
      · simp [second,h',guard,observe]
        split <;> simp [cap] <;> rfl


private theorem step_time {t u : Turn S W} {now : Nat} {e : E}
    (ok : step m t now e = some u) (early : t.entered ≤ now) : u.entered ≤ now := by
  cases h : m.run t.frame.current e with
  | none => simp [step,h] at ok
  | some d =>
    simp [step,h] at ok
    subst u
    simp only
    split <;> omega

private theorem expire_time {store : Store S W} {now : Nat} {t : Turn S W}
    (ok : expire m store now = some t) (early : store.entered ≤ now) : t.entered ≤ now := by
  unfold expire at ok
  split at ok
  · obtain ⟨e,_,h⟩ := Option.bind_eq_some_iff.mp ok
    exact step_time m h early
  · exact (Option.some.inj ok) ▸ early

theorem turn_time {store : Store S W} {now : Nat} {i : Input E} {t : Turn S W}
    (ok : turn m store now i = some t) (early : store.entered ≤ now) : t.entered ≤ now := by
  unfold turn at ok
  obtain ⟨u,h,r⟩ := Option.bind_eq_some_iff.mp ok
  have bound := expire_time m h early
  cases i with
  | wake => exact (Option.some.inj r) ▸ bound
  | event e =>
    obtain ⟨_,_,p⟩ := Option.bind_eq_some_iff.mp r
    exact step_time m p bound
  | undo =>
    obtain ⟨_,_,p⟩ := Option.bind_eq_some_iff.mp r
    cases Option.some.inj p
    simp only
    split <;> omega

def remaining (v : View S W) := (m.delay v.frame.current).map (fun d => d + 1 - v.age)

theorem countdown_exact (b : Bounded m D) (t : Turn S W) (now : Nat) :
    remaining m (observe D now t) =
      (m.delay t.frame.current).map (fun d => d + 1 - (now - t.entered)) := by
  cases h : m.delay t.frame.current with
  | none => simp [remaining,observe,h]
  | some d => simp [remaining,observe,h,countdown (b _ _ h)]

/-- Ordinary turns with elapsed intervals. Save on success. A protocol of
    fresh ids and correct revisions is assumed outside this projection. -/
def concrete (store : Store S W) : List (Nat × Input E) → Option (List (View S W))
  | [] => some []
  | (dt, i) :: rest => do
    let now := store.clock + dt
    let t ← turn m store now i
    let next := save store (toString store.revision) now t
    let tail ← concrete next rest
    return observe D now t :: tail

def abstractRun (frame : Frame S) (age : Nat) :
    List (Nat × Input E) → Option (List (View S W))
  | [] => some []
  | (dt,i) :: rest => do
    let v ← boundedTurn m ⟨frame,cap D (age + dt),[]⟩ i
    let tail ← abstractRun v.frame v.age rest
    return v :: tail

theorem words (b : Bounded m D) (xs : List (Nat × Input E)) (store : Store S W)
    (early : store.entered ≤ store.clock) :
    abstractRun m D store.frame (cap D (store.clock - store.entered))
      (xs.map (fun x => (cap D x.1,x.2))) = concrete m D store xs := by
  induction xs generalizing store with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨dt,i⟩ := x
    have age : store.clock - store.entered + dt = store.clock + dt - store.entered := by omega
    have eq := simulation m D b store (store.clock + dt) i
    simp only [start] at eq
    simp only [List.map_cons,abstractRun,cap_add,age,← eq,concrete]
    cases h : turn m store (store.clock + dt) i with
    | none => rfl
    | some t =>
      have good := turn_time m h (by omega)
      have recEq := ih (save store (toString store.revision) (store.clock + dt) t) good
      simp only [save] at recEq
      simp [observe,save,recEq]

#print axioms simulation
#print axioms countdown_exact
#print axioms words
end RuntimeStudy
