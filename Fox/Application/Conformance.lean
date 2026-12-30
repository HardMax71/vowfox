import Fox.Application.Prepared

/- A source-level relation for stored decisions. The proof is shared by
   every verified Program. Input decoding and external delivery are separate. -/
namespace Fox.Conformance
open Fox.Runtime

abbrev Book := Store Record Record
abbrev Batch := Turn Record Record

/-- A source handler chooses the answer before normalization or indexing. -/
def Action (m : Program) (t : Batch) (now : Nat) (e : Record) (u : Batch) :=
  ∃ a, m.Answers t.frame.current e a ∧
    let remember := ((m.route t.frame.current.tag e.tag).toOption.map Route.reversible).getD false
    let next := applyResult t.frame remember a
    u = (⟨next, if t.frame.current.tag == next.current.tag then t.entered else now,
      t.answers ++ [a]⟩ : Batch)

/-- Equality belongs to the event. Only an age strictly beyond the
    deadline runs expiry first. Late service takes one expiry step. -/
def DueFirst (m : Program) (b : Book) (now : Nat) (u : Batch) :=
  let t : Batch := ⟨b.frame,b.entered,[]⟩
  if (m.timers.lookup b.frame.current.tag).any (· < now - b.entered) then
    Action m t now {tag := "after"} u
  else u = t

def Respond (m : Program) (t : Batch) (now : Nat) (input : Input Record) (u : Batch) :=
  match input with
  | .wake => u = t
  | .event e => e.tag ≠ "after" ∧ Action m t now e u
  | .undo =>
    m.annotations.any (·.kind == "undo") = true ∧
    let d : Answer := match t.frame.stack with
      | [] => .reject "NothingToUndo"
      | s :: _ => .commit s []
    let next := Fox.undo t.frame
    u = (⟨next, if t.frame.current.tag == next.current.tag then t.entered else now,
      t.answers ++ [d]⟩ : Batch)

def Allows (m : Program) (b : Book) (now : Nat) (input : Input Record) (u : Batch) :=
  ∃ t, DueFirst m b now t ∧ Respond m t now input u

def Records (m : Program) (b : Book) (c : Command Record) (ds : List Answer) (last : Book) :=
  c.id ∉ b.processed ∧ c.revision = b.processed.length ∧ b.clock ≤ c.now ∧
    ∃ t, Allows m b c.now c.input t ∧ t.answers = ds ∧
      last = ⟨t.frame,t.entered,c.now,c.id :: b.processed,b.outbox ++ ds.flatMap Result.work⟩

variable {m : Program}

theorem action_iff (ok : Correct m) (t : Batch) (now : Nat) (e : Record) (u : Batch) :
    step m.runtime t now e = some u ↔ Action m t now e u := by
  have exactStep (a : Answer) :
      m.runtime.run t.frame.current e = some a ↔ m.Answers t.frame.current e a := by
    rw [← decideStep_correct m ok]
    change (decideStep _ _ _).toOption = some _ ↔ _
    cases decideStep m t.frame.current e <;> simp [Except.toOption]
  simp only [step, Bind.bind, Option.bind_eq_some_iff, exactStep, Action]
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  exact ⟨fun h => (Option.some.inj h).symm,fun h => congrArg some h.symm⟩

theorem due_iff (ok : Correct m) (b : Book) (now : Nat) (u : Batch) :
    expire m.runtime b now = some u ↔ DueFirst m b now u := by
  unfold expire DueFirst
  change (if (m.timers.lookup b.frame.current.tag).any (· < now - b.entered) then
    (some ({tag := "after"} : Record)).bind _ else _) = _ ↔ _
  split
  · exact action_iff ok _ _ _ _
  · simp [eq_comm]

theorem turn_iff (ok : Correct m) (b : Book) (now : Nat) (input : Input Record) (u : Batch) :
    turn m.runtime b now input = some u ↔ Allows m b now input u := by
  simp only [turn, Bind.bind, Option.bind_eq_some_iff, due_iff ok, Allows]
  apply exists_congr
  intro t
  apply and_congr_right
  intro _
  cases input with
  | wake => simp [Respond,eq_comm]
  | event e =>
    by_cases h : e.tag = "after"
    · simp [Respond,Program.runtime,guard,h]
      intro eq; contradiction
    · have off : m.runtime.internal e = false := by simpa [Program.runtime] using h
      simpa [Respond,off,guard,h] using action_iff ok t now e u
  | undo =>
    cases enabled : m.annotations.any (·.kind == "undo") <;>
      simp [Respond,Program.runtime,guard,enabled]
    · intro eq; contradiction
    · cases t.frame.stack <;> split <;> simp_all <;> exact eq_comm

theorem post_iff (ok : Correct m) (b : Book) (c : Command Record) (ds : List Answer) (last : Book) :
    post (Prepared.machine m) b c.id c.revision c.now c.input = .ok (ds,last) ↔
      Records m b c ds last := by
  rw [Prepared.correct]
  constructor
  · intro h
    obtain ⟨fresh,rev,clock,_,_,_,t,done,eq,store⟩ := atomic h
    exact ⟨fresh,rev,clock,t,(turn_iff ok _ _ _ _).mp done,eq,by rw [← eq]; exact store⟩
  · rintro ⟨fresh,rev,clock,t,done,rfl,rfl⟩
    rw [post,ite_eq_right fresh,ite_eq_right (show ¬c.revision ≠ b.revision from fun n => n rev),ite_eq_right (Nat.not_lt.mpr clock),
      (turn_iff ok _ _ _ _).mpr done]
    rfl

/-- Explicit histories of source decisions, including the batches in order. -/
inductive Trace (m : Program) : Book → List (Command Record) → List (List Answer) → Book → Prop
  | nil (b) : Trace m b [] [] b
  | cons {b c a t cs rest last} :
      Records m b c a t → Trace m t cs rest last → Trace m b (c :: cs) (a :: rest) last

def execute (machine : Machine Record Record Record) (b : Book) :
    List (Command Record) → Except String (List (List Answer) × Book)
  | [] => .ok ([],b)
  | c :: cs => do
    let (a,t) ← post machine b c.id c.revision c.now c.input
    let (answers,last) ← execute machine t cs
    return (a :: answers,last)

theorem trace_iff (ok : Correct m) (b : Book) (cs : List (Command Record))
    (answers : List (List Answer)) (last : Book) :
    execute (Prepared.machine m) b cs = .ok (answers,last) ↔ Trace m b cs answers last := by
  constructor
  · induction cs generalizing b answers with
    | nil =>
      intro eq
      cases eq
      exact .nil _
    | cons c cs ih =>
      rw [execute]
      cases done : post (Prepared.machine m) b c.id c.revision c.now c.input with
      | error => intro h; contradiction
      | ok pair =>
        obtain ⟨a,t⟩ := pair
        simp only [Bind.bind, Except.bind]
        cases rest : execute (Prepared.machine m) t cs with
        | error => intro h; contradiction
        | ok pair =>
          obtain ⟨as,final⟩ := pair
          intro h
          cases h
          exact .cons ((post_iff ok _ _ _ _).mp done) (ih _ _ rest)
  · intro trace
    induction trace with
    | nil => rfl
    | cons h _ ih =>
      rw [execute,(post_iff ok _ _ _ _).mpr h]
      simp only [Bind.bind,Except.bind,ih]
      rfl

theorem certified (h : AllSatisfied (generateVCs m)) (b : Book) (cs : List (Command Record))
    (answers : List (List Answer)) (last : Book) :
    execute (Prepared.machine m) b cs = .ok (answers,last) ↔ Trace m b cs answers last :=
  trace_iff (verification_sound m h) _ _ _ _

end Fox.Conformance
