import Fox.Extension.Journal

namespace Fox.Flow

structure Role where
  program : Program
  origins : Table String
  finish : List String
  journal : Option Journal.Spec := none
  deriving Inhabited, Repr

structure Slot where
  state : Record := {tag := "fresh"}
  age : Nat := 0
  stack : List Record := []
  credits : List Int := []
  deriving BEq, Inhabited, DecidableEq, Repr

structure Edit where
  role : String
  kind : String
  amount : Option Nat := none
  deriving Repr, DecidableEq, BEq

-- Flow inlets describe fresh authorized commands. Receipt positions
-- count live credits from newest to oldest in the current revision.
def Edit.count (e : Edit) (j : Journal.Spec) (s : Slot) : Nat :=
  if !j.duty.pending.contains s.state.tag then 0 else
  let targets := if e.kind == "amend" then 1 else s.credits.length
  let amounts := if e.kind == "reverse" || e.amount.isSome then 1 else j.high
  targets * amounts

def Edit.inputs (e : Edit) (r : Role) (s : Slot) : List Record := Id.run do
  if e.kind == "undo" then return if s.stack.isEmpty then [] else [⟨"undo",[]⟩]
  let some j := r.journal | return []
  if e.count j s == 0 then return []
  let targets := if e.kind == "amend" then [0] else (List.range s.credits.length).map (·+1)
  let amounts := if e.kind == "reverse" then [0] else
    match e.amount with
    | some n => [n]
    | none => (List.range j.high).map (·+1)
  return targets.flatMap fun (i : Nat) => amounts.map fun (n : Nat) =>
    ⟨e.kind,[("receipt",.num i),("amount",.num n)]⟩

namespace Slot

def frame (s : Slot) : Frame Record := ⟨s.state,s.stack⟩

private def save (s : Slot) (f : Frame Record) : Slot :=
  {s with
    state := f.current, stack := f.stack,
    age := if f.current.tag == s.state.tag then s.age else 0}

def restore (s : Slot) : Slot := s.save (Fox.undo s.frame)

theorem restore_frame (s : Slot) : s.restore.frame = Fox.undo s.frame := rfl

-- At a fixed revision a fresh command can observe the current record
-- and credits. Previously used IDs are checked by the dispatching host.
def book (s : Slot) : Journal.Book :=
  {state := s.state, credits := (s.credits.zipIdx 1).map fun (v,i) => (toString i,v)}

def journalPost (s : Slot) (m : Program) (j : Journal.Spec) (cmd : Journal.Command) :=
  Journal.submit m j s.book "next" 0 cmd

-- A fresh submission at the current revision has the same business
-- result for every accepted command log with these credits.
theorem journal_fresh (s : Slot) (m : Program) (j : Journal.Spec) (cmd : Journal.Command)
    (log : Table (Nat × Journal.Command)) (fresh : log.lookup "next" = none) :
    let view := fun x : Answer × Journal.Book => (x.1,x.2.state,x.2.credits)
    (Journal.submit m j {s.book with accepted := log} "next" log.length cmd).map view =
      (s.journalPost m j cmd).map view := by
  have same : Journal.execute m j {s.book with accepted := log} "next" cmd =
      Journal.execute m j s.book "next" cmd := by cases cmd <;> rfl
  simp only [journalPost,Journal.submit,fresh,same]
  simp only [book,List.lookup_nil,List.length_nil,ne_eq,not_true_eq_false,↓reduceIte]
  (repeat' split) <;> rfl

theorem journal_balanced {s m j cmd t ws next}
    (ok : journalPost s m j cmd = .ok (.commit t ws,next)) :
    Journal.Balanced j t next.credits ∧ (m.inv t.tag).holds (t.assignment "state") := by
  have prior : Journal.Consistent m j s.book := ⟨.nil,rfl,by simp [book],by simp [book]⟩
  obtain ⟨consistent,eq,accepted⟩ := Journal.submit_sound prior ok
  have checked := consistent.accounting (by rw [accepted]; simp)
  exact eq ▸ checked.symm

private def command (j : Journal.Spec) (e : Record) : Journal.Command :=
  match j.roles.lookup e.tag with
  | none => .ordinary e
  | some actor =>
    let i := ((e.fields.lookup "receipt").get!.val []).toNat
    let amount := ((e.fields.lookup "amount").get!.val []).toNat
    .adjust e.tag actor (if i == 0 then "" else toString i) amount

-- Emit work only on a forward commit. The whole returned slot is
-- discarded if a later link or capacity check blocks the batch.
def turn (s : Slot) (r : Role) (trackUndo : Bool) (e : Record) :
    Check (Result Slot Record) := do
  if e.tag == "undo" then
    if !trackUndo || s.stack.isEmpty then return .reject "NothingToUndo"
    return .commit s.restore []
  if let some j := r.journal then
    let (answer,b) ← s.journalPost r.program j (command j e)
    match answer with
    | .reject reason => return .reject reason
    | .commit t ws =>
      let live := (b.credits.map Prod.snd).filter (· > 0)
      return .commit {state := t, credits := live} ws
  match ← decideStep r.program s.state e with
  | .reject reason => return .reject reason
  | .commit t ws =>
    let reversible := trackUndo && (r.program.route s.state.tag e.tag).toOption.any (·.reversible)
    let f := applyResult s.frame reversible (.commit t ws)
    return .commit (s.save f) ws

end Slot
end Fox.Flow
