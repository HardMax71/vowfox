import Fox.Migration.Cohort
import Fox.Migration.Simulation
import Fox.Migration
import Fox.Application.Conformance

/- Strengthen the released per-record rename with a complete logical
   population. The forward and inverse layouts are supplied explicitly. -/
namespace Fox.Migration.Population
open Cohort

deriving instance DecidableEq for Journal.Book, Saved

def recoverable (f g : Layout) (s : Saved) :=
  ∀ r ∈ s.book.state :: s.undo, g.record (f.record r) = r

def checked (f g : Layout) (s : Saved) : Option Saved :=
  if ∀ r ∈ s.book.state :: s.undo, g.record (f.record r) = r then some (f.apply s)
  else none

def Preserved (f g : Layout) (s t : Saved) :=
  t = f.apply s ∧ g.apply t = s ∧
  t.book.accepted = s.book.accepted ∧ t.book.credits = s.book.credits ∧
  t.enteredAtMs = s.enteredAtMs ∧ t.pending = s.pending ∧ t.deliveries = s.deliveries

theorem checked_iff (f g : Layout) (s t : Saved) :
    checked f g s = some t ↔ t = f.apply s ∧ recoverable f g s := by
  unfold checked recoverable
  split
  · next ok =>
      constructor
      · intro same
        exact ⟨(Option.some.inj same).symm,ok⟩
      · rintro ⟨rfl,_⟩
        rfl
  · next bad => exact ⟨fun h => (nomatch h), fun h => False.elim (bad h.2)⟩

theorem preserved (f g : Layout) (s t : Saved) (ok : checked f g s = some t) :
    Preserved f g s t := by
  obtain ⟨rfl,inv⟩ := (checked_iff ..).mp ok
  exact ⟨rfl,Layout.restore f g s inv,rfl,rfl,rfl,rfl,rfl⟩

variable {K : Type}

def renameAll (before after : Edition) (f g : Layout)
    (check : K → Saved → Saved → Verdict)
    (joint : (K → Saved) → (K → Saved) → Verdict) : Proposal K Saved Saved :=
  { expected := before, target := after, convert := fun _ => checked f g
    localCheck := check, globalCheck := joint }

theorem population (keys : Roster K) (old : Live K Saved)
    (before after : Edition) (f g : Layout) (check joint) (out : Live K Saved)
    (ok : publish keys old (renameAll before after f g check joint) = .activated out) :
    out.edition = after ∧ joint old.records out.records = .pass ∧
      ∀ k, Preserved f g (old.records k) (out.records k) ∧
        check k (old.records k) (out.records k) = .pass := by
  obtain ⟨ed,_,_,_,rows,localOK,globalOK⟩ := (activated_iff ..).mp ok
  exact ⟨ed,globalOK,fun k => ⟨preserved _ _ _ _ (rows k),localOK k⟩⟩

theorem installed (keys : Roster K) (reviewed current : Live K Saved)
    (before after : Edition) (f g : Layout) (check joint) (out : Live K Saved)
    (ok : install keys reviewed current (renameAll before after f g check joint) = .activated out) :
    reviewed = current ∧ out.edition = after ∧ joint current.records out.records = .pass ∧
      ∀ k, Preserved f g (current.records k) (out.records k) ∧
        check k (current.records k) (out.records k) = .pass := by
  have pass := (install_iff ..).mp ok
  exact ⟨pass.1,population keys current before after f g check joint out
    ((activated_iff ..).mpr pass.2)⟩

theorem failed_inverse (keys : Roster K) (old : Live K Saved)
    (before after : Edition) (f g : Layout) (check joint)
    (k : K) (bad : ¬ recoverable f g (old.records k)) :
    publish keys old (renameAll before after f g check joint) = .retained old := by
  apply one_gap keys old _ k
  change checked f g (old.records k) = none
  exact ite_eq_right bad

-- Only the common projection is identified. The journal's accepted
-- receipts cannot be equated unconditionally with runtime.processed.
abbrev RuntimeBook := Fox.Runtime.Store Fox.Record Fox.Record
def Aligned (s : Saved) (b : RuntimeBook) :=
  b.frame.current = s.book.state ∧ b.frame.stack = s.undo ∧ b.entered = s.enteredAtMs

theorem aligned (f g : Layout) (s t : Saved) (b : RuntimeBook) (matchOld : Aligned s b)
    (ok : Preserved f g s t) : Aligned t (Simulation.store f.record b) := by
  obtain ⟨rfl,_⟩ := ok
  exact ⟨congrArg f.record matchOld.1,congrArg (List.map f.record) matchOld.2.1,matchOld.2.2⟩

/-- A whole-release representation change preserves each old continuation
    when the two machines satisfy the stated local simulation obligations.
    The roster and the authentic old snapshot are inputs to this theorem. -/
theorem continuations (keys : Roster K) (old : Live K Saved)
    (before after : Edition) (f g : Layout) (check joint) (out : Live K Saved)
    (ok : publish keys old (renameAll before after f g check joint) = .activated out)
    {m n : Runtime.Machine Record Record Record}
    (laws : Simulation.Agrees m n f.record id) (k : K) (b : RuntimeBook)
    (prior : Aligned (old.records k) b) :
    Aligned (out.records k) (Simulation.store f.record b) ∧
    ∀ cs, Runtime.replay n (Simulation.store f.record b) cs =
      (Runtime.replay m b cs).map (fun p => (Simulation.store f.record p.1,p.2)) := by
  obtain ⟨_,_,all⟩ := population keys old before after f g check joint out ok
  refine ⟨aligned f g _ _ b prior (all k).1,fun cs => ?_⟩
  have same (c : Runtime.Command Record) : Simulation.command id c = c := by
    cases c with
    | mk _ _ _ i => cases i <;> rfl
  have fixed : Simulation.command (id : Record → Record) = id := funext same
  simpa only [fixed,List.map_id] using Simulation.all_commands laws b cs

/-- Preserve each answer, including refusal reasons, in addition to the
    grouped work observable through Runtime.replay. -/
theorem answers {m n : Runtime.Machine Record Record Record} (f : Layout)
    (laws : Simulation.Agrees m n f.record id) (b : RuntimeBook) (cs : List (Runtime.Command Record)) :
    Conformance.execute n (Simulation.store f.record b) cs =
      (Conformance.execute m b cs).map (fun p =>
        (p.1.map (List.map (Simulation.answer f.record)),Simulation.store f.record p.2)) := by
  induction cs generalizing b with
  | nil => rfl
  | cons c cs ih =>
    have fixed : Simulation.input id c.input = c.input := by cases c.input <;> rfl
    have step := Simulation.stored_command laws b c.id c.revision c.now c.input
    rw [fixed] at step
    rw [Conformance.execute,Conformance.execute,step]
    cases Runtime.post m b c.id c.revision c.now c.input with
    | error => rfl
    | ok pair =>
      obtain ⟨ds,t⟩ := pair
      simp only [Except.map,Bind.bind,Except.bind,ih]
      cases Conformance.execute m t cs with
      | error => rfl
      | ok pair => cases pair; rfl

end Fox.Migration.Population
