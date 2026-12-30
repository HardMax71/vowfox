import Cslib.Foundations.Semantics.LTS.Simulation
import Fox.Migration.Reissue

/- An optional adapter. Only this experiment depends on CSLib and Mathlib.
   A label keeps the entire model observation and a proof-only copy of
   the decoded book. A caller never receives this trace. -/
namespace JournalSimulation
open Cslib Fox Fox.Journal Fox.Equivalence Fox.Portable Fox.Portable.Receipts

structure Observation where
  input : Post
  answer : Check Answer
  after : Book

abbrev Step (S : Type) := S → Post → Check Answer × S

def system (step : Step S) (decode : S → Book) : LTS S Observation where
  Tr s o t := step s o.input = (o.answer,t) ∧ decode t = o.after

-- Every input has a transition. A rejection or validation error is a
-- recorded answer, and later inputs can still be observed.
theorem total (step : Step S) (decode : S → Book) (s : S) (xs : List Post) :
    ∃ os t, List.map Observation.input os = xs ∧ (system step decode).MTr s os t := by
  induction xs generalizing s with
  | nil => exact ⟨[],s,rfl,.refl⟩
  | cons x xs ih =>
    obtain ⟨os,t,inputs,path⟩ := ih (step s x).2
    exact ⟨⟨x,(step s x).1,decode (step s x).2⟩ :: os,t,
      by simp [inputs],.stepL ⟨rfl,rfl⟩ path⟩

theorem read {step : Step S} {decode : S → Book} {s t : S} {os : List Observation}
    (path : (system step decode).MTr s os t) :
    turns step s (os.map Observation.input) = (os.map Observation.answer,t) := by
  induction path with
  | refl => rfl
  | stepL one _ ih => simp only [List.map_cons,turns,one.1,ih]

variable {m n : Program} {j l : Spec}

def Related (m : Program) (j l : Spec) (b : Book) (c : Checkpoint) :=
  Consistent m j b ∧ Aligned j b ∧ c.expand l = b

abbrev full (m : Program) (j : Spec) := system (attempt m j) id
abbrev compact (n : Program) (l : Spec) := system (resumeStep n l) (·.expand l)

theorem simulation (ok : Journals.check m n j l) :
    (full m j).IsSimulation (compact n l) (Related m j l) := by
  intro b c related o t step
  obtain ⟨valid,names,decoded⟩ := related
  obtain ⟨run,after⟩ := step
  have act : attempt m j = attempt n l := by
    unfold attempt
    rw [Journals.posted ok]
  have next := maintain valid names o.input
  rw [run] at next
  obtain ⟨consistentNext,alignedNext⟩ := next
  have kept := (Journals.expanded ok (checkpoint t)).trans (expand_checkpoint consistentNext alignedNext)
  rw [act] at run
  refine ⟨checkpoint t,⟨?_,kept.trans after⟩,consistentNext,alignedNext,kept⟩
  simp [resumeStep,decoded,run]

-- CSLib carries the one-step relation along a trace of arbitrary length.
-- Both projections use the actual deterministic Vowfox evaluator.
theorem transfer (ok : Journals.check m n j l) {b c} (start : Related m j l b c)
    (xs : List Post) :
    let a := turns (attempt m j) b xs
    let d := turns (resumeStep n l) c xs
    a.1 = d.1 ∧ Related m j l a.2 d.2 := by
  obtain ⟨os,t,inputs,left⟩ := total (attempt m j) id b xs
  obtain ⟨u,right,last⟩ := (simulation ok).sim_trace start os t left
  rw [← inputs]
  simp only [read left,read right]
  exact ⟨trivial,last⟩

-- Same statement and hypotheses as Journals.compacted. Neither route
-- requires the caller to retain a history as a witness.
theorem fromSimulation (ok : Journals.check m n j l) {book}
    (valid : Consistent m j book) (names : Aligned j book) (xs : List Post) :
    Journals.Preserved m n j l book xs := by
  have initial := (Journals.expanded ok _).trans (expand_checkpoint valid names)
  have result := transfer ok ⟨valid,names,initial⟩ xs
  exact ⟨result.1,result.2.2.2.symm⟩

-- A restored prefix supplies both invariants, even for an empty history.
theorem fromHistory {xs b} (ok : Journals.check m n j l)
    (prior : restore (accept m j) {} xs = .ok b) (future : List Post) :
    Journals.Preserved m n j l b future :=
  fromSimulation ok (consistent prior) (aligned prior) future

-- The source invariant is required only for repeated compaction. It
-- follows from any accepted prefix (consistent and aligned). Approval
-- and the round trip of the actual wire bytes are separate obligations.
open Fox.Migration Fox.Migration.Cohort Fox.Migration.Review

theorem afterBatch {K : Type} {r : Roster K} {name : K → String}
    {a b : Rows.Batch (Row SavedBook)} {old target : Edition}
    {p : CLI.DecisionPolicy}
    {checks : List (Evidence (fun _ : SavedBook => Journals.check m p.program j l = true))}
    {out : Live K (Row SavedBook)} {rows : Table Reissue.Snapshot}
    (approvedAll : Rows.install r name a b (proposal old target checks) = .installed out)
    (made : Reissue.batch p l target b = .ok rows)
    (valid : ∀ k, Consistent m j (out.records k).root.1 ∧ Aligned j (out.records k).root.1) :
    (rows.map Prod.fst).Perm (r.keys.map name) ∧
    ∀ k, ∃ saved, rows.lookup (name k) = some ⟨(out.records k).revision,saved⟩ ∧
      load p l (Reissue.scope target (name k)) saved = .ok (out.records k).root ∧
      ∀ xs, Journals.Preserved m p.program j l (out.records k).root.1 xs := by
  obtain ⟨perm,all⟩ := Reissue.complete approvedAll made
  refine ⟨perm,?_⟩
  intro k
  obtain ⟨saved,here,loaded,_⟩ := all k
  refine ⟨saved,here,loaded,?_⟩
  intro xs
  have ok := (approved approvedAll).2.2.2.2 k
  obtain ⟨good,names⟩ := valid k
  exact fromSimulation ok good names xs

-- No choice of relation can hide an actor change that revokes a
-- previously accepted correction. A single retry distinguishes the pair.
theorem revoked {b : Book} {c : Checkpoint} {id rev kind actor target amount}
    (recorded : b.accepted.lookup id = some (rev,.adjust kind actor target amount))
    (denied : Authorized l (.adjust kind actor target amount) = false)
    (valid : Consistent n l (c.expand l)) {R : Book → Checkpoint → Prop}
    (sim : (full m j).IsSimulation (compact n l) R) : ¬R b c := by
  intro related
  let x : Post := ⟨id,rev,.adjust kind actor target amount⟩
  let result := attempt m j b x
  obtain ⟨_,⟨reply,_⟩,_⟩ := sim related ⟨x,result.1,result.2⟩ result.2 ⟨rfl,rfl⟩
  exact Journals.lostRetry (a := m) (j := j) recorded denied valid (congrArg Prod.fst reply).symm

end JournalSimulation

#print axioms Cslib.LTS.IsSimulation.sim_trace
#print axioms Fox.Equivalence.Journals.compacted
#print axioms JournalSimulation.fromHistory
#print axioms JournalSimulation.fromSimulation
#print axioms JournalSimulation.afterBatch
#print axioms JournalSimulation.revoked
