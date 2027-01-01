import Fox.Migration.Rows
import Fox.Equivalence.Invariant
import Fox.Equivalence.Overdue
import Fox.Equivalence.Timed
import Fox.Equivalence.Journals
import Fox.Migration.Entitlement
import Fox.Equivalence.Linked
import Fox.Equivalence.Composition

namespace Fox.Migration.Review
open Cohort Fox.Equivalence

structure Row (S : Type) where
  revision : Nat
  wire : String
  root : S
  deriving DecidableEq

variable {S I K : Type} [DecidableEq S]

def Closed (g : Graph S I) (s : S) := ∃ states, (g.rooted s).check states = true

structure Evidence (P : S → Prop) where
  root : S
  ok : P root

-- A linked root contains the entire population, including its shared limits.
def proposal (old target : Edition) {P : S → Prop} (checks : List (Evidence P)) :
    Proposal K (Row S) (Row S) where
  expected := old
  target := target
  convert _ s := some s
  localCheck _ s _ := if s.root ∈ checks.map Evidence.root then .pass else .unknown
  globalCheck _ _ := .pass

theorem approved {r : Roster K} {name : K → String}
    {a b : Rows.Batch (Row S)} {old target : Edition} {P : S → Prop}
    {checks : List (Evidence P)} {out : Live K (Row S)}
    (h : Rows.install r name a b (proposal old target checks) = .installed out) :
    Rows.Matches r name a {out with edition := old} ∧
    Rows.Matches r name b {out with edition := old} ∧ out.edition = target ∧
    old.number < target.number ∧
    ∀ k, P (out.records k).root := by
  obtain ⟨s,ha,hb,ed,expect,_,later,ident,passed,_⟩ := (Rows.installed_iff ..).mp h
  have eq : s = {out with edition := old} := by
    cases s
    simp only [Live.mk.injEq]
    exact ⟨expect,funext fun k => Option.some.inj (ident k)⟩
  refine ⟨eq ▸ ha,eq ▸ hb,ed,?_,?_⟩
  · rw [← show s.edition = old from expect]
    exact later
  intro k
  have mem : (out.records k).root ∈ checks.map Evidence.root := by
    have ok := passed k
    simp [proposal] at ok
    rw [← show s.records k = out.records k from Option.some.inj (ident k)]
    exact List.mem_map.mpr ok
  obtain ⟨e,_,he⟩ := List.mem_map.mp mem
  rw [← he]
  exact e.ok

theorem ordinary {r : Roster K} {name : K → String}
    {a b : Rows.Batch (Row Ordinary.State)} {old target : Edition}
    {m n : Ordinary.Model} {es : List Ordinary.Event}
    {checks : List (Evidence (Closed (Ordinary.graph m n es)))} {out : Live K (Row Ordinary.State)}
    (h : Rows.install r name a b (proposal old target checks) = .installed out)
    (k : K) (xs : List (Nat × {e // e ∈ es})) :
    run (Ordinary.onEvents m es) (out.records k).root xs =
      run (Ordinary.onEvents n es) (out.records k).root xs := by
  obtain ⟨_,closed⟩ := (approved h).2.2.2.2 k
  exact Ordinary.soundFrom closed xs

theorem entitlements {r : Roster K} {name : K → String}
    {a b : Rows.Batch (Row Ordinary.State)} {old target : Edition}
    {rules : Entitlement.Rules} {m n : Ordinary.Model} {es : List Ordinary.Event}
    {checks : List (Evidence (fun s : Ordinary.State =>
      ∃ mode, Closed (Entitlement.graph rules m n es mode) (s,[])))}
    {out : Live K (Row Ordinary.State)}
    (h : Rows.install r name a b (proposal old target checks) = .installed out)
    (k : K) (xs : List (Nat × {e // e ∈ es})) :
    ∃ l v t, run (Ordinary.onEvents m es) (out.records k).root xs = some (l,t) ∧
      run (Ordinary.onEvents n es) (out.records k).root xs = some (v,t) ∧
      Entitlement.Honours rules l v ∧
      m.delay t.current = n.delay t.current := by
  obtain ⟨_,_,closed⟩ := (approved h).2.2.2.2 k
  exact Entitlement.soundFrom closed xs

theorem linked {r : Roster K} {name : K → String}
    {a b : Rows.Batch (Row Flow.Population)} {old target : Edition}
    {m n : Flow.Model} {size es}
    {checks : List (Evidence (Closed (Linked.graph m n size es)))} {out : Live K (Row Flow.Population)}
    (h : Rows.install r name a b (proposal old target checks) = .installed out)
    (k : K) (xs : List Portable.Linked.Input) :
    run (Linked.onMoves m n es m) (out.records k).root xs =
      run (Linked.onMoves m n es n) (out.records k).root xs := by
  obtain ⟨_,closed⟩ := (approved h).2.2.2.2 k
  exact Linked.soundFrom closed xs

theorem symbolic {r : Roster K} {name : K → String}
    {a b : Rows.Batch (Row Ordinary.State)} {old target : Edition}
    {m n : Program}
    {checks : List (Evidence (fun _ : Ordinary.State => Symbolic.check m n = true))}
    {out : Live K (Row Ordinary.State)}
    (h : Rows.install r name a b (proposal old target checks) = .installed out)
    (k : K) (xs : List (Nat × Ordinary.Event)) :
    run (Ordinary.call (Prepared.machine m)) (out.records k).root xs =
      run (Ordinary.call (Prepared.machine n)) (out.records k).root xs := by
  rw [Symbolic.prepared ((approved h).2.2.2.2 k)]

-- A finite input alphabet can still generate an unbounded undo stack.
-- Different roots may therefore need different continuation proofs.
def Covered (m n : Program) (es : List Ordinary.Event) (s : Ordinary.State) :=
  Closed (Ordinary.graph (Prepared.machine m) (Prepared.machine n) es) s ∨ Invariant.Verified m n s

theorem covered {r : Roster K} {name : K → String}
    {a b : Rows.Batch (Row Ordinary.State)} {old target : Edition}
    {m n : Program} {es : List Ordinary.Event}
    {checks : List (Evidence (Covered m n es))} {out : Live K (Row Ordinary.State)}
    (h : Rows.install r name a b (proposal old target checks) = .installed out)
    (k : K) (xs : List (Nat × {e // e ∈ es})) :
    run (Ordinary.onEvents (Prepared.machine m) es) (out.records k).root xs =
      run (Ordinary.onEvents (Prepared.machine n) es) (out.records k).root xs := by
  rcases (approved h).2.2.2.2 k with ⟨_,closed⟩ | ⟨_,ok⟩
  · exact Ordinary.soundFrom closed xs
  · let narrow := fun x : Nat × {e // e ∈ es} => (x.1,x.2.val)
    exact (run_map _ narrow _ _).trans ((Invariant.sound ok _).trans (run_map _ narrow _ _).symm)

theorem inductiveReview {r : Roster K} {name : K → String}
    {a b : Rows.Batch (Row Ordinary.State)} {old target : Edition}
    {m n : Program} {checks : List (Evidence (Invariant.Verified m n))}
    {out : Live K (Row Ordinary.State)}
    (h : Rows.install r name a b (proposal old target checks) = .installed out)
    (k : K) (xs : List (Nat × Ordinary.Event)) :
    run (Ordinary.call (Prepared.machine m)) (out.records k).root xs =
      run (Ordinary.call (Prepared.machine n)) (out.records k).root xs := by
  obtain ⟨_,ok⟩ := (approved h).2.2.2.2 k
  exact Invariant.sound ok xs

theorem elapsed {r : Roster K} {name : K → String}
    {a b : Rows.Batch (Row Overdue.Saved)} {old target : Edition}
    {m n : Ordinary.Model} {es : List Ordinary.Event}
    {checks : List (Evidence (Overdue.Covered m n es))} {out : Live K (Row Overdue.Saved)}
    (h : Rows.install r name a b (proposal old target checks) = .installed out)
    (k : K) (xs : List (Nat × {e // e ∈ es})) :
    Overdue.wakeIn m (out.records k).root = Overdue.wakeIn n (out.records k).root ∧
    run (Overdue.step m es) (out.records k).root xs =
      run (Overdue.step n es) (out.records k).root xs :=
  let covered := (approved h).2.2.2.2 k
  ⟨Overdue.remaining covered,Overdue.soundFrom covered xs⟩

theorem timed {r : Roster K} {name : K → String}
    {a b : Rows.Batch (Row Flow.Population)} {old target : Edition}
    {m n : Flow.Model} {checks : List (Evidence (fun _ : Flow.Population => Timed.check m n = true))}
    {out : Live K (Row Flow.Population)}
    (h : Rows.install r name a b (proposal old target checks) = .installed out)
    (k : K) (xs : List Portable.Linked.Input) :
    Portable.Linked.turns (Portable.Linked.attempt m) (out.records k).root xs =
      Portable.Linked.turns (Portable.Linked.attempt n) (out.records k).root xs :=
  Timed.sound ((approved h).2.2.2.2 k) _ xs

def Substitution (m n : Flow.Model) (p : Flow.Population) : Prop :=
  ∃ P, Composition.Stable m n P ∧ Composition.covered P p = true

theorem substitution {r : Roster K} {name : K → String}
    {a b : Rows.Batch (Row Flow.Population)} {old target : Edition}
    {m n : Flow.Model} {checks : List (Evidence (Substitution m n))}
    {out : Live K (Row Flow.Population)}
    (h : Rows.install r name a b (proposal old target checks) = .installed out)
    (k : K) (xs : List Portable.Linked.Input) :
    Portable.Linked.turns (Portable.Linked.attempt m) (out.records k).root xs =
      Portable.Linked.turns (Portable.Linked.attempt n) (out.records k).root xs := by
  obtain ⟨_,ok,covered⟩ := (approved h).2.2.2.2 k
  exact ok.sound covered xs

abbrev SavedBook := Journal.Book × Recorded.Keys

variable [DecidableEq Journal.Book]

theorem journal {r : Roster K} {name : K → String}
    {a b : Rows.Batch (Row SavedBook)} {old target : Edition}
    {m n : Program} {j l : Journal.Spec}
    {checks : List (Evidence (fun _ : SavedBook => Journals.check m n j l = true))}
    {out : Live K (Row SavedBook)}
    (h : Rows.install r name a b (proposal old target checks) = .installed out)
    (k : K) (xs : List Portable.Receipts.Post) :
    Portable.Receipts.turns (Portable.Receipts.attempt m j) (out.records k).root.1 xs =
      Portable.Receipts.turns (Portable.Receipts.attempt n l) (out.records k).root.1 xs :=
  Journals.sound ((approved h).2.2.2.2 k) _ xs

-- The candidate checkpoint must recover the very book used in review,
-- including the original actor of each accepted edit and the key dictionary.
theorem journalReload {r : Roster K} {name : K → String}
    {a b : Rows.Batch (Row SavedBook)} {old target : Edition}
    {m : Program} {n : CLI.DecisionPolicy} {j l : Journal.Spec}
    {checks : List (Evidence (fun _ : SavedBook => Journals.check m n.program j l = true))}
    {out : Live K (Row SavedBook)} {scope cp}
    (h : Rows.install r name a b (proposal old target checks) = .installed out)
    (k : K) (made : Portable.Receipts.save n l scope (out.records k).root.1
      (out.records k).root.2 = .ok cp) (xs : List Portable.Receipts.Post) :
    ∃ value : SavedBook, Portable.Receipts.load n l scope cp = .ok value ∧
      value.2 = (out.records k).root.2 ∧
      Portable.Receipts.turns (Portable.Receipts.attempt m j) (out.records k).root.1 xs =
        Portable.Receipts.turns (Portable.Receipts.attempt n.program l) value.1 xs :=
  ⟨_,Portable.Receipts.load_save made,rfl,journal h k xs⟩

end Fox.Migration.Review
