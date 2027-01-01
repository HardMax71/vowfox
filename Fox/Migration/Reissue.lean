import Fox.Migration.Review
import Fox.Migration.Population

-- The public type of Reissue.complete mentions this name through Rows.install.
-- Reuse the saved-book comparison without registering another global instance.
local instance Fox.Equivalence.Bound.instDecidableEqBook : DecidableEq Fox.Journal.Book :=
  Fox.Migration.Population.instDecidableEqBook

/- The roster gate checks saved books. The caller receives checkpoints.
   Tie the entire ordered replacement to the records approved by that gate. -/
namespace Fox.Migration.Reissue
open Cohort Fox.Migration.Review Fox.Equivalence Portable.Receipts

def scope (target : PolicyRef) (id : String) : Scope :=
  ⟨id,target.snapshot⟩

-- A failure returns just the error, including when a prefix succeeded.
def traverse (f : String → α → Check β) (rows : Table α) : Check (Table β) :=
  rows.mapM fun (id,row) => do return (id,← f id row)

theorem traversed {f : String → α → Check β} {rows : Table α} {out : Table β}
    (made : traverse f rows = .ok out) :
    out.map Prod.fst = rows.map Prod.fst ∧
    ∀ id row, rows.lookup id = some row →
      ∃ item, out.lookup id = some item ∧ f id row = .ok item := by
  induction rows generalizing out with
  | nil =>
    cases made
    simp
  | cons pair rows ih =>
    obtain ⟨key,value⟩ := pair
    unfold traverse at made
    rw [List.mapM_cons] at made
    rw [← traverse] at made
    cases head : f key value <;> cases tail : traverse f rows <;>
      rw [tail] at made <;> simp [head,Bind.bind,Except.bind,Pure.pure,Except.pure] at made
    subst out
    obtain ⟨keys,get⟩ := ih tail
    refine ⟨by simp [keys],?_⟩
    intro id row found
    by_cases same : id = key
    · subst id
      simp at found
      subst row
      simp [head]
    · have diff : (id == key) = false := by simp [same]
      simpa [List.lookup_cons,diff] using
        get id row (by simpa [List.lookup_cons,diff] using found)

def batch (p : CLI.DecisionPolicy) (j : Journal.Spec) (target : PolicyRef)
    (current : Rows.Batch (Row SavedBook)) :=
  traverse (fun id row => save p j (scope target id) row.root.1 row.root.2) current.rows

theorem blocked {p j target current id row why}
    (present : current.rows.lookup id = some row)
    (bad : save p j (scope target id) row.root.1 row.root.2 = .error why) :
    ∃ reason, batch p j target current = .error reason := by
  cases h : batch p j target current with
  | error msg => exact ⟨msg,rfl⟩
  | ok rows =>
    obtain ⟨_,_,saved⟩ := (traversed h).2 id row present
    rw [bad] at saved
    contradiction

theorem complete {K : Type} {r : Roster K} {name : K → String}
    {a b : Rows.Batch (Row SavedBook)} {old target : PolicyRef}
    {m : Program} {n : CLI.DecisionPolicy} {j l : Journal.Spec}
    {checks : List (Evidence (fun _ : SavedBook => Journals.check m n.program j l = true))}
    {out : Live K (Row SavedBook)} {rows : Table Lean.Json}
    (approvedAll : Rows.install r name a b (proposal old target checks) = .installed out)
    (made : batch n l target b = .ok rows) :
    (rows.map Prod.fst).Perm (r.keys.map name) ∧
    ∀ k, ∃ saved, rows.lookup (name k) = some saved ∧
      load n l (scope target (name k)) saved = .ok (out.records k).root ∧
      (∀ xs, turns (attempt m j) (out.records k).root.1 xs =
        turns (attempt n.program l) (out.records k).root.1 xs) ∧
      (Journal.Consistent m j (out.records k).root.1 → Aligned j (out.records k).root.1 →
        ∀ xs, Journals.Preserved m n.program j l (out.records k).root.1 xs) := by
  have matched := (approved approvedAll).2.1
  obtain ⟨keys,get⟩ := traversed made
  refine ⟨keys ▸ matched.2.1,?_⟩
  intro k
  obtain ⟨saved,here,ok⟩ := get _ _ (matched.2.2.2 k)
  exact ⟨saved,here,load_save ok,journal approvedAll k,
    Journals.compacted ((approved approvedAll).2.2.2 k)⟩

end Fox.Migration.Reissue
