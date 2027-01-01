import Fox.Migration.Review
import Fox.Equivalence.AfterWake
import Fox.Equivalence.Followup

namespace Fox.Migration.Review
open Cohort Fox.Equivalence Fox.Portable.Linked

-- Checkpoint replacement preserves the entire ordered population, even
-- for a case which cannot act until a different case drains its lock.
theorem pendingReload {K : Type} {r : Roster K} {name : K → String}
    {a b : Rows.Batch (Row Flow.Population)} {old target : PolicyRef}
    {m : Flow.Model} {n : Policy} {size}
    {checks : List (Evidence (Closed (Pending.graph m n.model size)))}
    {out : Live K (Row Flow.Population)} {owner saved}
    (approvedAll : Rows.install r name a b (proposal old target checks) = .installed out)
    (k : K) (made : save n owner (out.records k).root = .ok saved)
    (xs : List Input) :
    load n owner saved = .ok (out.records k).root ∧
    let l := turns (attempt m) (out.records k).root xs
    let r := turns (attempt n.model) (out.records k).root xs
    l = r ∧ Pending.readings m l.2 = Pending.readings n.model r.2 ∧
      Pending.pending m l.2 = Pending.pending n.model r.2 := by
  obtain ⟨_,closed⟩ := (approved approvedAll).2.2.2 k
  exact ⟨load_save made,Pending.soundFrom closed xs⟩

-- A drained lock may leave further fixed offers available.
theorem afterWakeReload {K : Type} {r : Roster K} {name : K → String}
    {a b : Rows.Batch (Row Flow.Population)} {old target : PolicyRef}
    {m : Flow.Model} {n : Policy} {size}
    {checks : List (Evidence (Closed (AfterWake.graph m n.model size)))}
    {out : Live K (Row Flow.Population)} {owner saved}
    (approvedAll : Rows.install r name a b (proposal old target checks) = .installed out)
    (k : K) (made : save n owner (out.records k).root = .ok saved)
    (xs : List Input) :
    load n owner saved = .ok (out.records k).root ∧
    let l := turns (attempt m) (out.records k).root xs
    let r := turns (attempt n.model) (out.records k).root xs
    l = r ∧ Pending.readings m l.2 = Pending.readings n.model r.2 ∧
      Pending.pending m l.2 = Pending.pending n.model r.2 := by
  obtain ⟨_,closed⟩ := (approved approvedAll).2.2.2 k
  exact ⟨load_save made,AfterWake.soundFrom closed xs⟩

-- A follow-up timer can remain active after the original lock clears.
-- Save the same concrete ages even when the proof uses stripped controls.
theorem followupReload {K : Type} {r : Roster K} {name : K → String}
    {a b : Rows.Batch (Row Flow.Population)} {old target : PolicyRef}
    {m : Flow.Model} {n : Policy} {size}
    {checks : List (Evidence (Followup.Covered m n.model size))}
    {out : Live K (Row Flow.Population)} {owner saved}
    (approvedAll : Rows.install r name a b (proposal old target checks) = .installed out)
    (k : K) (made : save n owner (out.records k).root = .ok saved)
    (xs : List Input) :
    load n owner saved = .ok (out.records k).root ∧
    let l := turns (attempt m) (out.records k).root xs
    let r := turns (attempt n.model) (out.records k).root xs
    l = r ∧ Pending.readings m l.2 = Pending.readings n.model r.2 ∧
      Pending.pending m l.2 = Pending.pending n.model r.2 := by
  obtain ⟨_,closed⟩ := (approved approvedAll).2.2.2 k
  exact ⟨load_save made,Followup.soundFrom closed xs⟩

end Fox.Migration.Review
