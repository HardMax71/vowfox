import Fox.Migration.Rows
import Fox.Equivalence.Ordinary
import Fox.Equivalence.Linked

namespace Fox.Migration.Review
open Cohort Fox.Equivalence

structure Row (S : Type) where
  revision : Nat
  wire : String
  root : S
  deriving DecidableEq

variable {S I K : Type} [DecidableEq S]

structure Evidence (g : Graph S I) where
  root : S
  states : List S
  ok : (g.rooted root).check states = true

-- A linked root contains the entire population, including its shared limits.
def proposal (old target : Edition) {g : Graph S I} (checks : List (Evidence g)) :
    Proposal K (Row S) (Row S) where
  expected := old
  target := target
  convert _ s := some s
  localCheck _ s _ := if s.root ∈ checks.map Evidence.root then .pass else .unknown
  globalCheck _ _ := .pass

theorem approved {r : Roster K} {name : K → String}
    {a b : Rows.Batch (Row S)} {old target : Edition} {g : Graph S I}
    {checks : List (Evidence g)} {out : Live K (Row S)}
    (h : Rows.install r name a b (proposal old target checks) = .installed out) :
    Rows.Matches r name a {out with edition := old} ∧
    Rows.Matches r name b {out with edition := old} ∧ out.edition = target ∧
    old.number < target.number ∧
    ∀ k, ∃ states, (g.rooted (out.records k).root).check states = true := by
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
  exact ⟨_,e.ok⟩

theorem ordinary {r : Roster K} {name : K → String}
    {a b : Rows.Batch (Row Ordinary.State)} {old target : Edition}
    {m n : Ordinary.Model} {es : List Ordinary.Event}
    {checks : List (Evidence (Ordinary.graph m n es))} {out : Live K (Row Ordinary.State)}
    (h : Rows.install r name a b (proposal old target checks) = .installed out)
    (k : K) (xs : List (Nat × {e // e ∈ es})) :
    run (Ordinary.onEvents m es) (out.records k).root xs =
      run (Ordinary.onEvents n es) (out.records k).root xs := by
  obtain ⟨_,closed⟩ := (approved h).2.2.2.2 k
  exact Ordinary.soundFrom closed xs

theorem linked {r : Roster K} {name : K → String}
    {a b : Rows.Batch (Row Flow.Population)} {old target : Edition}
    {m n : Flow.Model} {size es}
    {checks : List (Evidence (Linked.graph m n size es))} {out : Live K (Row Flow.Population)}
    (h : Rows.install r name a b (proposal old target checks) = .installed out)
    (k : K) (xs : List Portable.Linked.Input) :
    run (Linked.onMoves m n es m) (out.records k).root xs =
      run (Linked.onMoves m n es n) (out.records k).root xs := by
  obtain ⟨_,closed⟩ := (approved h).2.2.2.2 k
  exact Linked.soundFrom closed xs

end Fox.Migration.Review
