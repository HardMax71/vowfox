import Fox.Equivalence.Locality
import Fox.Equivalence.Linked

namespace Fox.Equivalence.Composition
open Flow Portable.Linked

variable {m : Flow.Model} {p t : Population} {x y : Input} {o : Portable.Linked.Observation}

-- A different case can change capacity but cannot change the cascade,
-- its ordered work or the selected child's final records.
private theorem after_other {i} (h : plain m) (ne : x.index ≠ i)
    (call : attempt m p x = (.ok o,t)) (commit : o.committed) (c : Case) (u : Population) :
    attempt m (p.set! i c) x = (.ok o,u) ↔ u = t.set! i c ∧ allowed m u := by
  obtain ⟨bound,offered,z,proposal,reply,rfl,_⟩ := (committed_iff h).mp ⟨call,commit⟩
  have other : (p.set! i c)[x.index]! = p[x.index]! := by
    rw [Zone.Independent.set_get _ bound,ite_eq_right ne.symm]
  refine (and_iff_left commit).symm.trans ?_
  rw [committed_iff h,other,proposal]
  simp only [Array.set!_eq_setIfInBounds,Array.size_setIfInBounds,bound,offered,true_and,
    Except.ok.injEq,Option.some.injEq,exists_eq_left',reply,eq_self,Array.setIfInBounds_comm _ _ ne]

-- When two inputs share a case or the scheduler can intervene, run
-- both continuations and compare observations against the original calls.
private def replayBoth (m : Flow.Model) (x y : Input) (l r : Portable.Linked.Observation)
    (s t : Population) :=
  match attempt m s y, attempt m t x with
  | (.ok r',u), (.ok l',v) => decide (r' = r ∧ l' = l ∧ u = v)
  | _,_ => false

private theorem replay_iff {l r s} :
    replayBoth m x y l r s t ↔
      ∃ u, attempt m s y = (.ok r,u) ∧ attempt m t x = (.ok l,u) := by
  unfold replayBoth
  generalize attempt m s y = first
  generalize attempt m t x = second
  obtain ⟨_|_,_⟩ := first <;> obtain ⟨_|_,_⟩ := second <;> simp
  grind

-- For separate untimed cases with fixed offers, one check of the
-- combined resource load suffices. No cascade needs a second execution.
def together (m : Flow.Model) (p : Population) (x y : Input) : Bool :=
  match attempt m p x, attempt m p y with
  | (.ok l,s), (.ok r,t) => l.committed && r.committed &&
    if plain m ∧ x.index ≠ y.index then allowed m (s.set! y.index r.records)
    else replayBoth m x y l r s t
  | _,_ => false

-- Match the reply to its caller. The two concatenations of work need
-- not have the same order across different callers.
def Independent (m : Flow.Model) (p : Population) (x y : Input) : Prop :=
  ∃ (l r : Portable.Linked.Observation) (s t u : Population), l.committed ∧ r.committed ∧
    attempt m p x = (.ok l,s) ∧ attempt m p y = (.ok r,t) ∧
    attempt m s y = (.ok r,u) ∧ attempt m t x = (.ok l,u)

theorem together_iff : together m p x y ↔ Independent m p x y := by
  unfold together Independent
  generalize left : attempt m p x = first
  generalize right : attempt m p y = second
  obtain ⟨_|l,s⟩ := first
  · simp
  obtain ⟨_|r,t⟩ := second
  · simp
  simp only [Prod.mk.injEq,Except.ok.injEq,Bool.and_eq_true]
  suffices (l.committed → r.committed →
      ((if plain m ∧ x.index ≠ y.index then allowed m (s.set! y.index r.records)
        else replayBoth m x y l r s t) ↔
        ∃ u, attempt m s y = (.ok r,u) ∧ attempt m t x = (.ok l,u))) by
    constructor
    · rintro ⟨⟨lc,rc⟩,ok⟩
      obtain ⟨u,steps⟩ := (this lc rc).mp ok
      exact ⟨l,r,s,t,u,lc,rc,⟨rfl,rfl⟩,⟨rfl,rfl⟩,steps⟩
    · rintro ⟨l₁,r₁,s₁,t₁,u,lc,rc,⟨le,se⟩,⟨re,te⟩,steps⟩
      subst l₁ r₁ s₁ t₁
      exact ⟨⟨lc,rc⟩,(this lc rc).mpr ⟨u,steps⟩⟩
  intro lc rc
  split
  case isFalse => exact replay_iff
  rename_i independent
  obtain ⟨h,ne⟩ := independent
  obtain ⟨_,_,_,_,lo,ls,_⟩ := (committed_iff h).mp ⟨left,lc⟩
  obtain ⟨_,_,_,_,ro,rs,_⟩ := (committed_iff h).mp ⟨right,rc⟩
  have sx : s = p.set! x.index l.records := by rw [ls,lo]
  have ty : t = p.set! y.index r.records := by rw [rs,ro]
  constructor
  · intro ok
    refine ⟨s.set! y.index r.records,?_,?_⟩
    · rw [sx,after_other h ne.symm right rc]
      refine ⟨?_,sx ▸ ok⟩
      simp only [ty,Array.set!_eq_setIfInBounds,Array.setIfInBounds_comm _ _ ne]
    · rw [ty,after_other h ne left lc]
      exact ⟨rfl,ok⟩
  · rintro ⟨_,_,yx⟩
    rw [ty,after_other h ne left lc] at yx
    exact yx.1 ▸ yx.2

end Fox.Equivalence.Composition
