import Fox.History.Cycle.Response
import Fox.History.Cycle.Projection

namespace Fox.History

private def recurrent (es : List Cycle.Effect) : Nat → List String → List String
  | 0, states => states
  | n+1, states => recurrent es n (states.filter fun s =>
      es.any fun a => a.src == s && states.contains a.dst)

-- The cycle test only chooses a strategy. All local induction hypotheses
-- are checked even if the heuristic chose the strategy unnecessarily.
def inductivePolicy (m : Program) (pol : Policy) : Bool :=
  pol.exhaust && (pol.edits ||
    !(recurrent (Cycle.effects m) (Cycle.tags m).length (Cycle.tags m)).isEmpty) &&
    pol.limits.all (fun l => Cycle.bound m l.port l.high) &&
    pol.unique.all (fun c => Cycle.bound m c.send 1) &&
    pol.progress.all (fun c => Cycle.response m pol.edits c)

def inductiveQueries (m : Program) (pol : Policy) : List Query :=
  if pol.progress.isEmpty then []
  else (Cycle.commitsOf m).map (Cycle.preserve m) ++ pol.progress.flatMap (Cycle.checks m)

def witnesses (pol : Policy) : Policy := { covers := pol.covers, goals := pol.goals }

def certifiedQueries (m : Program) (pol : Policy) (rounds : List Round) :=
  if inductivePolicy m pol then
    let s := search m (witnesses pol) [{}] rounds
    if complete pol s then inductiveQueries m pol ++ s.queries else [impossible "missing witness"]
  else if pol.edits && pol.exhaust then [impossible "inconclusive: induction required for edits"]
  else generate m pol rounds

structure Induction (m : Program) (pol : Policy) : Prop where
  bounded : ∀ c ∈ pol.limits, Cycle.bound m c.port c.high
  once : ∀ c ∈ pol.unique, Cycle.bound m c.send 1
  progress : ∀ c ∈ pol.progress, Cycle.Proof m pol.edits c

theorem induction_ok {m pol} (check : inductivePolicy m pol)
    (ok : AllSatisfied (inductiveQueries m pol)) : Induction m pol := by
  simp only [inductivePolicy,Bool.and_eq_true,List.all_eq_true] at check
  refine ⟨check.1.1.2,check.1.2,?_⟩
  intro c hc
  have : pol.progress ≠ [] := List.ne_nil_of_mem hc
  simp only [inductiveQueries,List.isEmpty_iff,this,if_false,AllSatisfied.append] at ok
  exact ⟨check.2 c hc,ok.1,flat_ok ok.2 hc⟩

theorem Induction.distinct {m pol l} (ok : Induction m pol)
    (reach : Cycle.Seen m pol.edits l) (c) (hc : c ∈ pol.unique) :
    (sent c.send l.work).Pairwise (Different c) := by
  have len := Cycle.bound_ok (ok.once c hc) reach
  cases eq : sent c.send l.work with
  | nil => exact .nil
  | cons x xs =>
    rw [eq] at len
    have : xs = [] := by simpa using len
    simp [this]

theorem certified_sound (m : Program) (pol : Policy) (rounds : List Round)
    (h : AllSatisfied (certifiedQueries m pol rounds)) : Correct m pol := by
  unfold certifiedQueries at h
  split at h
  case isFalse =>
    split at h
    · exact (impossible_invalid _ (AllSatisfied.single.mp h)).elim
    · exact history_sound m pol rounds h
  rename_i check
  dsimp only at h
  split at h
  case isFalse => exact (impossible_invalid _ (AllSatisfied.single.mp h)).elim
  rename_i completeSearch
  obtain ⟨qs,h⟩ := AllSatisfied.append.mp h
  have ok := induction_ok check qs
  have cert := search_sound (by
      intro p hp a _
      obtain rfl := List.mem_singleton.mp hp
      exact .fresh)
    (by intro p hp; obtain rfl := List.mem_singleton.mp hp; exact ⟨[],rfl⟩) h
  simp only [complete,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,
    List.any_eq_true,beq_iff_eq] at completeSearch
  constructor
  · exact fun name hn => cert.hits name (completeSearch.1 name hn)
  · intro c hc t ht
    obtain ⟨p,hp,tag⟩ := completeSearch.2 c hc t ht
    obtain ⟨a,ok⟩ := cert.live p hp
    exact ⟨p.read a,⟨a,cert.sound p hp a ok⟩,tag⟩
  · intro l reach
    have seen := Cycle.seen reach pol.edits
    constructor
    · exact fun c hc => Cycle.bound_ok (ok.bounded c hc) seen
    · exact ok.distinct seen
    · exact fun c hc _ => Cycle.enabled (ok.progress c hc) (Cycle.ordinary ..) reach
    · intro c hc pend
      obtain ⟨g,hg,mem⟩ := Cycle.pending_member (ok.progress c hc) reach pend
      exact (Cycle.local_ok (ok.progress c hc) hg).forced _ mem
  · exact fun c hc _ => Cycle.continuation (ok.progress c hc) (Cycle.ordinary ..)
  · exact fun c hc _ => Cycle.eventually (ok.progress c hc) (Cycle.ordinary ..)

-- A second theorem covers the larger trace relation including adjustments
-- and restoration. Positive covers already use ordinary, edit-free prefixes.
structure EditsCorrect (m : Program) (pol : Policy) : Prop where
  bounded : pol.edits → ∀ l, Cycle.Seen m true l → ∀ c ∈ pol.limits,
    (sent c.port l.work).length ≤ c.high
  distinct : pol.edits → ∀ l, Cycle.Seen m true l → ∀ c ∈ pol.unique,
    (sent c.send l.work).Pairwise (Different c)
  continuation : pol.edits → ∀ c ∈ pol.progress, ∀ l, Cycle.Seen m true l →
    ∃ x, RunFor (Cycle.Transition m true) l x ∧ FairFor (Cycle.Transition m true) m c x
  response : pol.edits → ∀ c ∈ pol.progress, ∀ x, RunFor (Cycle.Transition m true) {} x →
    FairFor (Cycle.Transition m true) m c x →
    ∀ n, (x n).state.tag ∈ c.sources → ∃ k ≥ n, (x k).state.tag ∈ c.targets

theorem certified_edits (m : Program) (pol : Policy) (rounds : List Round)
    (h : AllSatisfied (certifiedQueries m pol rounds)) : EditsCorrect m pol := by
  by_cases edits : pol.edits = true
  case neg => constructor <;> intro he <;> contradiction
  by_cases ex : pol.exhaust = true
  case neg =>
    simp [Policy.exhaust] at ex
    constructor <;> simp [ex]
  unfold certifiedQueries at h
  split at h
  rotate_left
  ·
    simp only [edits,ex,Bool.and_self,if_true,AllSatisfied.single] at h
    exact (impossible_invalid _ h).elim
  rename_i check
  dsimp only at h
  split at h
  rotate_left
  · exact (impossible_invalid _ (AllSatisfied.single.mp h)).elim
  have ok := induction_ok check (AllSatisfied.append.mp h).1
  constructor
  · exact fun _ _ seen c hc => Cycle.bound_ok (ok.bounded c hc) seen
  · intro _ _ seen
    exact ok.distinct (by rwa [edits])
  · intro _ c hc l seen
    have proof := ok.progress c hc
    rw [edits] at proof
    exact Cycle.continuation proof (Cycle.withEdits ..) seen
  · intro _ c hc x
    have proof := ok.progress c hc
    rw [edits] at proof
    exact Cycle.eventually proof (Cycle.withEdits ..)

end Fox.History
