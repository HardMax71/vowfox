import Fox.History.Cycle.Response
import Fox.History.Cycle.Attempts
import Fox.History.Cycle.Projection

namespace Fox.History

private def recurrent (es : List Cycle.Effect) : Nat → List String → List String
  | 0, states => states
  | n+1, states => recurrent es n (states.filter fun s =>
      es.any fun a => a.src == s && states.contains a.dst)

-- Prefer the graph bound when the exchange can only start once. Otherwise
-- the typed key supplies a candidate bound for ordinary (unedited) traces.
private def capacity (m : Program) (edits : Bool) (c : Correlation) : Option Nat :=
  if Cycle.bound m c.send 1 then some 1
  else if edits then none else (Cycle.attempt m c).map Cycle.Attempt.capacity

private def supported (m : Program) (pol : Policy) (l : Limit) :=
  Cycle.bound m l.port l.high || pol.unique.any fun c =>
    c.send == l.port && (capacity m pol.edits c).any (· ≤ l.high)

private def keyChecks (m : Program) (c : Correlation) : List Query :=
  if Cycle.bound m c.send 1 then [] else
    match Cycle.attempt m c with
    | some a => (Cycle.commitsOf m).map (a.check m c)
    | none => []

-- The cycle test only chooses a strategy. All local induction hypotheses
-- are checked even if the heuristic chose the strategy unnecessarily.
def inductivePolicy (m : Program) (pol : Policy) : Bool :=
  pol.exhaust && (pol.edits ||
    !(recurrent (Cycle.effects m) (Cycle.tags m).length (Cycle.tags m)).isEmpty) &&
    pol.limits.all (supported m pol) &&
    pol.unique.all (fun c => (capacity m pol.edits c).isSome) &&
    pol.progress.all (fun c => Cycle.response m pol.edits c)

def attemptQueries (m : Program) (pol : Policy) : List Query :=
  pol.unique.flatMap (keyChecks m)

def inductiveQueries (m : Program) (pol : Policy) : List Query :=
  attemptQueries m pol ++
  (if pol.progress.isEmpty then []
   else (Cycle.commitsOf m).map (Cycle.preserve m) ++ pol.progress.flatMap (Cycle.checks m))

def witnesses (pol : Policy) : Policy := { covers := pol.covers, goals := pol.goals }

-- A failed attempt at induction is only a heuristic failure. Keep the
-- answers for replay and require a complete direct proof in that case.
structure Transcript where
  fallback : List Bool := []
  rounds : List Round := []
  deriving Repr

def Transcript.inductiveSearch (t : Transcript) (m : Program) (pol : Policy) :=
  inductivePolicy m pol && t.fallback.isEmpty

def certifiedQueries (m : Program) (pol : Policy) (t : Transcript) :=
  if t.inductiveSearch m pol then
    let s := search m (witnesses pol) [{}] t.rounds
    if complete pol s then inductiveQueries m pol ++ s.queries else [impossible "missing witness"]
  else if pol.edits && pol.exhaust then [impossible "inconclusive: induction required for edits"]
  else (if t.fallback.isEmpty then [] else classify (inductiveQueries m pol) t.fallback) ++
    generate m pol t.rounds

private theorem keys_ok {m edits c l}
    (supported : (capacity m edits c).isSome)
    (checks : AllSatisfied (keyChecks m c)) (reach : Cycle.Seen m edits l) :
    ∃ n, capacity m edits c = some n ∧ (sent c.send l.work).length ≤ n ∧
      (sent c.send l.work).Pairwise (Different c) := by
  by_cases once : Cycle.bound m c.send 1
  · have len := Cycle.bound_ok once reach
    refine ⟨1,by simp [capacity,once],len,?_⟩
    cases eq : sent c.send l.work with
    | nil => exact .nil
    | cons x xs =>
      rw [eq] at len
      have : xs = [] := by simpa using len
      simp [this]
  cases edits <;> simp [capacity,once] at supported
  cases h : Cycle.attempt m c with
  | none => simp [h] at supported
  | some a =>
    simp only [keyChecks,once,h,Bool.false_eq_true,ite_false] at checks
    exact ⟨_,by simp [capacity,once,h],Cycle.Attempt.sound (Cycle.attempt_key h) checks reach⟩

structure Induction (m : Program) (pol : Policy) : Prop where
  bounded : ∀ l, Cycle.Seen m pol.edits l → ∀ c ∈ pol.limits, (sent c.port l.work).length ≤ c.high
  distinct : ∀ l, Cycle.Seen m pol.edits l → ∀ c ∈ pol.unique,
    (sent c.send l.work).Pairwise (Different c)
  progress : ∀ c ∈ pol.progress, Cycle.Proof m pol.edits c

theorem induction_ok {m pol} (check : inductivePolicy m pol)
    (ok : AllSatisfied (inductiveQueries m pol)) : Induction m pol := by
  simp only [inductivePolicy,Bool.and_eq_true,List.all_eq_true] at check
  obtain ⟨keys,progress⟩ := AllSatisfied.append.mp ok
  have issued := fun {l} (seen : Cycle.Seen m pol.edits l) (c) (hc : c ∈ pol.unique) =>
    keys_ok (check.1.2 c hc) (flat_ok keys hc) seen
  constructor
  · intro l seen limit hl
    have h := check.1.1.2 _ hl
    simp only [supported,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at h
    rcases h with static | ⟨c,hc,port,le⟩
    · exact Cycle.bound_ok static seen
    obtain ⟨n,eq,len,_⟩ := issued seen c hc
    rw [← port]
    exact Nat.le_trans len (by simpa [eq] using le)
  · intro l seen c hc
    obtain ⟨_,_,_,distinct⟩ := issued seen c hc
    exact distinct
  · intro c hc
    have : pol.progress ≠ [] := List.ne_nil_of_mem hc
    simp only [List.isEmpty_iff,this,ite_false,AllSatisfied.append] at progress
    exact ⟨check.2 c hc,progress.1,flat_ok progress.2 hc⟩

theorem certified_sound (m : Program) (pol : Policy) (t : Transcript)
    (h : AllSatisfied (certifiedQueries m pol t)) : Correct m pol := by
  unfold certifiedQueries at h
  split at h
  case isFalse =>
    split at h
    · exact (impossible_invalid _ (AllSatisfied.single.mp h)).elim
    · exact history_sound m pol t.rounds (AllSatisfied.append.mp h).2
  rename_i check
  dsimp only at h
  split at h
  case isFalse => exact (impossible_invalid _ (AllSatisfied.single.mp h)).elim
  rename_i completeSearch
  obtain ⟨qs,h⟩ := AllSatisfied.append.mp h
  have ok := induction_ok (Bool.and_eq_true_iff.mp check).1 qs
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
    · exact ok.bounded l seen
    · exact ok.distinct l seen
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

theorem certified_edits (m : Program) (pol : Policy) (t : Transcript)
    (h : AllSatisfied (certifiedQueries m pol t)) : EditsCorrect m pol := by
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
    simp only [edits,ex,Bool.and_self,ite_true,AllSatisfied.single] at h
    exact (impossible_invalid _ h).elim
  rename_i check
  dsimp only at h
  split at h
  rotate_left
  · exact (impossible_invalid _ (AllSatisfied.single.mp h)).elim
  have ok := induction_ok (Bool.and_eq_true_iff.mp check).1 (AllSatisfied.append.mp h).1
  constructor
  · intro _ l seen
    exact ok.bounded l (by rwa [edits])
  · intro _ l seen
    exact ok.distinct l (by rwa [edits])
  · intro _ c hc l seen
    have proof := ok.progress c hc
    rw [edits] at proof
    exact Cycle.continuation proof (Cycle.withEdits ..) seen
  · intro _ c hc x
    have proof := ok.progress c hc
    rw [edits] at proof
    exact Cycle.eventually proof (Cycle.withEdits ..)

end Fox.History
