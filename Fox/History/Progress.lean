import Fox.History.Soundness

namespace Fox.History

-- A log observes one case after each decision. Refusals and idle time
-- stutter. A step that commits to the same tag still advances the log.
def RunFor (step : Log → Log → Prop) (l : Log) (x : Nat → Log) :=
  x 0 = l ∧ ∀ n, x (n+1) = x n ∨ step (x n) (x (n+1))

abbrev Run (m : Program) := RunFor (Extends m)

def Took (x : Nat → Log) (n : Nat) (e : String) :=
  (x (n+1)).events = (x n).events ++ [e]

-- Weak fairness: after any point the input must become unavailable or
-- be taken. An armed timer can instead be disarmed by changing tags.
structure FairFor (step : Log → Log → Prop) (m : Program) (c : Response) (x : Nat → Log) : Prop where
  timers : "timers" ∈ c.assumptions → ∀ n, ∃ k ≥ n,
    (m.timers.lookup (x k).state.tag).isNone ∨
    (x (k+1)).state.tag ≠ (x k).state.tag ∨ Took x k "after"
  events : ∀ e ∈ c.assumptions, e ≠ "timers" → ∀ n, ∃ k ≥ n,
    ¬EnabledFor step (x k) e ∨ Took x k e

abbrev Fair (m : Program) := FairFor (Extends m) m

def Reach (m : Program) (l : Log) := ∃ ρ, Reached m ρ l

theorem Extends.reach {m l l'} (h : Extends m l l') : Reach m l' := by
  obtain ⟨ρ,prev,step⟩ := h
  exact ⟨ρ,.next prev step⟩

theorem Extends.length {m l l'} (h : Extends m l l') :
    l'.events.length = l.events.length + 1 := by
  obtain ⟨_,_,step⟩ := h
  cases step
  simp

theorem Run.reach {m l x} (run : Run m l x) (h : Reach m l) (n : Nat) : Reach m (x n) := by
  induction n with
  | zero => rwa [run.1]
  | succ n ih =>
    rcases run.2 n with eq | step
    · rwa [eq]
    · exact step.reach

theorem Fair.prepend {m c x y} (fair : Fair m c x) (eq : ∀ n, y (n+1) = x n) :
    Fair m c y := by
  constructor
  · intro ht n
    obtain ⟨k,hk,h⟩ := fair.timers ht n
    exact ⟨k+1,by omega,by simpa only [Took,eq] using h⟩
  · intro e he ne n
    obtain ⟨k,hk,h⟩ := fair.events e he ne n
    exact ⟨k+1,by omega,by simpa only [Took,eq] using h⟩

-- An exhaustive certificate provides a finite upper bound even when
-- infinitely many input values give rise to different concrete logs.
structure Exhaustive (m : Program) (pol : Policy) (bound : Nat) : Prop where
  safe : ∀ l, Reach m l → Safe m pol l
  bounded : ∀ l, Reach m l → l.events.length ≤ bound

theorem Certified.exhaustive {m pol s} (cert : Certified m pol [{}] s) (ex : pol.exhaust) :
    Exhaustive m pol (depth s.seen) := by
  constructor
  · rintro l ⟨ρ,reach⟩
    obtain ⟨p,hp,ok,rfl⟩ := cert.represents ex reach
    exact cert.safe p hp ρ ok
  · rintro l ⟨ρ,reach⟩
    obtain ⟨p,hp,_,rfl⟩ := cert.represents ex reach
    exact depth_bound hp

theorem Exhaustive.continuation {m pol bound c} (h : Exhaustive m pol bound)
    (hc : c ∈ pol.progress) (l : Log) (hl : Reach m l) :
    ∃ x, Run m l x ∧ Fair m c x := by
  suffices ∀ fuel, bound ≤ l.events.length + fuel → ∃ x, Run m l x ∧ Fair m c x from
    this bound (by omega)
  intro fuel
  induction fuel using Nat.strongRecOn generalizing l with
  | ind fuel ih =>
    intro len
    by_cases next : ∃ t, Extends m l t
    · obtain ⟨t,step⟩ := next
      have inc := step.length
      have upper := h.bounded t step.reach
      obtain ⟨x,run,fair⟩ := ih (fuel-1) (by omega) t step.reach (by omega)
      let y : Nat → Log := fun i => match i with | 0 => l | k+1 => x k
      refine ⟨y,⟨rfl,?_⟩,fair.prepend (fun _ => rfl)⟩
      intro k
      cases k with
      | zero => exact .inr (show Extends m l (x 0) by rwa [run.1])
      | succ k => exact run.2 k
    · refine ⟨fun _ => l,⟨rfl,fun _ => .inl rfl⟩,?_⟩
      constructor
      · intro assumed n
        refine ⟨n,Nat.le_refl _,.inl ?_⟩
        cases ht : m.timers.lookup l.state.tag with
        | none => rfl
        | some delay =>
          have d : driver m c l.state.tag = some "after" := by simp [driver,ht,assumed]
          obtain ⟨t,step,_⟩ := (h.safe l hl).enabled c hc _ d
          exact (next ⟨t,step⟩).elim
      · intro e _ _ n
        exact ⟨n,Nat.le_refl _,.inl fun ⟨t,step,_⟩ => next ⟨t,step⟩⟩

private theorem settles {m x bound} (run : Run m {} x)
    (h : ∀ n, (x n).events.length ≤ bound) (n : Nat) :
    ∃ i ≥ n, ∀ k ≥ i, x k = x i := by
  have monotone : ∀ i j, i ≤ j → (x i).events.length ≤ (x j).events.length := by
    intro i j le
    induction le with
    | refl => exact Nat.le_refl _
    | @step j _ ih =>
      rcases run.2 j with eq | step
      · rwa [eq]
      · rw [step.length]; omega
  suffices ∀ fuel, bound ≤ (x n).events.length + fuel → ∃ i ≥ n, ∀ k ≥ i, x k = x i from
    this bound (by omega)
  intro fuel
  induction fuel using Nat.strongRecOn generalizing n with
  | ind fuel ih =>
    intro len
    by_cases moves : ∃ j ≥ n, Extends m (x j) (x (j+1))
    · obtain ⟨j,hj,step⟩ := moves
      have inc := step.length
      have le := monotone n j hj
      have upper := h (j+1)
      obtain ⟨i,hi,rest⟩ := ih (fuel-1) (by omega) (j+1) (by omega)
      exact ⟨i,by omega,rest⟩
    · refine ⟨n,Nat.le_refl _,?_⟩
      intro k hk
      induction hk with
      | refl => rfl
      | @step j hj ih =>
        exact ((run.2 j).resolve_right (fun step => moves ⟨j,hj,step⟩)).trans ih

-- A fair run cannot avoid a continuously available driver forever
-- while remaining in the same tag. Other commits may interleave.
theorem Fair.persistent {m c x i} (fair : Fair m c x)
    (stable : ∀ k ≥ i, (x k).state.tag = (x i).state.tag) {e}
    (d : driver m c (x i).state.tag = some e)
    (none : ∀ k ≥ i, ¬Took x k e)
    (enabled : ∀ k ≥ i, Enabled m (x k) e) : False := by
  unfold driver at d
  split at d
  · rename_i armed
    split at d
    · rename_i timers
      obtain ⟨k,hk,h⟩ := fair.timers (by simpa using timers) i
      rcases h with off | left | took
      · rw [stable k hk] at off
        cases ht : m.timers.lookup (x i).state.tag <;> simp [ht] at armed off
      · exact left (by rw [stable k hk,stable (k+1) (by omega)])
      · exact none k hk (by simpa [← Option.some.inj d] using took)
    · contradiction
  · obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp d
    have a := List.find?_some hr
    simp only [promised,Bool.and_eq_true,bne_iff_ne,List.contains_iff_mem] at a
    obtain ⟨k,hk,h⟩ := fair.events _ a.1.2 a.1.1.2 i
    exact h.elim (fun off => off (enabled k hk)) (none k hk)

private theorem Fair.quiet {m c x i} (fair : Fair m c x)
    (stable : ∀ k ≥ i, x k = x i) {e} (d : driver m c (x i).state.tag = some e) :
    ¬Enabled m (x i) e := by
  intro enabled
  have none (k) (hk : k ≥ i) (a) : ¬Took x k a := by
    intro step
    unfold Took at step
    rw [stable k hk,stable (k+1) (by omega)] at step
    have := congrArg List.length step
    simp at this
  exact fair.persistent (fun k hk => by rw [stable k hk]) d (fun k hk => none k hk e)
    (fun k hk => by rwa [stable k hk])

theorem Exhaustive.eventually {m pol bound c x} (h : Exhaustive m pol bound)
    (hc : c ∈ pol.progress) (run : Run m {} x) (fair : Fair m c x)
    (n : Nat) (source : (x n).state.tag ∈ c.sources) :
    ∃ k ≥ n, (x k).state.tag ∈ c.targets := by
  have reach := run.reach (show Reach m {} from ⟨[],.fresh⟩)
  obtain ⟨i,hi,stable⟩ := settles run (fun k => h.bounded _ (reach k)) n
  apply Classical.byContradiction
  intro never
  have active : pending c ((x i).state.tag :: (x i).tags) := by
    clear stable
    induction hi with
    | refl => simp [pending,source,show (x n).state.tag ∉ c.targets from
        fun mem => never ⟨n,Nat.le_refl _,mem⟩]
    | @step j hj ih =>
      have nt : (x (j+1)).state.tag ∉ c.targets := fun mem => never ⟨j+1,Nat.le.step hj,mem⟩
      rcases run.2 j with eq | ⟨_,_,step⟩
      · rwa [eq]
      · have tags : (x (j+1)).tags = (x j).state.tag :: (x j).tags := by
          generalize x j = a, x (j+1) = b at step ⊢
          cases step
          rfl
        simp [pending,nt,tags,ih]
  have ok := h.safe _ (reach i)
  obtain ⟨e,d⟩ := Option.isSome_iff_exists.mp (ok.progress c hc active)
  exact fair.quiet stable d (ok.enabled c hc e d)

structure Correct (m : Program) (pol : Policy) : Prop where
  covers : ∀ name ∈ pol.covers, Covered m pol name
  sources : ∀ c ∈ pol.progress, ∀ t ∈ c.sources, ∃ l, Reach m l ∧ l.state.tag = t
  safety : ∀ l, Reach m l → Safe m pol l
  continuation : ∀ c ∈ pol.progress, ∀ l, Reach m l → ∃ x, Run m l x ∧ Fair m c x
  response : ∀ c ∈ pol.progress, ∀ x, Run m {} x → Fair m c x →
    ∀ n, (x n).state.tag ∈ c.sources → ∃ k ≥ n, (x k).state.tag ∈ c.targets

theorem search_from_fresh {m pol rounds}
    (h : AllSatisfied (search m pol [{}] rounds).queries) :
    Certified m pol [{}] (search m pol [{}] rounds) := by
  apply search_sound _ _ h
  · intro p hp a _
    obtain rfl := List.mem_singleton.mp hp
    exact .fresh
  · intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨[],rfl⟩

-- A witness-only search can omit progress checks. Its hits certify its
-- own goals, while completeness asks about every source in the full policy.
theorem Certified.witnesses {m checked ps s pol} (cert : Certified m checked ps s)
    (ok : complete pol s) :
    (∀ name ∈ pol.covers, Covered m checked name) ∧
    ∀ c ∈ pol.progress, ∀ t ∈ c.sources, ∃ l, Reach m l ∧ l.state.tag = t := by
  simp only [complete,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,
    List.any_eq_true,beq_iff_eq] at ok
  refine ⟨fun name hn => cert.hits name (ok.1 name hn),?_⟩
  intro c hc t ht
  obtain ⟨p,hp,tag⟩ := ok.2 c hc t ht
  obtain ⟨a,valid⟩ := cert.live p hp
  exact ⟨p.read a,⟨a,cert.sound p hp a valid⟩,tag⟩

theorem history_sound (m : Program) (pol : Policy) (rounds : List Round)
    (h : AllSatisfied (generate m pol rounds)) : Correct m pol := by
  unfold generate at h
  dsimp only at h
  split at h
  case isFalse => exact (impossible_invalid _ (AllSatisfied.single.mp h)).elim
  rename_i completeSearch
  have cert := search_from_fresh h
  obtain ⟨covers,sources⟩ := cert.witnesses completeSearch
  have progressEx (c) (hc : c ∈ pol.progress) : pol.exhaust := by
    have : pol.progress ≠ [] := List.ne_nil_of_mem hc
    simp [Policy.exhaust,this]
  refine ⟨covers,sources,?_,?_,?_⟩
  · intro l reach
    by_cases ex : pol.exhaust
    · exact (cert.exhaustive ex).safe l reach
    · simp [Policy.exhaust] at ex
      constructor <;> simp [ex]
  · exact fun c hc => (cert.exhaustive (progressEx c hc)).continuation hc
  · exact fun c hc _ => (cert.exhaustive (progressEx c hc)).eventually hc

end Fox.History
