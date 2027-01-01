import Fox.History.Cycle.Ranking

namespace Fox.History.Cycle

-- Ordinary histories have one compatible input tape. Histories with edits
-- admit arbitrary next payloads. Both satisfy the same local obligations.
structure Supports (m : Program) (edits : Bool) (step : Log → Log → Prop) (P : Log → Prop) : Prop where
  start : P {}
  next : ∀ l t, P l → step l t → P t
  lift : ∀ l t, step l t → Transition m edits l t
  seen : ∀ l, P l → Seen m edits l
  enable : ∀ l e, P l → cleanProgram m → ValidState m l.state →
    (availability m l.state.tag e).Valid → EnabledFor step l e

theorem ordinary (m edits) : Supports m edits (Extends m) (Reach m) := by
  refine ⟨⟨[],.fresh⟩,fun _ _ _ step => step.reach,?_,fun _ h => seen h edits,?_⟩
  · rintro l t ⟨_,_,step⟩
    exact .commit step
  · rintro l e ⟨ρ,reach⟩ cleanM valid h
    obtain ⟨t,σ,patch,step,events⟩ := offered cleanM valid h ρ
    exact ⟨t,⟨σ,patch reach,step⟩,events⟩

theorem withEdits (m edits) : Supports m edits (Transition m edits) (Seen m edits) := by
  refine ⟨.fresh,fun _ _ => .next,fun _ _ h => h,fun _ h => h,?_⟩
  intro l e _ cleanM valid h
  obtain ⟨t,_,_,step,events⟩ := offered cleanM valid h []
  exact ⟨t,.commit step,events⟩

theorem enabled {m edits c step P l e} (ok : Proof m edits c)
    (sem : Supports m edits step P) (reach : P l)
    (d : driver m c l.state.tag = some e) : EnabledFor step l e := by
  have seen := sem.seen _ reach
  have check := flat_ok (AllSatisfied.append.mp ok.dynamic).1 (known seen)
  simp only [checkDriver,d,Option.toList_some,List.map_cons,List.map_nil,AllSatisfied.single] at check
  exact sem.enable _ _ reach ok.clean (ok.frame seen).valid check

theorem continuation {m edits c step P l} (ok : Proof m edits c)
    (sem : Supports m edits step P) (reach : P l) :
    ∃ x, RunFor step l x ∧ FairFor step m c x := by
  apply schedule_fair reach sem.next
  intro ht t h armed
  exact enabled ok sem h (by simp [driver,armed,ht])

private theorem leaves {m edits c x g step P} (ok : Proof m edits c) (hg : g ∈ regions m c)
    (sem : Supports m edits step P) (reach : ∀ k, P (x k))
    (fair : FairFor step m c x) (i : Nat)
    (inside : ∀ k ≥ i, (x k).state.tag ∈ g.states)
    (avoid : ∀ k ≥ i, ¬Took x k (fired g.via)) : False := by
  have assumed := (local_ok ok hg).assumed
  have drive := (local_ok ok hg).drive
  by_cases timer : g.via = "timers"
  · simp only [drives,timer,ite_true,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at drive
    obtain ⟨k,hk,h⟩ := fair.timers (timer ▸ assumed) i
    rcases h with off | changed | took
    · have armed := drive.2 _ (inside k hk)
      cases eq : m.timers.lookup (x k).state.tag <;> simp [eq] at armed off
    · have one := drive.1
      have a := inside k hk
      have b := inside (k+1) (by omega)
      obtain ⟨s,hs⟩ := List.length_eq_one_iff.mp one
      simp [hs] at a b
      exact changed (b.trans a.symm)
    · exact avoid k hk (by simpa [fired,timer] using took)
  · obtain ⟨k,hk,h⟩ := fair.events _ assumed timer i
    have checks := flat_ok (AllSatisfied.append.mp ok.dynamic).2 hg
    have cert := AllSatisfied.map.mp (AllSatisfied.append.mp checks).1 _ (inside k hk)
    have enabled := sem.enable _ _ (reach k) ok.clean (ok.frame (sem.seen _ (reach k))).valid cert
    rw [fired,ite_eq_right (by simpa using timer)] at enabled
    exact h.elim (fun off => off enabled)
      (fun took => avoid k hk (by simpa [fired,timer] using took))

private theorem stays {m edits c x g step P} (ok : Proof m edits c) (hg : g ∈ regions m c)
    (sem : Supports m edits step P) (reach : ∀ k, P (x k)) (run : RunFor step {} x)
    (k : Nat) (here : (x k).state.tag ∈ g.states)
    (miss : (x (k+1)).state.tag ∉ c.targets)
    (smaller : ∀ h ∈ regions m c, (x (k+1)).state.tag ∈ h.states → h.rank < g.rank → False)
    (less : (x (k+1)).state.tag ∈ g.states → g.ranked → measure m (x (k+1)) < measure m (x k) → False) :
    (x (k+1)).state.tag ∈ g.states ∧ ¬Took x k (fired g.via) ∧
      (g.ranked → measure m (x (k+1)) = measure m (x k)) := by
  have region := local_ok ok hg
  rcases run.2 k with same | move
  · refine ⟨by rwa [same],?_,fun _ => by rw [same]⟩
    intro took
    unfold Took at took
    rw [same] at took
    have := congrArg List.length took
    simp at this
  rcases transition_cases (sem.lift _ _ move) with ⟨ed,same,_,ev⟩ | ⟨a,mv,applied⟩
  · exact ⟨by rwa [same],by simp [Took,ev,Ne.symm region.named],fun h => (region.plain h ed).elim⟩
  obtain ⟨ha,left,right,ev,_⟩ := id mv
  have src : a.src ∈ g.states := by rwa [left]
  rcases region.outgoing a ha src (by rwa [right]) with ⟨dest,cond⟩ | ⟨h,hh,mem,lt⟩
  · have within : (x (k+1)).state.tag ∈ g.states := by rwa [← right]
    refine ⟨within,?_⟩
    by_cases rank : g.ranked
    · have dec := decreases ok hg rank (sem.seen _ (reach k)) (sem.seen _ (reach (k+1)))
        (by simp [internal,src,dest]) mv (applied.resolve_left (region.plain rank))
      have no := less within rank
      have ne : a.event ≠ fired g.via := fun he => no (dec.2 he)
      exact ⟨by simp [Took,ev,ne],fun _ => Nat.le_antisymm dec.1 (Nat.le_of_not_gt no)⟩
    · exact ⟨by simp [Took,ev,cond.resolve_left rank],fun h => (rank h).elim⟩
  · exact (smaller h hh (by rwa [← right]) lt).elim

-- In a non-target component, every step either leaves for a lower
-- component or cannot increase the data rank. A fair internal driver
-- strictly lowers the data rank. Both measures are natural numbers.
theorem eventually {m edits c step P x} (ok : Proof m edits c) (sem : Supports m edits step P)
    (run : RunFor step {} x) (fair : FairFor step m c x)
    (n : Nat) (src : (x n).state.tag ∈ c.sources) : ∃ k ≥ n, (x k).state.tag ∈ c.targets := by
  apply Classical.byContradiction
  intro never
  have reach (k) : P (x k) := by
    induction k with
    | zero => rw [run.1]; exact sem.start
    | succ k ih =>
      rcases run.2 k with eq | change
      · rwa [eq]
      · exact sem.next _ _ ih change
  have miss (k) (hk : k ≥ n) : (x k).state.tag ∉ c.targets := fun mem => never ⟨k,hk,mem⟩
  obtain ⟨g,hg,mem⟩ := start ok src (miss n (Nat.le_refl _))
  suffices ∀ r, ∀ g ∈ regions m c, g.rank = r → ∀ i ≥ n, (x i).state.tag ∈ g.states → False from
    this g.rank g hg rfl n (Nat.le_refl _) mem
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro g hg eq
    suffices ∀ d i, n ≤ i → (x i).state.tag ∈ g.states → measure m (x i) = d → False from
      fun i hi here => this _ i hi here rfl
    intro d
    induction d using Nat.strongRecOn with
    | ind d lower =>
      intro i hi beginAt init
      let inside := fun k =>
        (x k).state.tag ∈ g.states ∧ (g.ranked → measure m (x k) = d)
      have next (k) (hk : k ≥ i) (here : inside k) :
          inside (k+1) ∧ ¬Took x k (fired g.via) := by
        have stay := stays ok hg sem reach run k here.1 (miss _ (by omega))
          (fun h hh mem lt => ih h.rank (by omega) h hh rfl (k+1) (by omega) mem)
          (fun mem rank lt => lower (measure m (x (k+1))) (by rw [← here.2 rank]; exact lt) (k+1) (by omega) mem rfl)
        exact ⟨⟨stay.1,fun rank => (stay.2.2 rank).trans (here.2 rank)⟩,stay.2.1⟩
      have all (k) (hk : k ≥ i) : inside k := by
        induction hk with
        | refl => exact ⟨beginAt,fun _ => init⟩
        | @step j hj prev => exact (next j hj prev).1
      exact leaves ok hg sem reach fair i (fun k hk => (all k hk).1)
        (fun k hk => (next k hk (all k hk)).2)

end Fox.History.Cycle
