import Fox.History.Progress

namespace Fox.History

private def schedule (names : List String) (k : Nat) :=
  names[k % names.length]?.getD ""

private theorem recurring {e : String} {names : List String} (h : e ∈ names) (n : Nat) :
    ∃ k ≥ n, schedule names k = e := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp h
  have lt := (List.getElem?_eq_some_iff.mp hi).choose
  have le := Nat.le_mul_of_pos_right n (Nat.zero_lt_of_lt lt)
  exact ⟨i+n*names.length,by omega,by
    simp [schedule,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt lt,hi]⟩

private def dispatch (name : String) := if name == "timers" then "after" else name

-- A round-robin scheduler witnesses consistency even when the assumed
-- events keep re-enabling one another. It can stutter at a disabled port.
theorem schedule_fair {m : Program} {c : Response} {l : Log}
    {step : Log → Log → Prop} {P : Log → Prop} (reach : P l)
    (closed : ∀ a b, P a → step a b → P b)
    (expiry : "timers" ∈ c.assumptions → ∀ t, P t →
      (m.timers.lookup t.state.tag).isSome → EnabledFor step t "after") :
    ∃ x, RunFor step l x ∧ FairFor step m c x := by
  let port := fun k => dispatch (schedule c.assumptions k)
  have pick (k : Nat) (a : Log) : ∃ b, (b = a ∨ step a b) ∧
      (EnabledFor step a (port k) → b.events = a.events ++ [port k]) := by
    by_cases h : EnabledFor step a (port k)
    · obtain ⟨b,step,ev⟩ := h
      exact ⟨b,.inr step,fun _ => ev⟩
    · exact ⟨a,.inl rfl,fun en => (h en).elim⟩
  let x : Nat → Log := Nat.rec (motive := fun _ => Log) l (fun k a => (pick k a).choose)
  have run : RunFor step l x := ⟨rfl,fun k => (pick k (x k)).choose_spec.1⟩
  have active (k) : P (x k) := by
    induction k with
    | zero => rwa [run.1]
    | succ k ih =>
      rcases run.2 k with eq | commit
      · rwa [eq]
      · exact closed _ _ ih commit
  have take (k) : EnabledFor step (x k) (port k) → Took x k (port k) :=
    (pick k (x k)).choose_spec.2
  refine ⟨x,run,?_,?_⟩
  · intro ht n
    obtain ⟨k,hk,eq⟩ := recurring ht n
    refine ⟨k,hk,?_⟩
    cases t : m.timers.lookup (x k).state.tag with
    | none => exact .inl rfl
    | some _ =>
      have d : port k = "after" := by simp [port,eq,dispatch]
      exact .inr (.inr (by rw [← d]; exact take k (by rw [d]; exact expiry ht _ (active k) (by simp [t]))))
  · intro e he ne n
    obtain ⟨k,hk,eq⟩ := recurring he n
    have d : port k = e := by simp [port,eq,dispatch,ne]
    exact ⟨k,hk,Classical.or_iff_not_imp_left.mpr fun h =>
      (show EnabledFor step (x k) e → Took x k e by rw [← d]; exact take k) (Classical.byContradiction h)⟩

theorem fair_continuation {m : Program} {c : Response} {l : Log} (reach : Reach m l)
    (expiry : "timers" ∈ c.assumptions → ∀ t, Reach m t →
      (m.timers.lookup t.state.tag).isSome → Enabled m t "after") :
    ∃ x, Run m l x ∧ Fair m c x :=
  schedule_fair reach (fun _ _ _ step => step.reach) expiry

end Fox.History
