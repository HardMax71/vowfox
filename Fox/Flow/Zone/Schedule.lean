import Fox.Flow.Transfer
import Fox.Flow.Zone.Matrix

namespace Fox.Flow.Zone

abbrev Timers := List (Nat × Int)

def timers (m : Model) (c : Case) : Timers :=
  (List.range c.length).filterMap fun j =>
    (period m c[j]!).map fun (d : Nat) => (j+1,(d:Int))

def age (c : Case) : Valuation :=
  fun i => if i = 0 then 0 else c[i-1]!.2.age

def ready (ds : Timers) : Matrix := ds.map fun (i,d) => ⟨i,0,d⟩

-- The scheduler may sample up to the last expiry. At least one timer
-- must still be at or before its first overdue millisecond.
def limits (ds : Timers) : Matrix := ds.map fun (i,d) => ⟨i,0,d+1⟩

-- A deadline is inclusive. Among positive lags, earlier aliases win ties.
def expiry (ds : Timers) (i : Nat) (d : Int) : Matrix :=
  ⟨0,i,-d-1⟩ :: ds.map fun (j,e) => ⟨j,i,e-d-(if j < i then 1 else 0)⟩

theorem ready_iff (ds : Timers) (v : Valuation) :
    Sat (ready ds) v ↔ ∀ t ∈ ds, v t.1 - v 0 ≤ t.2 := by
  simp [Sat, ready, Bound.holds]; grind

theorem expiry_iff (ds : Timers) (i : Nat) (d : Int) (v : Valuation) :
    Sat (expiry ds i d) v ↔ v i - v 0 > d ∧
      ∀ t ∈ ds, (v t.1 - t.2 < v i - d ∨ (v t.1 - t.2 = v i - d ∧ i ≤ t.1)) := by
  rw [expiry, sat_cons]
  simp only [Sat,List.mem_map,Bound.holds]
  refine and_congr (by omega) ?_
  constructor
  · intro h t ht
    have := h _ ⟨t,ht,rfl⟩
    dsimp only at this
    split at this <;> omega
  · rintro h b ⟨t,ht,rfl⟩
    have := h t ht
    dsimp only
    split <;> omega

variable {m : Model} {c : Case}

def lag (m : Model) (p : String × Slot) := overdue m p.1 p.2

-- The fold has either seen no positive lag, or remembers the first
-- participant attaining the largest lag so far.
def Wins (m : Model) (c : Case) (i : Nat) :=
  i < c.length ∧ 0 < lag m c[i]! ∧
  ∀ j, j < c.length → lag m c[j]! < lag m c[i]! ∨
    (lag m c[j]! = lag m c[i]! ∧ i ≤ j)

private def Best (m : Model) (c : Case) (r : Option String × Nat) :=
  (r = (none,0) ∧ ∀ j, j < c.length → lag m c[j]! = 0) ∨
  ∃ i, Wins m c i ∧ r = (some c[i]!.1,lag m c[i]!)

private theorem best (m : Model) (c : Case) :
    Best m c (c.foldl (selectDue m) (none,0)) := by
  suffices ∀ l : Case, Best m l.reverse (l.reverse.foldl (selectDue m) (none,0)) by
    simpa using this c.reverse
  intro l
  induction l with
  | nil => exact .inl ⟨rfl,by simp⟩
  | cons p xs ih =>
    let ys := xs.reverse
    let r := ys.foldl (selectDue m) (none,0)
    change Best m ys r at ih
    rw [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change Best m (ys ++ [p]) (if lag m p > r.2 then (some p.1,lag m p) else r)
    have old (j) (hj : j < ys.length) : (ys ++ [p])[j]! = ys[j]! := by
      simp only [List.getElem!_eq_getElem?_getD,List.getElem?_append_left hj]
    have last : (ys ++ [p])[ys.length]! = p := by simp
    have bound (j) (hj : j < ys.length) : lag m ys[j]! ≤ r.2 := by
      rcases ih with ⟨eq,h⟩|⟨i,win,eq⟩
      · rw [eq,h j hj]; exact Nat.le_refl _
      · rw [eq]; have := win.2.2 j hj; dsimp; omega
    split
    · rename_i larger
      right
      refine ⟨ys.length,⟨by simp,by rw [last]; omega,?_⟩,by rw [last]⟩
      intro j hj
      rw [last]
      simp at hj
      by_cases h : j < ys.length
      · rw [old j h]; exact .inl (Nat.lt_of_le_of_lt (bound j h) larger)
      · have : j = ys.length := by omega
        simp [this]
    · rename_i smaller
      rcases ih with ⟨eq,h⟩|⟨i,win,eq⟩
      · left
        refine ⟨eq,?_⟩
        intro j hj
        simp at hj
        by_cases lt : j < ys.length
        · rw [old _ lt,h j lt]
        · have : j = ys.length := by omega
          rw [this,last]
          simp [eq] at smaller
          exact smaller
      · right
        refine ⟨i,⟨by simp; have := win.1; omega,by rw [old _ win.1]; exact win.2.1,?_⟩,
          by rw [old _ win.1]; exact eq⟩
        intro j hj
        rw [old _ win.1]
        simp at hj
        by_cases lt : j < ys.length
        · rw [old _ lt]; exact win.2.2 _ lt
        · have : j = ys.length := by omega
          rw [this,last]
          rw [eq] at smaller
          dsimp only at smaller
          have := win.1
          omega

theorem due_none (m : Model) (c : Case) :
    firstDue m c = none ↔ ∀ j, j < c.length → lag m c[j]! = 0 := by
  unfold firstDue
  rcases best m c with ⟨eq,zero⟩ | ⟨i,win,eq⟩
  · rw [eq]; exact ⟨fun _ => zero,fun _ => rfl⟩
  · rw [eq]
    exact ⟨by simp,fun z => (Nat.ne_of_gt win.2.1 (z i win.1)).elim⟩

theorem due_some (m : Model) (c : Case) (a : String) :
    firstDue m c = some a ↔ ∃ i, Wins m c i ∧ c[i]!.1 = a := by
  unfold firstDue
  rcases best m c with ⟨eq,zero⟩ | ⟨i,win,eq⟩
  · rw [eq]
    exact ⟨by simp,fun ⟨j,h,_⟩ => (Nat.ne_of_gt h.2.1 (zero j h.1)).elim⟩
  · rw [eq]
    constructor
    · exact fun h => ⟨i,win,Option.some.inj h⟩
    · rintro ⟨j,h,rfl⟩
      have := win.2.2 j h.1
      have := h.2.2 i win.1
      have same : i = j := by omega
      rw [same]

@[simp] theorem strip_length (c : Case) : (strip c).length = c.length := by simp [strip]

@[simp] theorem strip_twice (c : Case) : strip (strip c) = strip c := by
  simp [strip,Function.comp_def]

@[simp] theorem strip_advance (m : Model) (c : Case) (d : Nat) :
    strip (Host.advance m c d) = strip c := by
  unfold strip Host.advance
  simp only [List.map_map]
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply,Host.tick]
  split <;> rfl

theorem entry (m : Model) (c : Case) (d i : Nat) (hi : i < c.length) :
    (Host.advance m c d)[i]! = Host.tick m d c[i]! := by
  unfold Host.advance
  rw [getElem!_pos _ _ (by simpa using hi), List.getElem_map, getElem!_pos c i hi]

theorem tick_lag (m : Model) (p : String × Slot) (d : Nat) :
    lag m (Host.tick m d p) =
      match period m p with | none => 0 | some k => p.2.age + d - k := by
  unfold period
  cases h : (m.roles.lookup p.1).get!.program.timers.lookup p.2.state.tag <;>
    simp [lag,Host.tick,overdue,h]

theorem timer_iff (m : Model) (c : Case) (t : Nat × Int) :
    t ∈ timers m (strip c) ↔ ∃ j k, j < c.length ∧ period m c[j]! = some k ∧ (j+1,(k:Int)) = t := by
  have eq (j) (hj : j < c.length) : period m (strip c)[j]! = period m c[j]! := by
    unfold strip
    rw [getElem!_pos _ _ (by simpa using hj),List.getElem_map,getElem!_pos c j hj]
    rfl
  simp only [timers, List.mem_filterMap,List.mem_range,strip_length,Option.map_eq_some_iff]
  constructor
  · rintro ⟨j,hj,k,hk,e⟩
    exact ⟨j,k,hj,by rwa [← eq _ hj],e⟩
  · rintro ⟨j,k,hj,hk,e⟩
    exact ⟨j,hj,k,by rwa [eq _ hj],e⟩

theorem lag_some (m : Model) (p : String × Slot) (d k : Nat) (h : period m p = some k) :
    lag m (Host.tick m d p) = (p.2.age + d) - k := by rw [tick_lag, h]

theorem ready_at (m : Model) (c : Case) (d : Nat) :
    Sat (ready (timers m (strip c))) (advance (age c) d) ↔
      firstDue m (Host.advance m c d) = none := by
  rw [ready_iff,due_none]
  have len : (Host.advance m c d).length = c.length := by simp [Host.advance]
  rw [len]
  constructor
  · intro h j hj
    rw [entry m c d j hj,tick_lag]
    cases eq : period m c[j]! with
    | none => rfl
    | some k =>
      have := h _ ((timer_iff m c _).mpr ⟨j,k,hj,eq,rfl⟩)
      simp only [advance,age,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel] at this
      dsimp only
      rw [Nat.sub_eq_zero_iff_le]
      omega
  · intro h t ht
    obtain ⟨j,k,hj,hk,rfl⟩ := (timer_iff m c _).mp ht
    specialize h j hj
    rw [entry m c d j hj,tick_lag,hk] at h
    simp only [advance,age,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
    dsimp only at h
    rw [Nat.sub_eq_zero_iff_le] at h
    omega

theorem expiry_at (m : Model) (c : Case) (d i k : Nat) (hi : i < c.length)
    (hk : period m c[i]! = some k) :
    Sat (expiry (timers m (strip c)) (i+1) k) (advance (age c) d) ↔
      Wins m (Host.advance m c d) i := by
  rw [expiry_iff,Wins,entry m c d i hi,lag_some m _ d k hk]
  have len : (Host.advance m c d).length = c.length := by simp [Host.advance]
  rw [len,and_iff_right hi]
  simp only [advance,age,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
  constructor
  · rintro ⟨positive,h⟩
    refine ⟨by omega,?_⟩
    intro j hj
    rw [entry m c d j hj]
    cases eq : period m c[j]! with
    | none => left; rw [tick_lag,eq]; dsimp only; omega
    | some r =>
      rw [lag_some m _ d r eq]
      have := h _ ((timer_iff m c _).mpr ⟨j,r,hj,eq,rfl⟩)
      simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel] at this
      omega
  · rintro ⟨positive,h⟩
    refine ⟨by omega,?_⟩
    intro t ht
    obtain ⟨j,r,hj,hr,rfl⟩ := (timer_iff m c _).mp ht
    specialize h j hj
    rw [entry m c d j hj,lag_some m _ d r hr] at h
    simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
    omega

theorem advance_zero (m : Model) (c : Case) : Host.advance m c 0 = c := by
  unfold Host.advance
  conv => rhs; rw [← List.map_id c]
  apply List.map_congr_left
  intro p _
  simp only [Host.tick]; split <;> simp

theorem ready_now (m : Model) (c : Case) :
    Sat (ready (timers m (strip c))) (age c) ↔ firstDue m c = none := by
  have atZero : advance (age c) 0 = age c := by funext i; simp [advance]
  simpa only [advance_zero,atZero] using ready_at m c 0

private theorem horizon_iff (xs : List Nat) (d : Nat) (pos : 0 < d) :
    d ≤ Clock.horizon xs ↔ ∃ k ∈ xs, d ≤ k := by
  induction xs with
  | nil => simp [Clock.horizon]; omega
  | cons x xs ih => simp [Clock.horizon,← ih,or_and_right,exists_or]; omega

theorem within (m : Model) (c : Case) (d : Nat) (pos : 0 < d) :
    (∃ b ∈ limits (timers m (strip c)), b.holds (advance (age c) d)) ↔
      d ≤ Clock.horizon (deadlines m c) := by
  rw [horizon_iff _ _ pos]
  constructor
  · rintro ⟨b,hb,h⟩
    obtain ⟨t,mem,rfl⟩ := List.mem_map.mp hb
    obtain ⟨i,k,hi,hk,rfl⟩ := (timer_iff m c _).mp mem
    refine ⟨k+1-c[i]!.2.age,List.mem_eraseDups.mpr (List.mem_filterMap.mpr ?_),?_⟩
    · exact ⟨c[i]!,by rw [getElem!_pos c i hi]; exact List.getElem_mem hi,
        by change (period m c[i]!).map _ = _; rw [hk]; rfl⟩
    · simp only [Bound.holds,advance,age,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel] at h
      omega
  · rintro ⟨k,mem,le⟩
    obtain ⟨p,hp,eq⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp mem)
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hp
    change (period m c[i]).map (fun r => r+1-c[i].2.age) = some k at eq
    obtain ⟨r,er,rfl⟩ := Option.map_eq_some_iff.mp eq
    have mem := (timer_iff m c _).mpr ⟨i,r,hi,by rwa [getElem!_pos c i hi],rfl⟩
    refine ⟨_,List.mem_map_of_mem (f := fun t : Nat × Int => Bound.mk t.1 0 (t.2+1)) mem,?_⟩
    simp only [Bound.holds,advance,age,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,
      getElem!_pos c i hi]
    omega

theorem plan (wide : dense m) (c : Case) :
    clockPlan m c = if !ordinaryMayCommit m c && (deadlines m c).length ≤ 1 then some [] else none := by
  unfold dense at wide
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at wide
  simp [clockPlan,Nat.not_le.mpr wide.1,wide.2]

theorem sample_le (wide : dense m) (c : Case) (d : Nat) :
    Clock.representative (clockPlan m c) (deadlines m c) d ≤ Clock.horizon (deadlines m c) := by
  have mem := Clock.sampled (clockPlan m c) (deadlines m c) d
  rw [plan wide] at mem ⊢
  split at mem <;> rename_i cond
  · rw [ite_eq_left cond]
    simp [Clock.offsets,Clock.cuts] at mem
    rcases mem with zero | mem
    · rw [zero]; omega
    by_cases h : 0 < Clock.representative (some []) (deadlines m c) d
    · exact (horizon_iff _ _ h).mpr ⟨_,mem,Nat.le_refl _⟩
    · omega
  · rw [ite_eq_right cond]
    simp [Clock.representative]; omega

-- When no ordinary action can commit and only one expiry remains,
-- the host keeps just zero and that expiry. A positive forced step
-- within the horizon is necessarily at that exact offset.
theorem fixed_delay (wide : dense m) {d : Nat} (le : d ≤ Clock.horizon (deadlines m c))
    (eligible : firstDue m (Host.advance m c d) = none → ordinaryMayCommit m c) :
    Host.atDelay m c d = Host.advance m c d := by
  apply congrArg (Host.advance m c)
  apply Clock.fixed
  rw [plan wide]
  split
  · rename_i h
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
    simp [Clock.offsets,Clock.cuts]
    by_cases zero : d = 0
    · exact .inl zero
    have pos : 0 < d := by omega
    obtain ⟨k,mem,dk⟩ := (horizon_iff _ _ pos).mp le
    have unique (j) (hj : j ∈ deadlines m c) : j = k := by
      generalize deadlines m c = xs at *
      cases xs with
      | nil => contradiction
      | cons a xs =>
        cases xs with
        | nil => simp_all
        | cons => simp at h
    by_cases eq : d = k
    · exact .inr (eq.symm ▸ mem)
    exfalso
    apply (fun no : ordinaryMayCommit m c ≠ false => no h.1)
    apply Bool.ne_false_iff.mpr
    apply eligible
    apply (ready_at m c d).mp
    rw [ready_iff]
    intro t ht
    obtain ⟨i,r,hi,hr,rfl⟩ := (timer_iff m c _).mp ht
    have rem := unique (r+1-c[i]!.2.age) (List.mem_eraseDups.mpr (List.mem_filterMap.mpr
      ⟨c[i]!,by rw [getElem!_pos c i hi]; exact List.getElem_mem hi,
       by change (period m c[i]!).map _ = _; rw [hr]; rfl⟩))
    simp only [advance,age,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
    omega
  · simp [Clock.offsets]; omega

end Fox.Flow.Zone
