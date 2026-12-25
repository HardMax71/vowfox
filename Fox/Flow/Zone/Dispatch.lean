import Fox.Flow.Zone

namespace Fox.Flow.Zone

variable {m : Model} {cs : Array Control} {c : Case}

@[simp] theorem strip_state (c : Case) (a : String) :
    ((strip c).lookup a).get!.state = (c.lookup a).get!.state := by
  induction c with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨name,s⟩ := p
    simp only [strip,List.map_cons,List.lookup_cons] at ih ⊢
    split <;> first | rfl | exact ih

theorem ordinary_strip (m : Model) (c : Case) :
    ordinaryMayCommit m (strip c) = ordinaryMayCommit m c := by
  have eq : portMayCommit m (strip c) = portMayCommit m c := by funext ep; simp [portMayCommit]
  simp [ordinaryMayCommit,eq]

theorem strip_slot (c : Case) (a : String) :
    ((strip c).lookup a).get! = { (c.lookup a).get! with age := 0 } := by
  induction c with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨name,s⟩ := p
    simp only [strip,List.map_cons,List.lookup_cons] at ih ⊢
    split <;> first | rfl | exact ih

theorem incoming_strip (m : Model) (c : Case) (e : Delivery) :
    Host.Incoming m (strip c) e ↔ Host.Incoming m c e := by
  have same : liveKeys (strip c) = liveKeys c := by
    simp [liveKeys,strip,List.flatMap_map]
  have off : offered m (strip c) = offered m c := by
    have eq (e : Edit) : e.inputs (m.roles.lookup e.role).get! ((strip c).lookup e.role).get! =
        e.inputs (m.roles.lookup e.role).get! (c.lookup e.role).get! := by
      rw [strip_slot]
      rfl
    simp [offered,eq]
  simp [Host.Incoming,off,same]

theorem advance_zero (m : Model) (c : Case) : Host.advance m c 0 = c := by
  unfold Host.advance
  conv => rhs; rw [← List.map_id c]
  apply List.map_congr_left
  intro p _
  simp only [Host.tick]; split <;> simp

def Allowed (m : Model) (c : Case) (d : Nat) (e : Delivery) : Prop :=
  match firstDue m (Host.advance m c d) with
  | none => Host.Incoming m c e
  | some a => e = (a,⟨"after",[]⟩)

theorem choices (m : Model) (c : Case) (d : Nat) (e : Delivery) :
    Allowed m c d e ↔ ∃ g, (e,g) ∈ entries m (strip c) ∧ Sat g (advance (age c) d) := by
  let ds := timers m (strip c)
  have name (i) (hi : i < c.length) :
      (strip c)[i]!.1 = (Host.advance m c d)[i]!.1 := by
    rw [entry _ _ _ _ hi, getElem!_pos (strip c) i (by simpa using hi)]
    unfold strip
    rw [List.getElem_map,getElem!_pos c i hi]
    simp only [Host.tick]; split <;> rfl
  constructor
  · intro h
    unfold Allowed at h
    split at h
    · rename_i due
      refine ⟨ready ds,List.mem_append_left _ (List.mem_map.mpr ⟨e,?_,rfl⟩),
        (ready_at m c d).mpr due⟩
      exact inputs_iff.mpr ⟨(incoming_strip m c e).mpr h,rfl⟩
    · rename_i a due
      obtain ⟨i,win,rfl⟩ := (due_some m _ a).mp due
      have hi : i < c.length := by simpa [Host.advance] using win.1
      cases eq : period m c[i]! with
      | none =>
        have pos := win.2.1
        rw [entry _ _ _ _ hi,tick_lag,eq] at pos
        exact (Nat.lt_irrefl 0 pos).elim
      | some k =>
        refine ⟨_,List.mem_append_right _ (List.mem_map.mpr
          ⟨_,(timer_iff m c _).mpr ⟨i,k,hi,eq,rfl⟩,?_⟩),(expiry_at m c d i k hi eq).mpr win⟩
        simp only [Nat.add_sub_cancel,name _ hi,h]
  · rintro ⟨g,mem,sat⟩
    unfold Allowed
    rcases List.mem_append.mp mem with ordinary | forced
    · obtain ⟨e',hm,eq⟩ := List.mem_map.mp ordinary
      cases eq
      rw [(ready_at m c d).mp sat]
      exact (incoming_strip m c _).mp (inputs_iff.mp hm).1
    · obtain ⟨t,mem,eq⟩ := List.mem_map.mp forced
      obtain ⟨i,k,hi,hk,rfl⟩ := (timer_iff m c _).mp mem
      cases eq
      have win := (expiry_at m c d i k hi hk).mp sat
      rw [(due_some m _ _).mpr ⟨i,win,rfl⟩]
      simp only [Nat.add_sub_cancel,name _ hi]

def Window (m : Model) (c : Case) (d : Nat) :=
  d = 0 ∨ firstDue m c = none ∧ d ≤ Clock.horizon (deadlines m c)

theorem window_iff (m : Model) (c : Case) (d : Nat) :
    (d = 0 ∨ Sat (ready (timers m (strip c))) (age c) ∧
      ∃ b ∈ limits (timers m (strip c)), b.holds (advance (age c) d)) ↔ Window m c d := by
  by_cases zero : d = 0
  · simp [Window,zero]
  · rw [Window,ready_now,within m c d (by omega)]

variable {p : Population} {i : Nat}

@[simp] theorem flat_size (p : Population) : (flat p).size = p.size := by simp [flat]

@[simp] theorem flat_get (p : Population) (i : Nat) : (flat p)[i]! = strip p[i]! := by
  by_cases hi : i < p.size
  · simp [flat, getElem!_pos p i hi, getElem!_pos (p.map strip) i (by simpa using hi)]
  · rw [getElem!_neg _ _ (by simpa using hi),getElem!_neg p i hi]
    rfl

theorem active_get (m : Model) (p : Population) (i : Nat) (hi : i < p.size) :
    ((flat p).map (timers m))[i]! = timers m (strip p[i]!) := by
  rw [← flat_get,getElem!_pos _ _ (by simpa using hi),Array.getElem_map,
      getElem!_pos (flat p) i (by simpa using hi)]

def Access (m : Model) (p : Population) (i : Nat) :=
  Host.lock m p = none ∨ Host.lock m p = some i

theorem clear_iff (m : Model) (p : Population) (k : Nat) (le : k ≤ p.size) :
    Holds (clear ((flat p).map (timers m)) k) (System.ages p) ↔
      ∀ j < k, firstDue m p[j]! = none := by
  unfold Holds clear
  constructor
  · intro h j hj
    have sat := h _ (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩)
    simpa only [active_get m p j (by omega),System.ages,ready_now] using sat
  · intro h t ht
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
    have hlt := List.mem_range.mp hj
    simpa only [active_get m p j (by omega),System.ages,ready_now] using h j hlt

theorem unlocked (m : Model) (p : Population) :
    Host.lock m p = none ↔ ∀ j < p.size, firstDue m p[j]! = none := by
  rw [Host.lock,Array.findIdx?_eq_none_iff]
  constructor
  · intro h j hj
    rw [getElem!_pos p j hj]
    simpa using h _ (Array.getElem_mem hj)
  · intro h c hc
    obtain ⟨j,hj,rfl⟩ := Array.mem_iff_getElem.mp hc
    simpa [getElem!_pos p j hj] using h j hj

theorem locked (m : Model) (p : Population) (i : Nat) :
    Host.lock m p = some i ↔ i < p.size ∧ firstDue m p[i]! ≠ none ∧
      ∀ j < i, firstDue m p[j]! = none := by
  rw [Host.lock,Array.findIdx?_eq_some_iff_getElem]
  constructor
  · rintro ⟨hi,due,prior⟩
    refine ⟨hi,by simpa [getElem!_pos p i hi,Option.isSome_iff_ne_none] using due,?_⟩
    intro j hj
    simpa [getElem!_pos p j (by omega)] using prior j hj
  · rintro ⟨hi,due,prior⟩
    refine ⟨hi,by simpa [getElem!_pos p i hi,Option.isSome_iff_ne_none] using due,?_⟩
    intro j hj
    simpa [getElem!_pos p j (by omega)] using prior j hj

theorem access_iff (m : Model) (p : Population) (i n : Nat) (hi : i < p.size) :
    Member (access n ((flat p).map (timers m)) i) (System.ages p) ↔ Access m p i := by
  simp only [access,Array.size_map,flat_size]
  split
  · rename_i h
    simp only [member_cons,holds_nil,true_or,Access]
    cases eq : Host.lock m p with
    | none => simp
    | some j =>
      obtain ⟨hj,due,_⟩ := (locked ..).mp eq
      rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h j (List.mem_range.mpr hj)) with same|empty
      · simp [eq_of_beq same]
      · rw [active_get m p j hj] at empty
        apply False.elim
        apply due
        rw [← ready_now,List.isEmpty_iff.mp empty]
        simp [ready,Sat]
  rw [member_cons,World.subtract_iff,clear_iff m p _ (Nat.le_refl _),clear_iff m p i (Nat.le_of_lt hi),
    holds_cons,active_get m p i hi,iff_true_intro (holds_nil _),and_true,Access,unlocked,locked]
  change _ ∨ _ ∧ ¬Sat _ (age p[i]!) ↔ _
  rw [ready_now]
  grind

theorem permitted {a : Host.Attempt} (wide : dense m) (h : Host.Permitted m p a) :
    a.index < p.size ∧ Access m p a.index ∧ ∃ d, Window m p[a.index]! d ∧
      a.sampled = Host.advance m p[a.index]! d ∧ Allowed m p[a.index]! d a.input := by
  unfold Host.Permitted at h
  dsimp only at h
  split at h
  · rename_i j lock
    obtain ⟨idx,sample,name,due,event⟩ := h
    have own : Host.lock m p = some a.index := by rwa [idx]
    exact ⟨((locked ..).mp own).1,.inr own,0,.inl rfl,by rw [advance_zero,sample],
      by simp [Allowed,advance_zero,due,event]⟩
  · rename_i free
    obtain ⟨hi,dt,sampled,event⟩ := h
    refine ⟨hi,.inl free,_,.inr ⟨(unlocked ..).mp free _ hi,sample_le wide _ dt⟩,sampled.symm,?_⟩
    rw [Host.firstDue_delay] at event
    unfold Allowed
    unfold Host.atDelay at event
    split at event <;> rename_i eq <;> rw [eq] <;> exact event

theorem permit_of_window (wide : dense m) {d : Nat} {e : Delivery}
    (hi : i < p.size) (gate : Access m p i)
    (win : Window m p[i]! d) (allow : Allowed m p[i]! d e)
    (eligible : firstDue m (Host.advance m p[i]! d) = none → ordinaryMayCommit m p[i]!) :
    Host.Permitted m p ⟨i, Host.advance m p[i]! d, e⟩ := by
  have le : d ≤ Clock.horizon (deadlines m p[i]!) := by
    rcases win with rfl | h
    · exact Nat.zero_le _
    · exact h.2
  rcases gate with free | own
  · simp only [Host.Permitted,free]
    refine ⟨hi,d,fixed_delay wide le eligible,?_⟩
    unfold Allowed at allow
    split at allow <;> rename_i eq <;> rw [eq] <;> exact allow
  · have due := ((locked ..).mp own).2.1
    have zero : d = 0 := by rcases win with h|h; exact h; exact (due h.1).elim
    subst d
    obtain ⟨name,eq⟩ := Option.ne_none_iff_exists'.mp due
    simp [Allowed,advance_zero,eq] at allow
    simp [Host.Permitted,own,advance_zero,eq,allow]

end Fox.Flow.Zone
