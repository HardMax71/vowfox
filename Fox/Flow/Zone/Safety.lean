import Fox.Flow.Zone.Bridge

/- Faults are not refusals. Check whether a permitted attempt can fail
   at any reachable population, including those with no outgoing step. -/
namespace Fox.Flow.Zone

variable {m : Model} {cs : Array Control} {p : Population} {n i d : Nat} {e : Delivery}

theorem failure_iff (wide : dense m) (allow : Allowed m p[i]! d e)
    (g : Matrix) (sat : Sat g (advance (age p[i]!) d)) :
    (∃ f ∈ failures m (flat p) i e g, Sat f.guard (advance (age p[i]!) d)) ↔
      ∃ msg, batch m p i (Host.advance m p[i]! d) e = .error msg := by
  rw [batch_eq wide allow,failures]
  cases dec : decision m (flat p) i e with
  | error msg => simp [sat]
  | ok r =>
    cases r with
    | none => simp
    | some b =>
      simp only [flat_get,List.mem_map]
      split
      · rename_i safe
        have good := (checked_iff m _ b d).mpr safe
        constructor
        · rintro ⟨_,⟨t,mt,rfl⟩,h⟩
          exact ((flip_iff ..).mp ((sat_cons ..).mp h).1 (good t mt)).elim
        · simp
      · rename_i bad
        rw [← checked_iff] at bad
        simp only [Sat,Classical.not_forall] at bad
        obtain ⟨t,mt,ht⟩ := bad
        exact iff_of_true ⟨_,⟨t,mt,rfl⟩,(sat_cons ..).mpr ⟨(flip_iff ..).mpr ht,sat⟩⟩ ⟨_,rfl⟩

theorem error_at {plan : Plan} (h : valid m cs n plan) (hc : known cs (flat p)) :
    (system m cs n).Mem (system m cs n).errors p ↔
      ∃ a, Host.Permitted m p a ∧ ∃ msg, batch m p a.index a.sampled a.input = .error msg := by
  have wide := (valid_parts h).1
  obtain ⟨r,hr,same,valid⟩ := row h hc
  have active := (row_parts valid).1
  rw [same] at active
  change Member ((system m cs n).errors[locate cs (flat p)]?.getD []) _ ↔ _
  simp only [System.errors,System.matchingErrors,↓reduceIte,system,Array.getElem?_map,hr,Option.map_some,Option.getD_some,
    World.prune_iff,member_flatMap,permits_iff,active,same,faults,List.mem_flatMap,
    List.mem_range,flat_size,flat_get]
  constructor
  · rintro ⟨f,⟨i,hi,⟨e,g⟩,input,mem⟩,gate,d,w,sat,_⟩
    have parts : f.index = i ∧ Sat g (advance (age p[i]!) d) ∧ decision m (flat p) i e ≠ .ok none := by
      unfold failures at mem
      split at mem
      · rename_i msg eq
        obtain rfl := List.mem_singleton.mp mem
        exact ⟨rfl,sat,by rw [eq]; simp⟩
      · contradiction
      · rename_i b eq
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
        exact ⟨rfl,((sat_cons ..).mp sat).2,by rw [eq]; simp⟩
    rw [parts.1] at gate sat w
    rw [active_get m p _ hi] at w
    have allow := (choices m _ d e).mpr ⟨g,input,parts.2.1⟩
    exact ⟨_,permit_of_window wide hi ((access_iff m p i _ hi).mp gate) ((window_iff ..).mp w) allow
      (enabled h hc hi allow parts.2.2), (failure_iff wide allow g parts.2.1).mp ⟨f,mem,sat⟩⟩
  · rintro ⟨a,ok,msg,bad⟩
    obtain ⟨hi,gate,d,win,sampled,allow⟩ := permitted wide ok
    rw [sampled] at bad
    obtain ⟨g,input,sat⟩ := (choices m _ d a.input).mp allow
    obtain ⟨f,mem,broke⟩ := (failure_iff wide allow g sat).mpr ⟨msg,bad⟩
    have idx : f.index = a.index := by
      unfold failures at mem
      split at mem
      · obtain rfl := List.mem_singleton.mp mem; rfl
      · contradiction
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem; rfl
    refine ⟨f,⟨a.index,hi,(a.input,g),input,mem⟩,?_⟩
    rw [idx,active_get m p _ hi]
    exact ⟨(access_iff m p _ _ hi).mpr gate,d,(window_iff ..).mpr win,broke,holds_nil _⟩

theorem error_exact (h : valid m cs n) (hp : Host.Reachable m n p) :
    (system m cs n).Mem (system m cs n).errors p ↔
      ∃ a, Host.Permitted m p a ∧ ∃ msg, batch m p a.index a.sampled a.input = .error msg :=
  error_at h (reached h hp)

-- A backward fixed point includes its seed and every predecessor.
theorem System.closed {s : System} (ok : s.Adequate) {x y : Sets} {fuel : Nat}
    (eq : s.solver.iterate false s.full x fuel = some y) :
    (∀ p, Host.Reachable s.model s.count p → s.Mem x p → s.Mem y p) ∧
    (∀ p, Host.Reachable s.model s.count p → ∀ q, Host.Step s.model p q → s.Mem y q → s.Mem y p) := by
  induction fuel generalizing x with
  | zero => contradiction
  | succ k ih =>
    rw [Solver.iterate] at eq
    split at eq
    · rename_i sub
      cases eq
      refine ⟨fun _ _ h => h,?_⟩
      intro p hp q step mem
      apply ok.sound.subset _ _ sub p hp
      exact (ok.sound.meet p hp _ _).mpr ⟨ok.domain p hp,
        (ok.sound.step p hp false y).mpr ⟨q,.inl step,mem⟩⟩
    dsimp only at eq
    split at eq
    · obtain ⟨base,step⟩ := ih eq
      exact ⟨fun p hp hx => base p hp ((ok.sound.join p hp _ _).mpr (.inl hx)),step⟩
    · contradiction

theorem System.no_error {s : System} (ok : s.Adequate) (safe : s.safe = some true)
    (hp : Host.Reachable s.model s.count p) : ¬s.Mem s.errors p := by
  unfold System.safe System.excludes at safe
  dsimp only at safe
  split at safe
  · rename_i empty
    exact System.empty_of_all empty p
  · cases h : s.solver.iterate false s.full s.errors 64 with
    | none => simp [h] at safe
    | some y =>
      simp [h] at safe
      obtain ⟨base,step⟩ := System.closed ok h
      suffices ¬s.Mem y p from fun bad => this (base _ hp bad)
      induction hp with
      | initial => exact fun hm => Bool.eq_false_iff.mp safe ((s.contains_iff ..).mpr hm)
      | next reach edge ih => exact fun bad => ih (step _ reach _ edge bad)

theorem total (h : valid m cs n) (safe : (system m cs n).safe = some true)
    (hp : Host.Reachable m n p) : Host.Total m p := by
  intro a ha
  cases eq : batch m p a.index a.sampled a.input with
  | ok r => exact ⟨r,rfl⟩
  | error msg =>
    exact (System.no_error (adequate h) safe hp ((error_exact h hp).mpr ⟨a,ha,msg,eq⟩)).elim

end Fox.Flow.Zone
