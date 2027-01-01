import Fox.Flow.Zone.Dispatch

namespace Fox.Flow.Zone

variable {plan : Plan} {m : Model} {cs : Array Control} {p : Population} {n i d : Nat} {e : Delivery}

theorem checked_iff (m : Model) (c : Case) (b : Batch) (d : Nat) :
    Sat (deadlinesGuard m (strip c) b) (advance (age c) d) ↔
      onTime m (Host.advance m c d) b.watch := by
  have item j k (mem : (j,k) ∈ watched m (strip c) b.watch) :
      (Host.advance m c d)[j]!.2.age = c[j]!.2.age + d := by
    unfold watched at mem
    split at mem
    · contradiction
    obtain ⟨j',hj,eq⟩ := List.mem_filterMap.mp mem
    split at eq
    · obtain ⟨_,hk,h⟩ := Option.map_eq_some_iff.mp eq
      cases h
      have hi : j < c.length := by simpa using List.mem_range.mp hj
      have same : period m (strip c)[j]! = period m c[j]! := by
        unfold strip
        rw [getElem!_pos _ _ (by simpa using hi),List.getElem_map,getElem!_pos c j hi]
        rfl
      rw [same] at hk
      rw [entry _ _ _ _ hi]
      simp [period] at hk
      simp [Host.tick,hk]
    · contradiction
  simp only [onTime,strip_advance,List.all_eq_true,Sat,deadlinesGuard,List.mem_map]
  constructor
  · intro h t ht
    obtain ⟨j,k⟩ := t
    have := h _ ⟨(j,k),ht,rfl⟩
    simp only [Bound.holds,advance,age,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel] at this
    simp only [item j k ht,decide_eq_true_eq]
    omega
  · rintro h _ ⟨⟨j,k⟩,ht,rfl⟩
    specialize h (j,k) ht
    simp only [item j k ht,decide_eq_true_eq] at h
    simp only [Bound.holds,advance,age,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
    omega

theorem batch_eq (wide : dense m) (allow : Allowed m p[i]! d e) :
    batch m p i (Host.advance m p[i]! d) e =
      match decision m (flat p) i e with
      | .error msg => .error msg
      | .ok none => .ok none
      | .ok (some b) =>
        if onTime m (Host.advance m p[i]! d) b.watch then
          .ok (some {b with population := applyBatch m p i (Host.advance m p[i]! d) b})
        else .error "delivery to overdue participant" := by
  let t := Host.advance m p[i]! d
  have permitted : e.2.tag == "after" || (firstDue m t).isNone := by
    unfold Allowed at allow
    split at allow
    · rename_i due; simp [t,due]
    · simp [allow]
  have same : closedPort m (flat p)[i]! (e.1,e.2.tag) = closedPort m t (e.1,e.2.tag) := by
    have fact (u : Case) : closedPort m (strip u) (e.1,e.2.tag) = closedPort m u (e.1,e.2.tag) := by
      simp [closedPort]
    simpa only [flat_get,t,strip_advance] using fact t
  have set : (flat p).set! i (strip t) = flat p := by
    rw [show strip t = (flat p)[i]! by simp [t],Array.set!_eq_setIfInBounds]
    apply Array.ext
    · simp
    intro j h k
    rw [Array.getElem_setIfInBounds]
    split
    · subst j; exact getElem!_pos (flat p) i k
    · rfl
  change batch m p i t e = _
  rw [batch]
  split
  · rename_i h
    simp only [decision,same,h,↓reduceIte]
  · rw [ite_eq_left (by rw [wide, Bool.true_and]; exact permitted),set]
    cases dec : decision m (flat p) i e with
    | error => rfl
    | ok r => cases r <;> rfl

theorem row (h : valid m cs n plan) (hc : known cs p) :
    ∃ r, cs[locate cs p]? = some r ∧ r.slots = p ∧ validRow m cs plan r := by
  have eq := of_decide_eq_true hc
  obtain ⟨r,hr,same⟩ := Option.map_eq_some_iff.mp eq
  obtain ⟨hi,rfl⟩ := Array.getElem?_eq_some_iff.mp hr
  exact ⟨_,Array.getElem?_eq_getElem hi,same,(valid_parts h).2.2 _ hi⟩

theorem row_parts {r : Control} (h : validRow m cs plan r) :
    r.active = r.slots.map (timers m) ∧
    (∀ i < r.slots.size, eligible m r.slots i) ∧
    (∀ t ∈ moves m r.slots, known cs (canonical plan t.target)) ∧
    r.edges = ((moves m r.slots).map (edge cs plan)).eraseDups := by
  simp only [validRow,checkRow,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,and_assoc] at h
  exact h

theorem enabled (h : valid m cs n plan) (hc : known cs (flat p)) (hi : i < p.size)
    (allow : Allowed m p[i]! d e) (notRefused : decision m (flat p) i e ≠ .ok none)
    (due : firstDue m (Host.advance m p[i]! d) = none) : ordinaryMayCommit m p[i]! := by
  obtain ⟨r,_,same,hr⟩ := row h hc
  have ok := (row_parts hr).2.1
  rw [same,flat_size] at ok
  specialize ok i hi
  simp only [eligible,flat_get,ordinary_strip,Bool.or_eq_true,List.all_eq_true] at ok
  rcases ok with yes | no
  · exact yes
  unfold Allowed at allow
  rw [due] at allow
  have inlet := (incoming_strip m _ e).mpr allow
  specialize no e (inputs_iff.mpr ⟨inlet,rfl⟩)
  split at no
  · contradiction
  · contradiction

theorem mem_moves (m : Model) (p : Population) (t : Move) :
    t ∈ moves m p ↔ ∃ i < p.size, ∃ e g b, (e,g) ∈ entries m p[i]! ∧
      decision m p i e = .ok (some b) ∧ move m p i g b = t := by
  simp only [moves,List.mem_flatMap,List.mem_range,List.mem_filterMap]
  constructor
  · rintro ⟨i,hi,⟨e,g⟩,mem,h⟩
    dsimp only at h
    split at h
    · rename_i b eq
      exact ⟨i,hi,e,g,b,mem,eq,Option.some.inj h⟩
    · contradiction
  · rintro ⟨i,hi,e,g,b,mem,eq,rfl⟩
    exact ⟨i,hi,(e,g),mem,by simp [eq]⟩

@[simp] theorem strip_stamp (m : Model) (c t : Case) (reset : List String) :
    strip (stamp m c t reset) = strip t := by
  apply List.ext_getElem
  · simp [strip,stamp]
  · intro j h k
    simp [strip,stamp]

theorem stamped_age (m : Model) (c t : Case) (reset : List String) (d : Nat) :
    age (stamp m (Host.advance m c d) t reset) =
      advance (age c) d ∘ (fun j => if (retained m (strip c) t reset).contains j then j else 0) := by
  let keep := retained m (strip c) t reset
  have info (j : Nat) (h : keep.contains (j+1)) :
      j < t.length ∧ j < c.length ∧ (period m c[j]!).isSome := by
    obtain ⟨i,hi,eq⟩ := List.mem_filterMap.mp (List.contains_iff_mem.mp h)
    split at eq
    · rename_i ok
      cases eq
      simp only [Bool.and_eq_true,decide_eq_true_eq,strip_length] at ok
      have hj := ok.1.1
      refine ⟨List.mem_range.mp hi,hj,?_⟩
      have same : period m (strip c)[j]! = period m c[j]! := by
        unfold strip
        rw [getElem!_pos _ _ (by simpa using hj),List.getElem_map,getElem!_pos c j hj]
        rfl
      rw [← same]
      exact ok.1.2
    · contradiction
  funext j
  cases j with
  | zero =>
    simp only [Function.comp_apply,age,advance,↓reduceIte]
    split <;> rfl
  | succ j =>
    simp only [Function.comp_apply,age,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
    by_cases hj : j < t.length
    · unfold stamp
      simp only [strip_advance,List.getElem!_eq_getElem?_getD,List.getElem?_mapIdx,
        List.getElem?_eq_getElem hj,Option.map_some,Option.getD_some]
      by_cases h : keep.contains (j+1)
      · obtain ⟨_,hc,active⟩ := info j h
        have tick : (Host.advance m c d)[j]!.2.age = c[j]!.2.age + d := by
          rw [entry _ _ _ _ hc]
          simp only [Host.tick]
          split
          · rfl
          · rename_i off
            exact (off active).elim
        simp only [keep,List.contains_iff_mem] at h
        simp only [List.getElem!_eq_getElem?_getD] at tick
        simp [h,tick,advance,age]
      · simp only [keep,List.contains_iff_mem] at h
        simp [h,advance,age]
    · have h : ¬keep.contains (j+1) := fun member => hj (info j member).1
      simp only [keep,List.contains_iff_mem] at h
      rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_none (by simpa [stamp] using Nat.le_of_not_gt hj)]
      simp [h,advance,age]
      rfl

theorem flat_batch (m : Model) (p : Population) (i : Nat) (c : Case) (b : Batch) :
    flat (applyBatch m p i c b) = (flat p).set! i (strip b.population[0]!) := by
  simp only [flat,applyBatch,Array.set!_eq_setIfInBounds,Array.map_setIfInBounds,strip_stamp]

theorem ages_batch (m : Model) (hi : i < p.size) (b : Batch) (d : Nat) :
    System.ages (applyBatch m p i (Host.advance m p[i]! d) b) =
      replaceAt (System.ages p) i (advance (age p[i]!) d ∘
        (fun j => if (retained m (strip p[i]!) b.population[0]! b.reset).contains j then j else 0)) := by
  funext j
  simp only [System.ages,replaceAt,applyBatch,Array.set!_eq_setIfInBounds,
    Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds]
  by_cases eq : i = j
  · subst j
    simp only [hi,↓reduceIte,Option.getD_some,stamped_age]
  · simp [eq,Ne.symm eq]

-- The result predicate can observe every record, stack, credit and age.
-- Quantifying over it lets the same simulation prove closure and CTL steps.
theorem step_iff (h : valid m cs n plan) (hc : known cs (flat p)) (post : Population → Clocks → Prop) :
    (∃ q, Host.Step m p q ∧ post (flat q) (System.ages q)) ↔
      ∃ t ∈ moves m (flat p), Access m p t.index ∧ ∃ d, Window m p[t.index]! d ∧
        Sat t.guard (advance (age p[t.index]!) d) ∧
        post t.target (replaceAt (System.ages p) t.index
          (advance (age p[t.index]!) d ∘ (fun j => if t.retain.contains j then j else 0))) := by
  have wide := (valid_parts h).1
  constructor
  · rintro ⟨q,⟨a,ok,b,hb,rfl⟩,result⟩
    obtain ⟨hi,gate,d,win,sampled,allow⟩ := permitted wide ok
    rw [sampled,batch_eq wide allow] at hb
    obtain ⟨g,mem,sat⟩ := (choices m _ d a.input).mp allow
    split at hb
    · contradiction
    · cases hb
    · rename_i out he
      split at hb
      · rename_i safe
        cases hb
        refine ⟨_,(mem_moves ..).mpr ⟨a.index,by simpa using hi,a.input,g,out,by simpa using mem,he,rfl⟩,
          gate,d,win,?_,?_⟩
        · simpa only [move,sat_append,flat_get,checked_iff] using And.intro sat safe
        · rw [flat_batch,ages_batch m hi] at result
          simpa only [move,flat_get] using result
      · contradiction
  · rintro ⟨t,mt,gate,d,win,sat,result⟩
    obtain ⟨i,hi,e,g,b,mem,dec,rfl⟩ := (mem_moves ..).mp mt
    rw [flat_size] at hi
    rw [flat_get] at mem
    simp only [move,sat_append,flat_get,checked_iff] at sat result
    have allow := (choices m _ d e).mpr ⟨g,mem,sat.1⟩
    have ok := permit_of_window wide hi gate win allow (enabled h hc hi allow (by rw [dec]; simp))
    refine ⟨_,⟨_,ok,⟨applyBatch m p i (Host.advance m p[i]! d) b,b.work,b.reset,b.watch⟩,?_,rfl⟩,?_⟩
    · simp only [batch_eq wide allow,dec,sat.2,↓reduceIte]
    · rw [flat_batch,ages_batch m hi]
      exact result

theorem destination (h : valid m cs n plan) (hc : known cs (flat p)) {q : Population}
    (step : Host.Step m p q) : known cs (canonical plan (flat q)) := by
  obtain ⟨t,mt,_,_,_,_,eq⟩ := (step_iff h hc (fun z _ => z = flat q)).mp ⟨q,step,rfl⟩
  obtain ⟨_,_,same,hr⟩ := row h hc
  have destinations := (row_parts hr).2.2.1
  rw [same] at destinations
  exact eq ▸ destinations _ mt

theorem reached (h : valid m cs n) (hp : Host.Reachable m n p) : known cs (flat p) := by
  induction hp with
  | initial => exact (valid_parts h).2.1
  | @next x y _ step ih => exact destination h ih step

theorem age_domain (ds : Array Timers) (p : Population) :
    Member [nonnegative ds] (System.ages p) := by
  refine ⟨_,List.mem_singleton_self _,?_⟩
  intro t ht b hb
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hb
  simp only [Bound.holds,System.ages,age,↓reduceIte]
  split <;> omega

theorem full_at (m : Model) (n : Nat) {i : Nat} {r : Control} (hi : cs[i]? = some r) :
    (system m cs n).full[i]? = some [nonnegative r.active] := by simp [system,Array.getElem?_map,hi]

theorem domain_at (h : valid m cs n plan) (hc : known cs (flat p)) :
    (system m cs n).Mem (system m cs n).full p := by
  obtain ⟨_,hi,_⟩ := row h hc
  change Member ((system m cs n).full[locate cs (flat p)]?.getD []) _
  rw [full_at m n hi]
  exact age_domain ..

theorem full_mem (h : valid m cs n) (hp : Host.Reachable m n p) :
    (system m cs n).Mem (system m cs n).full p := domain_at h (reached h hp)

def aligned (plan : Plan) (cs : Array Control) (x : Sets) (q : Population) (v : Clocks) :=
  Member (x[locate cs (canonical plan q)]?.getD []) (v ∘ source (orderFor plan q))

theorem pred_at (h : valid m cs n plan) (hc : known cs (flat p)) (x : Sets) :
    (system m cs n).Mem (predecessors m.roles.length cs (system m cs n).full x) p ↔
      ∃ q, Host.Step m p q ∧ aligned plan cs x (flat q) (System.ages q) := by
  obtain ⟨r,hi,same,hr⟩ := row h hc
  obtain ⟨active,_,_,edges⟩ := row_parts hr
  rw [same] at active edges
  change Member ((predecessors _ cs _ x)[locate cs (flat p)]?.getD []) (System.ages p) ↔ _
  rw [predecessors_iff hi (full_at m n hi),and_iff_right (age_domain ..),edges,active]
  refine Iff.trans ?_ (step_iff h hc (aligned plan cs x)).symm
  simp only [List.mem_eraseDups,List.mem_map]
  constructor
  · rintro ⟨_,⟨t,mt,rfl⟩,gate,d,w,sat,mem⟩
    have lt : t.index < p.size := by
      obtain ⟨i,lt,_,_,_,_,_,rfl⟩ := (mem_moves ..).mp mt
      simpa [move] using lt
    simp only [edge,edgeAt,active_get m p _ lt] at w
    exact ⟨t,mt,(access_iff m p _ _ lt).mp gate,d,(window_iff ..).mp w,sat,mem⟩
  · rintro ⟨t,mt,gate,d,w,sat,mem⟩
    have lt : t.index < p.size := by
      obtain ⟨i,lt,_,_,_,_,_,rfl⟩ := (mem_moves ..).mp mt
      simpa [move] using lt
    refine ⟨_,⟨t,mt,rfl⟩,(access_iff m p _ _ lt).mpr gate,d,?_,sat,mem⟩
    simp only [edge,edgeAt,active_get m p _ lt]
    exact (window_iff ..).mpr w

theorem pred_exact (h : valid m cs n) (hp : Host.Reachable m n p) (x : Sets) :
    (system m cs n).Mem (predecessors m.roles.length cs (system m cs n).full x) p ↔
      ∃ q, Host.Step m p q ∧ (system m cs n).Mem x q := by
  have step := pred_at h (reached h hp) x
  simp only [aligned,show ∀ z, orderFor none z = #[] from fun _ => rfl,source_empty,Function.comp_id,
    show ∀ z, canonical none z = z from fun _ => rfl] at step
  exact step

theorem stuck_exact (h : valid m cs n) (hp : Host.Reachable m n p) :
    (system m cs n).Mem (system m cs n).stuck p ↔ Host.Stuck m p := by
  let s := system m cs n
  change s.Mem (diff _ s.full (predecessors _ cs s.full s.full)) p ↔ _
  rw [System.diff_iff, and_iff_right (full_mem h hp),pred_exact h hp]
  exact ⟨fun no ⟨q,e⟩ => no ⟨q,e,full_mem h (hp.next e)⟩,
    fun halt ⟨q,e,_⟩ => halt ⟨q,e⟩⟩

theorem reads_strip (m : Model) (p : Population) (a : Observation) :
    reads m (flat p) true a = reads m p true a := by
  have same (u : Case) : m.finished (strip u) = m.finished u := by
    simp [Model.finished,strip,List.all_map,Function.comp_def]
  have all : (flat p).all m.finished = p.all m.finished := by
    have eq : m.finished ∘ strip = m.finished := funext same
    rw [flat,Array.all_map,eq]
  cases a with
  | deadlock => simp only [reads,all]
  | finished idx => cases idx <;> simp only [reads,all,flat_get,same]
  | state k role tag => simp only [reads,flat_get,strip_state]

theorem atom_at (h : valid m cs n plan) (hc : known cs (flat p))
    (st : (system m cs n).Mem (system m cs n).stuck p ↔ Host.Stuck m p) (a : Observation) :
    (system m cs n).Mem ((system m cs n).solver.atom a) p ↔ Host.Atom m p a := by
  obtain ⟨r,hi,same,_⟩ := row h hc
  let s := system m cs n
  let i := locate cs (flat p)
  have lt : i < cs.size := (Array.getElem?_eq_some_iff.mp hi).choose
  have read : reads m cs[i]!.slots true a = reads m p true a := by
    simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,i,hi,Option.getD_some,same]
    exact reads_strip m p a
  have lookup : (s.solver.atom a)[i]? =
      some (if !reads m p true a then [] else if a == .deadlock then s.stuck[i]?.getD [] else s.full[i]?.getD []) := by
    change ((Array.range cs.size).map _)[i]? = _
    rw [Array.getElem?_map,Array.getElem?_range,ite_eq_left lt]
    exact congrArg (fun b => some (if !b then [] else if a == .deadlock then s.stuck[i]?.getD [] else s.full[i]?.getD [])) read
  have dom := domain_at h hc
  change Member (s.stuck[i]?.getD []) (System.ages p) ↔ _ at st
  change Member (s.full[i]?.getD []) (System.ages p) at dom
  change Member ((s.solver.atom a)[i]?.getD []) (System.ages p) ↔ _
  rw [lookup]
  simp only [Option.getD_some]
  cases a with
  | deadlock =>
    simp only [Host.Atom,reads,Bool.true_and,beq_self_eq_true,↓reduceIte]
    cases eq : (p : Population).all m.finished <;> simp [st]
  | finished idx =>
    split <;> cases idx <;> simp_all [Host.Atom,reads]
  | state k role tag =>
    split <;> simp_all [Host.Atom,reads]

theorem atom_exact (h : valid m cs n) (hp : Host.Reachable m n p) (a : Observation) :
    (system m cs n).Mem ((system m cs n).solver.atom a) p ↔ Host.Atom m p a :=
  atom_at h (reached h hp) (stuck_exact h hp) a

theorem adequate (h : valid m cs n) : (system m cs n).Adequate where
  domain := fun _ hp => full_mem h hp
  atom := fun _ hp a => atom_exact h hp a
  stuck := rfl
  step := fun _ hp x => pred_exact h hp x

end Fox.Flow.Zone
