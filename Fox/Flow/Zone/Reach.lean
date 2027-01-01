import Fox.Flow.Zone.Composition

/- Reachability from fresh can be checked column by column. Replay every
   local trace that ends without a backlog first. At most one other trace
   can be scheduled, and it must come last. -/
namespace Fox.Flow.Zone.Independent

variable {m : Model} {cs : Array Control} {n i : Nat} {p q : Population}

def fresh (m : Model) : Case := (initial m 1)[0]!

theorem initial_get (m : Model) (hi : i < n) :
    (initial m n)[i]! = fresh m := by
  rw [getElem!_pos _ i (by simpa [initial] using hi)]
  simp [initial,fresh]

theorem fresh_ready (m : Model) : firstDue m (fresh m) = none := by
  simp [fresh,initial,due_none]
  intro j hj
  rw [List.getElem?_eq_getElem hj]
  simp [lag,overdue]

theorem replay (sep : Local m) (hp : Host.Reachable m n p)
    (hi : i < p.size) (new : p[i]! = fresh m) (clear : ClearExcept m p i)
    (hq : Host.Reachable m 1 q) :
    ∃ c, q = #[c] ∧ Host.Reachable m n (p.set! i c) := by
  induction hq with
  | initial =>
    have same : p.set! i (fresh m) = p := by
      apply Array.ext
      · simp
      intro j hj hj'
      rw [← getElem!_pos (p.set! i (fresh m)) j hj, set_get _ hj', ← getElem!_pos p j hj']
      split
      · subst j; exact new.symm
      rfl
    exact ⟨fresh m,rfl,same.symm ▸ hp⟩
  | @next x y _ step ih =>
    obtain ⟨c,rfl,active⟩ := ih
    obtain ⟨t,rfl⟩ := single sep step
    refine ⟨t,rfl,active.next ((steps sep).mpr ⟨i,by simpa using hi,?_,t,?_,?_⟩)⟩
    · apply (gate (by simpa using hi) (factors sep active).exclusive).mpr
      intro j hj ne
      rw [set_get _ (show j < p.size by simpa using hj),ite_eq_right (Ne.symm ne)]
      exact clear _ (by simpa using hj) ne
    · rwa [set_get _ hi,ite_eq_left rfl]
    · apply Array.ext
      · simp
      intro j hj hk
      have h : j < p.size := by simpa using hk
      rw [← getElem!_pos ((p.set! i c).set! i t) j hj,← getElem!_pos (p.set! i t) j hk,set_get _ (by simpa using h),set_get _ h,set_get _ h]
      split <;> rfl

def Possible (m : Model) (n : Nat) (P : Population → Prop) := ∃ p, Host.Reachable m n p ∧ P p

def Can (s : System) (x : Sets) := Possible s.model 1 (s.Mem x)

theorem one_case (sep : Local m) (hp : Host.Reachable m 1 p) : ∃ c, p = #[c] := by
  cases hp with
  | initial => exact ⟨_,rfl⟩
  | next hp step =>
    obtain ⟨i,hi,_,t,_,rfl⟩ := (steps sep).mp step
    have size := (factors sep hp).size
    obtain rfl : i = 0 := by omega
    exact ⟨t,by
      apply Array.ext
      · simp [size]
      intro j hj hk
      have eq : j = 0 := by simpa using hk
      subst j
      simp⟩

def requirement (s : System) (x : Rect n) (last j : Fin n) :=
  if j = last then x j else intersection s.model.roles.length (x j) (available s)

theorem requirement_iff (sep : Local m) (h : valid m cs 1) (x : Rect n) (last j : Fin n) :
    Can (system m cs) (requirement (system m cs) x last j) ↔
      ∃ c, Host.Reachable m 1 #[c] ∧ (system m cs).Mem (x j) #[c] ∧
        (j ≠ last → firstDue m c = none) := by
  have eq (c) (hp : Host.Reachable m 1 #[c]) :
      (system m cs).Mem (requirement (system m cs) x last j) #[c] ↔
        (system m cs).Mem (x j) #[c] ∧ (j ≠ last → firstDue m c = none) := by
    unfold requirement
    split
    · rename_i e; simp [e]
    · rename_i e
      rw [System.intersection_iff,available_iff h hp] <;> simp [e]
  constructor
  · rintro ⟨q,hq,mem⟩
    obtain ⟨c,rfl⟩ := one_case sep hq
    exact ⟨c,hq,(eq c hq).mp mem⟩
  · rintro ⟨c,hc,rest⟩
    exact ⟨#[c],hc,(eq c hc).mpr rest⟩

theorem assemble (sep : Local m) (last : Fin n) (target : Fin n → Case)
    (can : ∀ i, Host.Reachable m 1 #[target i])
    (clear : ∀ i, i ≠ last → firstDue m (target i) = none) :
    ∃ p, Host.Reachable m n p ∧ ∀ j : Fin n, p[j.val]! = target j := by
  have fill (js : List (Fin n)) : ∃ p, Host.Reachable m n p ∧
      ∀ j : Fin n, p[j.val]! = if j ∈ js ∧ j ≠ last then target j else fresh m := by
    induction js with
    | nil =>
      exact ⟨_,.initial,fun j => by simp only [initial_get m j.isLt,List.not_mem_nil,false_and,↓reduceIte]⟩
    | cons i js ih =>
      obtain ⟨p,hp,state⟩ := ih
      have size := (factors sep hp).size
      by_cases skip : i ∈ js ∨ i = last
      · refine ⟨p,hp,fun j => ?_⟩
        simp only [state,List.mem_cons]
        split <;> split <;> grind
      have hi : i.val < p.size := by rw [size]; exact i.isLt
      have free : ClearExcept m p i.val := by
        intro j hj _
        let k : Fin n := ⟨j,by rwa [← size]⟩
        rw [state k]
        split
        · rename_i h; exact clear _ h.2
        exact fresh_ready _
      have new : p[i.val]! = fresh m := by rw [state,ite_eq_right (by grind)]
      obtain ⟨t,eq,step⟩ := replay sep hp hi new free (can i)
      have same : target i = t := by simpa using eq
      subst t
      refine ⟨_,step,fun j => ?_⟩
      rw [set_get _ (show j.val < p.size by rw [size]; exact j.isLt),state]
      by_cases eq : i = j
      · subst j; simp [show i ≠ last by grind]
      · simp [Ne.symm eq,show i.val ≠ j.val from fun e => eq (Fin.ext e)]
  obtain ⟨p,hp,state⟩ := fill (List.finRange n)
  simp only [List.mem_finRange,true_and] at state
  have size := (factors sep hp).size
  have free : ClearExcept m p last.val := by
    intro j hj ne
    let k : Fin n := ⟨j,by rwa [← size]⟩
    have diff : k ≠ last := fun e => ne (congrArg Fin.val e)
    rw [state k,ite_eq_left diff]
    exact clear _ diff
  have new : p[last.val]! = fresh m := by simp [state last]
  obtain ⟨t,eq,step⟩ := replay sep hp (by rw [size]; exact last.isLt) new free (can last)
  have same : target last = t := by simpa using eq
  subst t
  refine ⟨_,step,fun j => ?_⟩
  rw [set_get _ (show j.val < p.size by rw [size]; exact j.isLt),state]
  by_cases eq : last = j
  · subst j; simp
  simp [Ne.symm eq,show last.val ≠ j.val from fun e => eq (Fin.ext e)]

theorem possible_iff (sep : Local m) (h : valid m cs 1) (pos : 0 < n) (x : Rect n) :
    Possible m n (Accept (system m cs) x) ↔
      ∃ last : Fin n, ∀ j, Can (system m cs) (requirement (system m cs) x last j) := by
  simp only [requirement_iff sep h]
  constructor
  · rintro ⟨p,hp,hx⟩
    have f := factors sep hp
    have lt (j : Fin n) : j.val < p.size := by rw [f.size]; exact j.isLt
    have free : ∃ i : Fin n, ClearExcept m p i.val := by
      cases eq : Host.lock m p with
      | none => exact ⟨⟨0,pos⟩,fun j hj _ => (unlocked ..).mp eq _ hj⟩
      | some i =>
        have hi := ((locked ..).mp eq).1
        exact ⟨⟨i,by rwa [← f.size]⟩,(gate hi f.exclusive).mp (.inr eq)⟩
    obtain ⟨last,ready⟩ := free
    exact ⟨last,fun j => ⟨_,f.each _ (lt j),hx j,fun ne =>
      ready j.val (lt j) (fun eq => ne (Fin.ext eq))⟩⟩
  · rintro ⟨last,can⟩
    let target := fun j => (can j).choose
    obtain ⟨p,hp,state⟩ := assemble sep last target
      (fun j => (can j).choose_spec.1) (fun j => (can j).choose_spec.2.2)
    refine ⟨p,hp,fun j => ?_⟩
    rw [state]
    exact (can j).choose_spec.2.1

theorem until_iff {P : Population → Prop} :
    Solver.Until m false (fun _ => True) P (initial m n) ↔ Possible m n P := by
  constructor
  · rintro ⟨u,walk,k,mem,_⟩
    have reach (i : Nat) : Host.Reachable m n (u i) := by
      induction i with
      | zero => rw [walk.1]; exact .initial
      | succ i ih => exact Solver.reach ih (walk.2 i)
    exact ⟨_,reach k,mem⟩
  · rintro ⟨p,hp,mem⟩
    have go : Solver.Until m false (fun _ => True) P p →
        Solver.Until m false (fun _ => True) P (initial m n) := by
      clear mem
      induction hp with
      | initial => exact id
      | next _ step ih => exact fun hh => ih (Solver.later trivial ⟨_,.inl step,hh⟩)
    exact go (Solver.now mem)

end Fox.Flow.Zone.Independent
