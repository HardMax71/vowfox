import Fox.Flow.Zone.Safety

/- Without shared capacity a batch only reads the selected case. Cases
   still share the scheduler, which drains a backlog before any new work. -/
namespace Fox.Flow.Zone.Independent

variable {m : Model} {p q : Population} {n i : Nat} {c : Case} {e : Delivery}

structure Local (m : Model) : Prop where
  dense : Zone.dense m
  separate : m.capacities.isEmpty

def ClearExcept (m : Model) (p : Population) (i : Nat) :=
  ∀ j < p.size, j ≠ i → firstDue m p[j]! = none

def Exclusive (m : Model) (p : Population) :=
  ∀ i < p.size, firstDue m p[i]! ≠ none → ClearExcept m p i

theorem gate (hi : i < p.size) (ex : Exclusive m p) : Access m p i ↔ ClearExcept m p i := by
  constructor
  · rintro (free|own)
    · exact fun j hj _ => (unlocked ..).mp free j hj
    · exact ex i hi ((locked ..).mp own).2.1
  · intro clear
    by_cases h : firstDue m p[i]! = none
    · left
      apply (unlocked ..).mpr
      intro j hj
      by_cases eq : j = i
      · rwa [eq]
      exact clear j hj eq
    · exact .inr ((locked ..).mpr ⟨hi,h,fun j hj => clear j (by omega) (by omega)⟩)

theorem permission (hi : i < p.size) :
    Host.Permitted m p ⟨i,c,e⟩ ↔ Access m p i ∧ Host.Permitted m #[p[i]!] ⟨0,c,e⟩ := by
  cases h : Host.lock m p with
  | none =>
    have free := (unlocked ..).mp h i hi
    have solo : Host.lock m #[p[i]!] = none := by simp [Host.lock,free]
    simp only [Host.Permitted,Access,h,solo]
    simp [hi]
  | some k =>
    by_cases eq : i = k
    · subst k
      have due := ((locked ..).mp h).2.1
      have solo : Host.lock m #[p[i]!] = some 0 := by
        simp [Host.lock,Option.isSome_iff_ne_none,due]
      simp [Host.Permitted,Access,h,solo]
    · simp [Host.Permitted,Access,h,eq,Ne.symm eq]

theorem isolate (sep : Local m) (ok : Host.Permitted m p ⟨i,c,e⟩) :
    batch m p i c e =
      (batch m #[p[i]!] 0 c e).map fun result =>
        result.map fun b => {b with population := p.set! i b.population[0]!} := by
  obtain ⟨_,_,d,_,eq,allow⟩ := permitted sep.dense ok
  change c = Host.advance m p[i]! d at eq
  subst c
  have one : (#[p[i]!])[0]! = p[i]! := by simp
  have localEq := batch_eq (p := #[p[i]!]) (i := 0) (e := e) (d := d) sep.dense
    (by rw [one]; exact allow)
  rw [one] at localEq
  have same : decision m (flat #[p[i]!]) 0 e = decision m (flat p) i e := by
    simp only [decision,flat_get,one,sep.separate,↓reduceIte]
  rw [batch_eq sep.dense allow,localEq,same]
  cases dec : decision m (flat p) i e with
  | error => rfl
  | ok r =>
    cases r with
    | none => rfl
    | some b =>
      dsimp only
      split <;> rfl

theorem steps (sep : Local m) :
    Host.Step m p q ↔ ∃ i < p.size, Access m p i ∧
      ∃ t, Host.Step m #[p[i]!] #[t] ∧ p.set! i t = q := by
  constructor
  · rintro ⟨⟨i,c,e⟩,ok,b,hb,rfl⟩
    have hi := (permitted sep.dense ok).1
    obtain ⟨access,solo⟩ := (permission hi).mp ok
    refine ⟨i,hi,access,?_⟩
    dsimp only at hb
    rw [isolate sep ok] at hb
    cases dec : batch m #[p[i]!] 0 c e with
    | error => rw [dec] at hb; contradiction
    | ok r =>
      rw [dec] at hb
      cases r with
      | none => cases hb
      | some b =>
        cases hb
        have one := isolate sep solo
        rw [dec] at one
        simp [dec,Except.map] at one
        exact ⟨_,⟨_,solo,b,dec,congrArg Batch.population one⟩,rfl⟩
  · rintro ⟨i,hi,access,t,⟨⟨j,c,e⟩,solo,b,hb,hp⟩,rfl⟩
    have lt : j < 1 := (permitted sep.dense solo).1
    obtain rfl : j = 0 := by omega
    have ok := (permission hi).mpr ⟨access,solo⟩
    refine ⟨_,ok,{b with population := p.set! i t},?_,rfl⟩
    dsimp only at hb ⊢
    rw [isolate sep ok,hb]
    simp [Except.map,hp]

theorem set_get (t : Case) {j : Nat} (hj : j < p.size) :
    (p.set! i t)[j]! = if i = j then t else p[j]! := by
  rw [Array.set!_eq_setIfInBounds,getElem!_pos _ j (by simpa using hj),
    Array.getElem_setIfInBounds,getElem!_pos p j hj]

theorem exclusive_of_steps
    (updates : ∀ {p q}, Host.Step m p q → ∃ i < p.size, Access m p i ∧ ∃ c, q = p.set! i c)
    (hp : Host.Reachable m n p) : Exclusive m p := by
  induction hp with
  | initial =>
    intro i hi due
    apply False.elim
    apply due
    rw [getElem!_pos (initial m n) i hi]
    simp only [initial,Array.getElem_replicate,due_none]
    intro j hj
    rw [getElem!_pos _ j hj,List.getElem_map]
    simp [lag,overdue]
  | @next x y _ step ih =>
    obtain ⟨i,hi,access,c,rfl⟩ := updates step
    have ready := (gate hi ih).mp access
    intro j hj due k hk ne
    rw [Array.set!_eq_setIfInBounds,Array.size_setIfInBounds] at hj hk
    rw [set_get _ hj] at due
    rw [set_get _ hk]
    by_cases same : i = j
    · subst j
      rw [ite_eq_right (Ne.symm ne)]
      exact ready k hk ne
    rw [ite_eq_right same] at due
    exact (due (ready j hj (Ne.symm same))).elim

theorem exclusive (wide : dense m) (hp : Host.Reachable m n p) : Exclusive m p := by
  apply exclusive_of_steps _ hp
  intro x y step
  obtain ⟨a,ok,b,hb,rfl⟩ := step
  obtain ⟨hi,access,d,_,eq,allow⟩ := permitted wide ok
  rw [eq,batch_eq wide allow] at hb
  split at hb
  · contradiction
  · cases hb
  · split at hb
    · cases hb; exact ⟨_,hi,access,_,rfl⟩
    · contradiction

structure Factors (m : Model) (n : Nat) (p : Population) : Prop where
  size : p.size = n
  exclusive : Exclusive m p
  each : ∀ i < p.size, Host.Reachable m 1 #[p[i]!]

theorem factors (sep : Local m) (hp : Host.Reachable m n p) : Factors m n p := by
  induction hp with
  | initial =>
    constructor
    · simp [initial]
    · exact exclusive sep.dense .initial
    · intro i hi
      rw [getElem!_pos (initial m n) i hi]
      simp only [initial,Array.getElem_replicate]
      exact .initial
  | @next x y hx step ih =>
    obtain ⟨i,hi,_,t,localStep,rfl⟩ := (steps sep).mp step
    have len : (x.set! i t).size = x.size := by simp
    constructor
    · exact len.trans ih.size
    · exact exclusive sep.dense (hx.next step)
    · intro j hj
      rw [len] at hj
      rw [set_get _ hj]
      split
      · exact (ih.each i hi).next localStep
      · exact ih.each _ hj

theorem single (sep : Local m) (step : Host.Step m #[c] q) : ∃ t, q = #[t] := by
  obtain ⟨i,hi,_,t,_,rfl⟩ := (steps sep).mp step
  have lt : i < 1 := hi
  obtain rfl : i = 0 := by omega
  exact ⟨t,rfl⟩

theorem total (sep : Local m)
    (one : ∀ q, Host.Reachable m 1 q → Host.Total m q)
    (hp : Host.Reachable m n p) : Host.Total m p := by
  rintro ⟨i,c,e⟩ ok
  have hi : i < p.size := (permitted sep.dense ok).1
  obtain ⟨r,hr⟩ := one _ ((factors sep hp).each i hi) _ ((permission hi).mp ok).2
  dsimp only at hr ⊢
  rw [isolate sep ok,hr]
  exact ⟨_,rfl⟩

end Fox.Flow.Zone.Independent
