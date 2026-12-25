import Fox.Flow.Zone.Permutation

/- Capacity limits affect whether a batch succeeds. They do not change
   which case owns the clocks or how an expiry locks the scheduler. -/
namespace Fox.Flow.Zone.Orbit

open Independent
variable {pins : List Nat} {m : Model} {p q r : Population} {f : Nat → Nat} {i n : Nat}

theorem Renaming.exclusive (a : Renaming pins p q f) (ex : Exclusive m p) : Exclusive m q := by
  intro i hi due j hj ne
  rw [a.slots] at due ⊢
  exact ex _ (a.lt hi) due _ (a.lt hj) (fun h => ne (a.inj hj hi h))

theorem Renaming.permitted (a : Renaming pins p q f) (ex : Exclusive m p)
    (hi : i < q.size) (c : Case) (e : Delivery) :
    Host.Permitted m q ⟨i,c,e⟩ ↔ Host.Permitted m p ⟨f i,c,e⟩ := by
  rw [permission hi,permission (a.lt hi),a.slots,gate hi (a.exclusive ex),gate (a.lt hi) ex]
  apply and_congr_left
  intro _
  constructor
  · intro ready k hk ne
    obtain ⟨j,hj,rfl⟩ := a.onto hk
    simpa only [a.slots] using ready j hj (fun same => ne (congrArg f same))
  · intro ready j hj ne
    rw [a.slots]
    exact ready _ (a.lt hj) (fun eq => ne (a.inj hj hi eq))

-- Compare failures as well as successful steps. A refused attempt
-- creates no edge in either population.
inductive Correspond (pins : List Nat) (f : Nat → Nat) :
    Check (Option Batch) → Check (Option Batch) → Prop where
  | error (msg) : Correspond pins f (.error msg) (.error msg)
  | refused : Correspond pins f (.ok none) (.ok none)
  | commit {a b : Batch} : Renaming pins a.population b.population f →
      Correspond pins f (.ok (some a)) (.ok (some b))

theorem Renaming.attempt (a : Renaming pins p q f) (wide : dense m)
    (hi : i < q.size) {c : Case} {e : Delivery} (permit : Host.Permitted m q ⟨i,c,e⟩) :
    Correspond pins f (batch m p (f i) c e) (batch m q i c e) := by
  obtain ⟨_,_,d,_,eq,allow⟩ := Zone.permitted wide permit
  change c = Host.advance m q[i]! d at eq
  change Allowed m q[i]! d e at allow
  subst c
  rw [batch_eq wide allow, a.stripped.choose m (by simpa using hi), a.slots]
  rw [a.slots] at allow
  rw [batch_eq wide allow]
  cases dec : decision m (flat p) (f i) e with
  | error msg => exact .error _
  | ok r =>
    cases r with
    | none => exact .refused
    | some b =>
      dsimp only
      split
      · exact .commit (a.update hi _)
      · exact .error _

theorem Renaming.forward (a : Renaming pins p q f) (wide : dense m) (ex : Exclusive m p)
    (step : Host.Step m p r) : ∃ t, Host.Step m q t ∧ Renaming pins r t f := by
  obtain ⟨⟨j,c,e⟩,ok,b,hb,rfl⟩ := step
  obtain ⟨i,hi,rfl⟩ := a.onto (Zone.permitted wide ok).1
  have permit := (a.permitted ex hi c e).mpr ok
  have same := a.attempt wide hi permit
  dsimp only at hb
  rw [hb] at same
  generalize eq : batch m q i c e = result at same
  cases same with
  | commit rel => exact ⟨_,⟨_,permit,_,eq,rfl⟩,rel⟩

theorem Renaming.backward (a : Renaming pins p q f) (wide : dense m) (ex : Exclusive m p)
    (step : Host.Step m q r) : ∃ t, Host.Step m p t ∧ Renaming pins t r f := by
  obtain ⟨⟨i,c,e⟩,ok,b,hb,rfl⟩ := step
  have hi : i < q.size := (Zone.permitted wide ok).1
  have permit := (a.permitted ex hi c e).mp ok
  have same := a.attempt wide hi ok
  dsimp only at hb
  rw [hb] at same
  generalize eq : batch m p (f i) c e = result at same
  cases same with
  | commit rel => exact ⟨_,⟨_,permit,_,eq,rfl⟩,rel⟩

theorem Renaming.stuck (a : Renaming pins p q f) (wide : dense m) (ex : Exclusive m p) :
    Host.Stuck m q ↔ Host.Stuck m p := by
  constructor
  · rintro halt ⟨r,h⟩
    obtain ⟨_,step,_⟩ := a.forward wide ex h
    exact halt ⟨_,step⟩
  · rintro halt ⟨r,h⟩
    obtain ⟨_,step,_⟩ := a.backward wide ex h
    exact halt ⟨_,step⟩

def Failure (m : Model) (p : Population) :=
  ∃ a, Host.Permitted m p a ∧ ∃ msg, batch m p a.index a.sampled a.input = .error msg

theorem Renaming.fault (a : Renaming pins p q f) (wide : dense m) (ex : Exclusive m p) :
    Failure m q ↔ Failure m p := by
  constructor
  · rintro ⟨⟨i,c,e⟩,ok,msg,bad⟩
    have hi : i < q.size := (Zone.permitted wide ok).1
    have same := a.attempt wide hi ok
    dsimp only at bad
    rw [bad] at same
    generalize eq : batch m p (f i) c e = result at same
    cases same
    exact ⟨_,(a.permitted ex hi c e).mp ok,msg,eq⟩
  · rintro ⟨⟨j,c,e⟩,ok,msg,bad⟩
    obtain ⟨i,hi,rfl⟩ := a.onto (Zone.permitted wide ok).1
    have permit := (a.permitted ex hi c e).mpr ok
    have same := a.attempt wide hi permit
    dsimp only at bad
    rw [bad] at same
    generalize eq : batch m q i c e = result at same
    cases same
    exact ⟨_,permit,msg,eq⟩

-- The language uses one-based indices. A whole-population observation
-- cannot distinguish a permutation of the cases.
def references : Observation → List Nat
  | .state k _ _ | .finished (some k) => [k-1]
  | _ => []

theorem Renaming.atom (a : Renaming pins p q f) (wide : dense m) (ex : Exclusive m p)
    {o : Observation} (keep : ∀ i ∈ references o, i ∈ pins) :
    Host.Atom m q o ↔ Host.Atom m p o := by
  have all : q.all m.finished = p.all m.finished := by
    simpa using (a.records.all_eq (f := m.finished))
  cases o with
  | deadlock => simp [Host.Atom,a.stuck wide ex,all]
  | finished idx =>
    cases idx with
    | none => simp [Host.Atom,reads,all]
    | some k => simp [Host.Atom,reads,a.slots,a.fixed (k-1) (keep _ (by simp [references]))]
  | state k role tag => simp [Host.Atom,reads,a.slots,a.fixed (k-1) (keep _ (by simp [references]))]

end Fox.Flow.Zone.Orbit
