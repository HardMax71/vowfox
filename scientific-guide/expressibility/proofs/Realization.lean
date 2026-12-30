import Observation

namespace Observation
variable {X H E O D S : Type} (p : Spec X H E O D)
  (m : Table S H E O D)

/-- The product search for a proposed implementation, keeping hidden steps. -/
inductive Product : S → X → Prop where
  | start {x h} : p.start h x → Product (m.enter h) x
  | silent {s x y} : Product s x → p.silent x y → Product s y
  | write {s x y e o} : Product s x → p.step x e o y → p.writes o → Product (m.update s e) y
  | fixed {s x y e o} : Product s x → p.step x e o y → ¬p.writes o → Product s y

def Valid : Prop :=
  ∀ s x, Product p m s x → m.mode s = p.mode x ∧
    ∀ e o y, p.step x e o y → m.emit s e = o

theorem equivalence : Valid p m ↔ ∃ r, Match p m r := by
  constructor
  · intro test
    exact ⟨Product p m,fun _ _ h => .start h,fun _ _ h => (test _ _ h).1,
      fun _ _ _ a b => .silent a b,fun _ _ _ _ _ a b =>
        ⟨(test _ _ a).2 _ _ _ b,.write a b,.fixed a b⟩⟩
  · rintro ⟨r,h⟩ s x path
    have sim : r s x := by
      induction path with
      | start a => exact h.entry _ _ a
      | silent _ t ih => exact h.silent _ _ _ ih t
      | write _ t w ih => exact (h.step _ _ _ _ _ ih t).2.1 w
      | fixed _ t w ih => exact (h.step _ _ _ _ _ ih t).2.2 w
    exact ⟨h.mode _ _ sim,fun _ _ _ t => (h.step _ _ _ _ _ sim t).1⟩

/-- Bounded design certificate, without presupposing a partition. -/
def cover (S : Type) := ∃ b : S → X → Prop,
  (∀ h, ∃ s, ∀ x, p.start h x → b s x) ∧
  (∀ s, ∃ d, ∀ x, b s x → d = p.mode x) ∧
  (∀ s x y, b s x → p.silent x y → b s y) ∧
  (∀ s e, ∃ o t, ∀ x r y, b s x → p.step x e r y →
      o = r ∧ (p.writes r → b t y) ∧ (¬p.writes r → b s y))

theorem bounded (S : Type) : fits p S ↔ cover p S := by
  constructor
  · rintro ⟨t,r,h⟩
    exact ⟨r,fun i => ⟨_,h.entry i⟩,fun s => ⟨_,h.mode s⟩,h.silent,
      fun s e => ⟨t.emit s e,t.update s e,fun x => h.step s x e⟩⟩
  · rintro ⟨b,i,d,g,t⟩
    let out s e := Classical.choose (t s e)
    let dest s e := Classical.choose (Classical.choose_spec (t s e))
    exact ⟨⟨fun h => Classical.choose (i h),fun s => Classical.choose (d s),out,dest⟩,
      b,fun h => Classical.choose_spec (i h),fun s => Classical.choose_spec (d s),g,
      fun s x e => Classical.choose_spec (Classical.choose_spec (t s e)) x⟩

/-- A list of all predicates over a supplied finite enumeration. -/
def subsets : List X → List (X → Prop)
  | [] => [fun _ => False]
  | x :: xs =>
    let bs := subsets xs
    (bs.map (fun b y => y ≠ x ∧ b y)) ++ (bs.map (fun b y => y = x ∨ b y))

theorem size (xs : List X) : (subsets xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
    simp only [subsets,List.length_append,List.length_map,ih,List.length_cons,Nat.pow_succ]
    omega

theorem includes (xs : List X) (b : X → Prop) :
    ∃ c ∈ subsets xs, ∀ y ∈ xs, c y ↔ b y := by
  classical
  induction xs with
  | nil => exact ⟨_,List.mem_singleton_self _,by simp⟩
  | cons x xs ih =>
    obtain ⟨c,mem,ok⟩ := ih
    by_cases h : b x
    · refine ⟨_,List.mem_append_right _ (List.mem_map_of_mem (f := fun b y => y = x ∨ b y) mem),?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|a
      · simp [h]
      · exact ⟨fun t => t.elim (fun eq => eq.symm ▸ h) (ok y a).mp,fun t => .inr ((ok y a).mpr t)⟩
    · refine ⟨_,List.mem_append_left _ (List.mem_map_of_mem (f := fun b y => y ≠ x ∧ b y) mem),?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|a
      · simp [h]
      · exact ⟨fun t => (ok y a).mp t.2,fun t =>
          ⟨fun eq => h (eq ▸ t),(ok y a).mpr t⟩⟩

def finiteFit (k : Nat) := ∃ (S : Type) (xs : List S),
  xs.length ≤ k ∧ (∀ s, s ∈ xs) ∧ fits p S

theorem finite [Nonempty O] [Nonempty D] (xs : List X) (all : ∀ x, x ∈ xs) :
    finiteFit p (2 ^ xs.length) ↔ uniform p := by
  constructor
  · rintro ⟨_,_,_,_,_,_,h⟩
    exact h.necessary
  · intro u
    refine ⟨X → Prop,subsets xs,Nat.le_of_eq (size xs),?_,(synthesis p).mpr u⟩
    intro b
    obtain ⟨c,h,eq⟩ := includes xs b
    have same : c = b := funext fun y => propext (eq y (all y))
    exact same ▸ h

/-- Fixed projections. Joining components grants no new observations. -/
theorem network {I : Type} (roles : I → Spec X H E O D) [Nonempty O] [Nonempty D] :
    (∃ machines : I → Table (X → Prop) H E O D, ∀ i, Valid (roles i) (machines i)) ↔
    ∀ i, uniform (roles i) := by
  constructor
  · rintro ⟨ms,h⟩ i
    obtain ⟨_,ok⟩ := (equivalence _ _).mp (h i)
    exact ok.necessary
  · intro h
    have works := fun i => (synthesis (roles i)).mpr (h i)
    exact ⟨fun i => Classical.choose (works i),fun i =>
      (equivalence _ _).mpr (Classical.choose_spec (works i))⟩

#print axioms equivalence
#print axioms bounded
#print axioms finite
#print axioms network
end Observation
