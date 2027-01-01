import Fox.Flow.Zone.Matrix

/- A box is a conjunction of case-local matrices. The host can advance
   one case without advancing another. No operation introduces a clock
   difference across cases. Missing components are unconstrained. -/
namespace Fox.Flow.Zone

abbrev Clocks := Nat → Valuation
abbrev Box := List (Nat × Matrix)
abbrev World := List Box

def Holds (z : Box) (v : Clocks) := ∀ p ∈ z, Sat p.2 (v p.1)
def Member (xs : World) (v : Clocks) := ∃ z ∈ xs, Holds z v

@[simp] theorem holds_nil (v : Clocks) : Holds [] v := by simp [Holds]
@[simp] theorem holds_cons (i : Nat) (m : Matrix) (z : Box) (v : Clocks) :
    Holds ((i,m)::z) v ↔ Sat m (v i) ∧ Holds z v := by simp [Holds]
@[simp] theorem member_nil (v : Clocks) : ¬ Member [] v := by simp [Member]
@[simp] theorem member_cons (z : Box) (xs : World) (v : Clocks) :
    Member (z::xs) v ↔ Holds z v ∨ Member xs v := by simp [Member, or_and_right, exists_or]
@[simp] theorem member_append (xs ys : World) (v : Clocks) :
    Member (xs ++ ys) v ↔ Member xs v ∨ Member ys v := by simp [Member, or_and_right, exists_or]
theorem member_flatMap {α} (xs : List α) (f : α → World) (v : Clocks) :
    Member (xs.flatMap f) v ↔ ∃ x ∈ xs, Member (f x) v := by simp [Member]; grind

def component (i : Nat) (z : Box) := z.flatMap fun p => if p.1 == i then p.2 else []
def others (i : Nat) (z : Box) := z.filter (·.1 != i)

theorem split_box (i : Nat) (z : Box) (v : Clocks) :
    Holds z v ↔ Sat (component i z) (v i) ∧ Holds (others i z) v := by
  induction z with
  | nil => simp [component,others,Sat]
  | cons p z ih =>
    obtain ⟨j,m⟩ := p
    by_cases h : j = i
    · subst j
      simp [component,others] at ih ⊢
      rw [ih,and_assoc]
    · simp [component,others,h] at ih ⊢
      rw [ih,and_left_comm]

def replaceAt (v : Clocks) (i : Nat) (u : Valuation) : Clocks :=
  fun j => if j = i then u else v j

theorem replace_iff (i : Nat) (z : Box) (v : Clocks) (u : Valuation) :
    Holds z (replaceAt v i u) ↔ Sat (component i z) u ∧ Holds (others i z) v := by
  rw [split_box i]
  simp only [replaceAt,↓reduceIte]
  apply and_congr_right
  intro _
  unfold Holds others
  apply forall_congr'
  intro p
  apply forall_congr'
  intro h
  rw [replaceAt, ite_eq_right (bne_iff_ne.mp (List.mem_filter.mp h).2)]

def attach (i : Nat) (z : Box) (r : Region) : World := r.map fun m => (i,m)::z

theorem attach_iff (i : Nat) (z : Box) (r : Region) (v : Clocks) :
    Member (attach i z r) v ↔ Covers r (v i) ∧ Holds z v := by
  simp only [Member,attach,List.mem_map]
  constructor
  · rintro ⟨_,⟨m,hm,rfl⟩,h⟩
    exact ⟨⟨m,hm,((holds_cons ..).mp h).1⟩,((holds_cons ..).mp h).2⟩
  · rintro ⟨⟨m,hm,h⟩,hz⟩
    exact ⟨_,⟨m,hm,rfl⟩,(holds_cons ..).mpr ⟨h,hz⟩⟩

namespace World

def combine (n : Nat) (x : Box) : Box → World
  | [] => [x]
  | (i,m)::ys =>
    (attach i (others i x) (intersect n (component i x) m)).flatMap fun t => combine n t ys

theorem combine_iff (n : Nat) (x y : Box) (v : Clocks) :
    Member (combine n x y) v ↔ Holds x v ∧ Holds y v := by
  induction y generalizing x with
  | nil => simp [combine]
  | cons p y ih =>
    obtain ⟨i,m⟩ := p
    rw [combine,member_flatMap,holds_cons,split_box i x]
    simp only [ih,← and_assoc,exists_and_right]
    change Member _ v ∧ _ ↔ _
    rw [attach_iff,intersect_iff]
    grind

def meet (n : Nat) (xs ys : World) : World :=
  xs.flatMap fun x => ys.flatMap (combine n x)

theorem meet_iff (n : Nat) (xs ys : World) (v : Clocks) :
    Member (meet n xs ys) v ↔ Member xs v ∧ Member ys v := by
  simp only [meet,member_flatMap,combine_iff]
  unfold Member
  grind

-- Split by the first case that fails its local constraint.
def subtract (n : Nat) (x : Box) : Box → World
  | [] => []
  | (i,m)::ys =>
    let s := component i x
    let rest := others i x
    attach i rest (difference n s m) ++
      (attach i rest (intersect n s m)).flatMap fun t => subtract n t ys

theorem subtract_iff (n : Nat) (x y : Box) (v : Clocks) :
    Member (subtract n x y) v ↔ Holds x v ∧ ¬Holds y v := by
  induction y generalizing x with
  | nil => simp [subtract]
  | cons p y ih =>
    obtain ⟨i,m⟩ := p
    rw [subtract,member_append,member_flatMap,holds_cons,split_box i x]
    simp only [ih,← and_assoc,exists_and_right]
    change _ ∨ Member _ v ∧ _ ↔ _
    rw [attach_iff,attach_iff,difference_iff,intersect_iff]
    grind

def minus (n : Nat) (xs ys : World) : World :=
  ys.foldl (fun rem t => rem.flatMap fun s => subtract n s t) xs

theorem minus_iff (n : Nat) (xs ys : World) (v : Clocks) :
    Member (minus n xs ys) v ↔ Member xs v ∧ ¬Member ys v := by
  induction ys generalizing xs with
  | nil => simp [minus]
  | cons y ys ih =>
    change Member (minus n (xs.flatMap fun x => subtract n x y) ys) v ↔ _
    rw [ih,member_flatMap,member_cons]
    simp only [subtract_iff]
    unfold Member
    grind

def includes (x y : Box) := y.all fun p => inside (component p.1 x) p.2

theorem included {x y : Box} (h : includes x y) {v : Clocks} (hx : Holds x v) :
    Holds y v :=
  fun p hp => inside_sound (List.all_eq_true.mp h p hp) ((split_box p.1 x v).mp hx).1

private def insertBox (s : Box) (xs : World) :=
  if xs.any (includes s) then xs else s :: xs.filter (fun t => !includes t s)

def prune (xs : World) := xs.foldr insertBox []

theorem prune_iff (xs : World) (v : Clocks) :
    Member (prune xs) v ↔ Member xs v := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    change Member (insertBox s (prune xs)) v ↔ _
    rw [member_cons, ← ih]
    unfold insertBox
    split
    · rename_i h
      obtain ⟨t,mem,sub⟩ := List.any_eq_true.mp h
      exact or_iff_right_of_imp (fun hs => ⟨t,mem,included sub hs⟩) |>.symm
    rw [member_cons]
    constructor
    · rintro (h|⟨t,mem,ht⟩)
      · exact .inl h
      · exact .inr ⟨t,(List.mem_filter.mp mem).1,ht⟩
    · rintro (h|⟨t,mem,ht⟩)
      · exact .inl h
      by_cases sub : includes t s
      · exact .inl (included sub ht)
      · exact .inr ⟨t,by simp [mem,sub],ht⟩

end World

def before (n : Nat) (ready limits : Matrix) (i : Nat) (guard : Matrix) (f : Nat → Nat)
    (target : Box) : World :=
  let prior := pre ready limits guard f (component i target)
  attach i (others i target) (prior.flatMap (reduce n))

theorem before_iff (n : Nat) (ready limits : Matrix) (i : Nat) (guard : Matrix) (f : Nat → Nat)
    (target : Box) (v : Clocks) :
    Member (before n ready limits i guard f target) v ↔
      ∃ d, (d = 0 ∨ Sat ready (v i) ∧ ∃ b ∈ limits, b.holds (advance (v i) d)) ∧
        Sat guard (advance (v i) d) ∧ Holds target (replaceAt v i (advance (v i) d ∘ f)) := by
  simp only [before,attach_iff,covers_flatMap,reduce_iff,replace_iff]
  change Covers _ (v i) ∧ _ ↔ _
  rw [pre_iff]
  grind

end Fox.Flow.Zone
