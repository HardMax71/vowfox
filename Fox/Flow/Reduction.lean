import Std

/- Finite representatives used by flow exploration. A key can be observed
   only by equality. Active clocks can be observed by expiry and priority. -/
namespace Fox.Flow.Key

def code (xs : List Int) (x : Int) := -((xs.idxOf x + 1 : Nat) : Int)

def normalize (live : List Int) (x : Int) :=
  if x < 0 then code live.eraseDups x else x

def pool (fixed live : List Int) (arity : Nat) :=
  fixed ++ (List.range (live.eraseDups.length + arity)).map (fun i => -Int.ofNat (i+1))

private theorem get_index {xs : List Int} {x : Int} (h : x ∈ xs) :
    xs[xs.idxOf x]? = some x := by
  have found : ∃ y ∈ xs, y == x := ⟨x,h,by simp⟩
  have e := List.findIdx_getElem?_eq_getElem_of_exists found
  exact e.trans (congrArg some (beq_iff_eq.mp (List.findIdx_getElem
    (p := fun y => y == x) (xs := xs) (w := List.findIdx_lt_length_of_exists found))))

private theorem index_injective {xs : List Int} {x y : Int} (hx : x ∈ xs) (hy : y ∈ xs)
    (eq : xs.idxOf x = xs.idxOf y) : x = y := by
  have h := get_index hx
  rw [eq,get_index hy] at h
  exact Option.some.inj h.symm

private theorem code_injective {xs : List Int} {x y : Int} (hx : x ∈ xs) (hy : y ∈ xs)
    (eq : code xs x = code xs y) : x = y := by
  simp only [code,Int.neg_inj,Int.ofNat_inj,Nat.add_right_cancel_iff] at eq
  exact index_injective hx hy eq

theorem normalize_eq {live : List Int} {x y : Int}
    (hx : x < 0 → x ∈ live) (hy : y < 0 → y ∈ live) :
    normalize live x = normalize live y ↔ x = y := by
  refine ⟨?_,fun eq => eq ▸ rfl⟩
  unfold normalize
  split <;> split
  · rename_i nx ny
    exact code_injective (List.mem_eraseDups.mpr (hx nx)) (List.mem_eraseDups.mpr (hy ny))
  · unfold code; omega
  · unfold code; omega
  · exact id

-- Assign representatives simultaneously, preserving repeated fresh inputs
-- and all comparisons with stored keys and offered constants.
def represent (fixed live payload : List Int) (x : Int) :=
  if x ∈ fixed then x else code (live.eraseDups ++ payload) x

theorem coverage {fixed live payload : List Int} {arity : Nat}
    (constants : ∀ x ∈ fixed, 0 ≤ x) (anonymous : ∀ x ∈ live, x < 0)
    (width : payload.length ≤ arity) :
    let f := represent fixed live payload
    (∀ x ∈ fixed, f x = x) ∧
    (∀ x ∈ live, f x = normalize live x) ∧
    (∀ x ∈ payload, f x ∈ pool fixed live arity) ∧
    (∀ x ∈ fixed ++ live ++ payload, ∀ y ∈ fixed ++ live ++ payload, f x = f y ↔ x = y) := by
  dsimp only
  refine ⟨fun x hx => by simp [represent,hx],?_,?_,?_⟩
  · intro x hx
    have neg := anonymous x hx
    have outside : x ∉ fixed := fun h => (Int.not_le.mpr neg) (constants x h)
    simp [represent,outside,normalize,neg,code,List.idxOf_append,hx]
  · intro x hx
    unfold represent pool
    split
    · exact List.mem_append_left _ (by assumption)
    · apply List.mem_append_right
      apply List.mem_map.mpr
      refine ⟨_,List.mem_range.mpr ?_,rfl⟩
      have lt := List.idxOf_lt_length_iff.mpr (List.mem_append_right live.eraseDups hx)
      rw [List.length_append] at lt
      omega
  · intro x hx y hy
    refine ⟨?_,fun eq => eq ▸ rfl⟩
    unfold represent
    split <;> split
    · exact id
    · rename_i xf _
      have := constants x xf
      unfold code; omega
    · rename_i _ yf
      have := constants y yf
      unfold code; omega
    · rename_i xf yf
      simp only [List.mem_append,xf,yf,false_or] at hx hy
      exact code_injective (by simpa using hx) (by simpa using hy)

end Fox.Flow.Key

namespace Fox.Flow.Clock

-- A deadline is represented by the first offset at which it is overdue.
def horizon : List Nat → Nat
  | [] => 0
  | x :: xs => max x (horizon xs)

-- When another timer may start, include the instant it would tie an
-- existing deadline and the next millisecond, when the order flips.
-- A missing plan requests exact millisecond sampling.
abbrev Plan := Option (List Nat)

def cuts (ds periods : List Nat) : List Nat :=
  (ds ++ ds.flatMap fun d => periods.flatMap fun p =>
    if d < p then [] else [d-p,d-p+1]).eraseDups

def offsets (plan : Plan) (ds : List Nat) : List Nat :=
  match plan with
  | none => List.range (horizon ds + 1)
  | some ps => (0 :: cuts ds ps).eraseDups

private def floorAt (dt : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => if d ≤ dt then max d (floorAt dt ds) else floorAt dt ds

def representative (plan : Plan) (ds : List Nat) (dt : Nat) :=
  match plan with
  | none => min dt (horizon ds)
  | some ps => floorAt dt (cuts ds ps)

private theorem before_horizon {ds d} (h : d ∈ ds) : d ≤ horizon ds := by
  induction ds with
  | nil => contradiction
  | cons a ds ih =>
    rw [horizon]
    rcases List.mem_cons.mp h with rfl | mem
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih mem) (Nat.le_max_right ..)

private theorem floor_spec (dt : Nat) (xs : List Nat) :
    floorAt dt xs ∈ 0 :: xs ∧ floorAt dt xs ≤ dt ∧
    ∀ x ∈ xs, x ≤ dt → x ≤ floorAt dt xs := by
  induction xs with
  | nil => simp [floorAt]
  | cons a xs ih =>
    obtain ⟨mem,le,prior⟩ := ih
    simp only [List.mem_cons] at mem
    rw [floorAt]
    split <;> simp only [List.mem_cons] <;> grind

theorem le (plan : Plan) (ds : List Nat) (dt : Nat) :
    representative plan ds dt ≤ dt := by
  cases plan with
  | none => exact Nat.min_le_left ..
  | some ps => exact (floor_spec dt (cuts ds ps)).2.1

theorem sampled (plan : Plan) (ds : List Nat) (dt : Nat) :
    representative plan ds dt ∈ offsets plan ds := by
  cases plan with
  | none => simp [representative,offsets]; omega
  | some ps => exact List.mem_eraseDups.mpr (floor_spec dt (cuts ds ps)).1

theorem fixed {plan ds t} (h : t ∈ offsets plan ds) :
    representative plan ds t = t := by
  have bound := le plan ds t
  cases plan with
  | none => simp [offsets] at h; simp [representative]; omega
  | some ps =>
    rcases List.mem_cons.mp (List.mem_eraseDups.mp h) with rfl | mem
    · omega
    · exact Nat.le_antisymm bound ((floor_spec _ _).2.2 _ mem (Nat.le_refl _))

theorem status (plan : Plan) {ds : List Nat} (dt : Nat) {d} (mem : d ∈ ds) :
    let t := representative plan ds dt
    (d ≤ t ↔ d ≤ dt) ∧ (plan = none → dt < d → t = dt) := by
  cases plan with
  | none =>
    have := before_horizon mem
    simp only [representative]; omega
  | some ps =>
    have h : d ∈ cuts ds ps := List.mem_eraseDups.mpr (List.mem_append_left _ mem)
    have spec := floor_spec dt (cuts ds ps)
    exact ⟨⟨fun le => Nat.le_trans le spec.2.1,spec.2.2 _ h⟩,by simp⟩

-- Compare the remaining time on an existing clock to a newly armed one.
theorem crossing {ds ps : List Nat} (dt : Nat) {d p} (hd : d ∈ ds) (hp : p ∈ ps) :
    let t := representative (some ps) ds dt
    (d < t + p ↔ d < dt + p) ∧ (d = t + p ↔ d = dt + p) := by
  have bound := le (some ps) ds dt
  by_cases lt : d < p
  · dsimp; omega
  have both : ∀ x ∈ [d-p,d-p+1], x ∈ cuts ds ps := fun x hx =>
    List.mem_eraseDups.mpr (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨d,hd,List.mem_flatMap.mpr ⟨p,hp,by simpa [lt] using hx⟩⟩))
  have a := (floor_spec dt _).2.2 _ (both (d-p) (by simp))
  have b := (floor_spec dt _).2.2 _ (both (d-p+1) (by simp))
  simp only [representative] at bound ⊢
  omega

theorem priority (plan : Plan) {ds : List Nat} (dt : Nat) {a b} (ha : a ∈ ds) (hb : b ∈ ds) :
    let t := representative plan ds dt
    (t+1-a < t+1-b ↔ dt+1-a < dt+1-b) ∧
    (t+1-a = t+1-b ↔ dt+1-a = dt+1-b) := by
  have sa := (status plan dt ha).1
  have sb := (status plan dt hb).1
  dsimp
  omega

theorem deadline (d age dt : Nat) (stable : age ≤ d) :
    age + dt - d = dt + 1 - (d+1-age) := by omega

end Fox.Flow.Clock
