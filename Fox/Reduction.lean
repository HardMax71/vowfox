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

def offsets (single : Bool) (ds : List Nat) : List Nat :=
  let last := horizon ds
  if last == 0 then [0] else if single then [0,last] else List.range (last+1)

def representative (single : Bool) (ds : List Nat) (dt : Nat) :=
  if single && dt < horizon ds then 0 else min dt (horizon ds)

private theorem before_horizon {ds d} (h : d ∈ ds) : d ≤ horizon ds := by
  induction ds with
  | nil => contradiction
  | cons a ds ih =>
    rw [horizon]
    rcases List.mem_cons.mp h with rfl | mem
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih mem) (Nat.le_max_right ..)

theorem sampled (single : Bool) (ds : List Nat) (dt : Nat) :
    representative single ds dt ∈ offsets single ds := by
  unfold representative offsets
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  split <;> split <;> simp_all <;> first | omega | split <;> simp_all <;> omega

-- With a single timer-capable participant no other clock can start
-- before this one is observed, so pre-expiry age is unobservable.
theorem status {ds : List Nat} {single : Bool} (one : single → ds.length ≤ 1)
    (dt : Nat) {d} (mem : d ∈ ds) :
    let t := representative single ds dt
    (d ≤ t ↔ d ≤ dt) ∧ (single = false → dt < d → t = dt) := by
  have bound := before_horizon mem
  unfold representative
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hs,lt⟩ := h
    have len := one hs
    have eq : horizon ds = d := by
      cases ds with
      | nil => contradiction
      | cons a ds =>
        have : ds = [] := by simpa using len
        subst ds
        simp at mem
        simp [horizon,mem]
    simp only [decide_eq_true_eq] at lt
    simp [hs]; omega
  · dsimp; omega

-- Saturating time beyond the last deadline preserves all overdue lags
-- up to a common increment. In particular priorities and ties are exact.
theorem priority {ds : List Nat} {single : Bool} (one : single → ds.length ≤ 1)
    (dt : Nat) {a b} (ha : a ∈ ds) (hb : b ∈ ds) :
    let t := representative single ds dt
    (t+1-a < t+1-b ↔ dt+1-a < dt+1-b) ∧
    (t+1-a = t+1-b ↔ dt+1-a = dt+1-b) := by
  have sa := (status one dt ha).1
  have sb := (status one dt hb).1
  dsimp
  omega

theorem deadline (d age dt : Nat) (stable : age ≤ d) :
    age + dt - d = dt + 1 - (d+1-age) := by omega

end Fox.Flow.Clock
