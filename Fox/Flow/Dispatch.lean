import Fox.Decision.Language
import Fox.Flow.Reduction

namespace Fox.Flow

theorem Clock.fixed {single ds t} (h : t ∈ offsets single ds) :
    representative single ds t = t := by
  cases single <;> simp [offsets] at h <;> simp [representative] <;>
    split at h <;> simp_all <;> first | omega | split <;> omega

namespace Payload

-- Field order is the declaration order, shared by raw and sampled tuples.
-- Instants are supported only in concrete offers.
def valid (key : Int → Bool) : Table Domain → List Int → Bool
  | [], [] => true
  | (_,d)::ds, x::xs =>
    (match d with
     | .key => key x
     | .number lo hi => decide (lo ≤ x ∧ x ≤ hi)
     | .instant => false) && valid key ds xs
  | _, _ => false

def choices (pool : List Int) : Domain → List Int
  | .key => pool.eraseDups
  | .number lo hi => (List.range (hi + 1 - lo)).map fun i => Int.ofNat (lo+i)
  | .instant => []

-- A key can match a known value or be fresh. Only earlier key fields
-- contribute names. Numeric fields never enter this namespace.
def options (fixed live prior : List Int) : List Int :=
  Key.pool fixed live 0 ++ prior ++ [-Int.ofNat (live.eraseDups.length + prior.length + 1)]

def extend (prior : List Int) (d : Domain) (x : Int) :=
  if d = .key then prior ++ [x] else prior

def rows (fixed live prior : List Int) : Table Domain → List (List Int)
  | [] => [[]]
  | (_,d)::ds =>
    (choices (options fixed live prior) d).flatMap fun x =>
      (rows fixed live (extend prior d x) ds).map (x :: ·)

-- Check a single tuple without constructing the product of all fields.
def fits (fixed live prior : List Int) : Table Domain → List Int → Bool
  | [], [] => true
  | (_,d)::ds, x::xs =>
    (match d with
     | .key => (options fixed live prior).contains x
     | .number lo hi => decide (lo ≤ x ∧ x ≤ hi)
     | .instant => false) && fits fixed live (extend prior d x) ds xs
  | _, _ => false

theorem mem_rows {fixed live prior ds xs} :
    xs ∈ rows fixed live prior ds ↔ fits fixed live prior ds xs := by
  induction ds generalizing xs prior with
  | nil => cases xs <;> simp [rows,fits]
  | cons hd ds ih =>
    obtain ⟨name,d⟩ := hd
    cases xs with
    | nil => simp [rows,fits]
    | cons x xs =>
      simp only [rows,List.mem_flatMap,List.mem_map,List.cons.injEq,fits,Bool.and_eq_true]
      have eq : x ∈ choices (options fixed live prior) d ↔ (match d with
          | .key => (options fixed live prior).contains x
          | .number lo hi => decide (lo ≤ x ∧ x ≤ hi)
          | .instant => false) = true := by
        cases d with
        | number lo hi =>
          simp [choices]
          exact ⟨fun ⟨_,_,_⟩ => by omega,fun _ => ⟨x.toNat-lo,by omega,by omega⟩⟩
        | _ => simp [choices]
      rw [← eq,← ih]
      exact ⟨fun ⟨_,h,_,t,rfl,rfl⟩ => ⟨h,t⟩,fun ⟨h,t⟩ => ⟨_,h,_,t,rfl,rfl⟩⟩

def keys : Table Domain → List Int → List Int
  | (_,d)::ds, x::xs => if d = .key then x :: keys ds xs else keys ds xs
  | _, _ => []

def rename (f : Int → Int) : Table Domain → List Int → List Int
  | (_,d)::ds, x::xs => (if d = .key then f x else x) :: rename f ds xs
  | _, _ => []

private theorem next_key (fixed live prior : List Int) (x : Int) (tail : List Int) :
    let f := Key.represent fixed live (prior ++ x :: tail)
    f x ∈ options fixed live (prior.map f) := by
  intro f
  unfold options
  by_cases used : x ∈ prior
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem used))
  by_cases literal : x ∈ fixed
  · have eq : f x = x := by simp [f,Key.represent,literal]
    rw [eq]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ literal))
  by_cases saved : x ∈ live.eraseDups
  · apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_right
    have idx := List.idxOf_lt_length_iff.mpr saved
    apply List.mem_map.mpr
    exact ⟨_,List.mem_range.mpr (by simpa using idx),
      by simp [f,Key.represent,literal,Key.code,List.idxOf_append,saved]⟩
  apply List.mem_append_right
  simp [f,Key.represent,literal,Key.code,List.idxOf_append,saved,used,Nat.add_comm]

private theorem rename_fits {fixed live ds xs} (h : valid (fun _ => true) ds xs)
    (prior : List Int) (f : Int → Int)
    (eq : f = Key.represent fixed live (prior ++ keys ds xs)) :
    fits fixed live (prior.map f) ds (rename f ds xs) := by
  induction ds generalizing prior xs with
  | nil => cases xs <;> simp_all [valid,rename,fits]
  | cons hd ds ih =>
    obtain ⟨_,d⟩ := hd
    cases xs with
    | nil => contradiction
    | cons x xs =>
      have tail := (Bool.and_eq_true_iff.mp h).2
      cases d with
      | instant => simp [valid] at h
      | number lo hi =>
        have rest := ih tail prior (by simpa [keys] using eq)
        simp [valid] at h
        simp [fits,rename,extend,h,rest]
      | key =>
        simp only [keys,ite_true] at eq
        have mem : f x ∈ options fixed live (prior.map f) := eq ▸ next_key fixed live prior x (keys ds xs)
        have rest := ih tail (prior ++ [x]) (by simpa using eq)
        simpa [fits,rename,extend,mem] using rest

private theorem weaken {fixed live prior ds xs} (h : fits fixed live prior ds xs) :
    valid (fun _ => true) ds xs := by
  induction ds generalizing xs prior with
  | nil => cases xs <;> simp_all [fits,valid]
  | cons hd ds ih =>
    obtain ⟨_,d⟩ := hd
    cases xs with
    | nil => contradiction
    | cons x xs =>
      have tail := ih (Bool.and_eq_true_iff.mp h).2
      cases d <;> simp_all [fits,valid]

def canonical (fixed live : List Int) (ds : Table Domain) (xs : List Int) :=
  if fits fixed live [] ds xs then xs
  else rename (Key.represent fixed live (keys ds xs)) ds xs

theorem represented {fixed live ds ys} :
    ys ∈ rows fixed live [] ds ↔
      ∃ xs, valid (fun _ => true) ds xs ∧ canonical fixed live ds xs = ys := by
  rw [mem_rows]
  constructor
  · intro h
    exact ⟨ys,weaken h,if_pos h⟩
  · rintro ⟨xs,h,rfl⟩
    unfold canonical
    split
    · assumption
    · exact rename_fits h [] _ (by simp)

-- Only key fields may change. The renaming fixes offered constants and
-- preserves every equality involving a key from the case or the input.
theorem canonical_keys {fixed live ds xs}
    (constants : ∀ x ∈ fixed, 0 ≤ x) (anonymous : ∀ x ∈ live, x < 0)
    (h : valid (fun _ => true) ds xs) :
    ∃ f, canonical fixed live ds xs = rename f ds xs ∧ (∀ x ∈ fixed, f x = x) ∧
      ∀ x ∈ fixed ++ live ++ keys ds xs, ∀ y ∈ fixed ++ live ++ keys ds xs,
        f x = f y ↔ x = y := by
  unfold canonical
  split
  · refine ⟨id,?_,fun _ _ => rfl,fun _ _ _ _ => Iff.rfl⟩
    rename_i fitsRaw
    clear fitsRaw
    induction ds generalizing xs with
    | nil => cases xs <;> simp_all [valid,rename]
    | cons hd ds ih =>
      obtain ⟨_,d⟩ := hd
      cases xs with
      | nil => contradiction
      | cons x xs =>
        have tail := ih (Bool.and_eq_true_iff.mp h).2
        simp [rename,← tail]
  · have covered := Key.coverage (payload := keys ds xs) constants anonymous (Nat.le_refl _)
    exact ⟨_,rfl,covered.1,covered.2.2.2⟩

end Payload
end Fox.Flow
