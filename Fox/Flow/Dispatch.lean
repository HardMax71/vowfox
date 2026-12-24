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

def rows (pool : List Int) : Table Domain → List (List Int)
  | [] => [[]]
  | (_,d)::ds =>
    let tail := rows pool ds
    (choices pool d).flatMap fun x => tail.map (x :: ·)

theorem mem_rows {pool ds xs} :
    xs ∈ rows pool ds ↔ valid pool.contains ds xs := by
  induction ds generalizing xs with
  | nil => cases xs <;> simp [rows,valid]
  | cons hd ds ih =>
    obtain ⟨name,d⟩ := hd
    cases xs with
    | nil => simp [rows,valid]
    | cons x xs =>
      simp only [rows,List.mem_flatMap,List.mem_map,List.cons.injEq,valid,Bool.and_eq_true]
      have eq : x ∈ choices pool d ↔ (match d with
          | .key => pool.contains x
          | .number lo hi => decide (lo ≤ x ∧ x ≤ hi)
          | .instant => false) = true := by
        cases d with
        | number lo hi =>
          simp [choices]
          exact ⟨fun ⟨_,_,_⟩ => by omega,fun _ => ⟨x.toNat-lo,by omega,by omega⟩⟩
        | _ => simp [choices]
      rw [← eq,← ih]
      exact ⟨fun ⟨_,h,_,t,rfl,rfl⟩ => ⟨h,t⟩,fun ⟨h,t⟩ => ⟨_,h,_,t,rfl,rfl⟩⟩

theorem length {ds xs} (h : valid (fun _ => true) ds xs) : xs.length = ds.length := by
  induction ds generalizing xs with
  | nil => cases xs <;> simp_all [valid]
  | cons _ ds ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      exact congrArg Nat.succ (ih (Bool.and_eq_true_iff.mp h).2)

def rename (f : Int → Int) : Table Domain → List Int → List Int
  | (_,d)::ds, x::xs => (if d = .key then f x else x) :: rename f ds xs
  | _, _ => []

theorem rename_valid {ds xs pool f} (h : valid (fun _ => true) ds xs)
    (covers : ∀ x ∈ xs, f x ∈ pool) : valid (List.contains pool ·) ds (rename f ds xs) := by
  induction ds generalizing xs with
  | nil => rfl
  | cons hd ds ih =>
    obtain ⟨_,d⟩ := hd
    cases xs with
    | nil => contradiction
    | cons x xs =>
      have tail := ih (Bool.and_eq_true_iff.mp h).2 (fun y hy => covers y (by simp [hy]))
      have key := covers x (by simp)
      cases d <;> simp_all [valid,rename]

theorem weaken {pool ds xs} (h : valid (List.contains pool ·) ds xs) :
    valid (fun _ => true) ds xs := by
  induction ds generalizing xs with
  | nil => cases xs <;> simp_all [valid]
  | cons hd ds ih =>
    obtain ⟨_,d⟩ := hd
    cases xs with
    | nil => contradiction
    | cons x xs =>
      have tail := ih (Bool.and_eq_true_iff.mp h).2
      cases d <;> simp_all [valid]

-- Keep an already admissible tuple unchanged. Otherwise allocate all
-- fresh key representatives together, leaving numeric fields untouched.
def canonical (fixed live : List Int) (ds : Table Domain) (xs : List Int) :=
  if valid (Key.pool fixed live ds.length).contains ds xs then xs
  else rename (Key.represent fixed live xs) ds xs

theorem represented {fixed live ds ys}
    (constants : ∀ x ∈ fixed, 0 ≤ x) (anonymous : ∀ x ∈ live, x < 0) :
    ys ∈ rows (Key.pool fixed live ds.length) ds ↔
      ∃ xs, valid (fun _ => true) ds xs ∧ canonical fixed live ds xs = ys := by
  rw [mem_rows]
  constructor
  · intro h
    exact ⟨ys,weaken h,if_pos h⟩
  · rintro ⟨xs,h,rfl⟩
    unfold canonical
    split
    · assumption
    · exact rename_valid h (Key.coverage constants anonymous (Nat.le_of_eq (length h))).2.2.1

end Payload
end Fox.Flow
