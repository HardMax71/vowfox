import Budget
import Compare

/- Finite data checked against a total demand. Positive realizability can be
   undecidable even though every negative answer at a fixed budget is witnessed. -/
namespace Obstruction
open Minimum Realize Boundary
open scoped Compare
variable {es : Word} {f : Demand} {k : Nat}

inductive Evidence where
  | noOpening
  | changed (history : Word) (event : String) (probe : Word)
  | crowded (prefixes probes : List Word)
  deriving Repr

private def issued : View → Bool
  | .issued _ => true
  | .denied _ _ => false

private def active (es : Word) (f : Demand) (h : Word) : Bool :=
  decide (Good es h) && (expected f [] h).any Except.isOk

private def splits (es : Word) (f : Demand) (h t z : Word) : Prop :=
  Good es z ∧ expected f h z ≠ expected f t z

private def separates (es : Word) (f : Demand) (zs : List Word) (h t : Word) :=
  ∃ z ∈ zs, Good es z ∧ expected f h z ≠ expected f t z

/-- Everything consumed by this function is finite apart from the demand.
    It calls that demand only on finitely many concrete histories. -/
def check (es : Word) (f : Demand) (k : Nat) : Evidence → Bool
  | .noOpening => !(es.any fun e => issued (f [] e))
  | .changed h e z => decide (Good es h) && decide (e ∈ es) && !(issued (f h e)) &&
      decide (Good es z) && decide (expected f h z ≠ expected f (h ++ [e]) z)
  | .crowded hs zs => decide (hs.length = k) && hs.all (active es f) &&
      decide (hs.Pairwise (fun h t => ∃ z ∈ zs, Good es z ∧ expected f h z ≠ expected f t z))

private theorem active_iff (h : Word) : active es f h = true ↔ Opened es f h := by
  simp only [active,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,Opened]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨v,m,ok⟩
    cases v with
    | ok w => exact ⟨w,m⟩
    | error => contradiction
  · rintro ⟨w,m⟩
    exact ⟨.ok w,m,rfl⟩

private theorem split_iff (h t : Word) :
    (∃ z, splits es f h t z) ↔ ¬ EqualFuture es f h t := by
  constructor
  · rintro ⟨z,good,apart⟩ eq
    exact apart (eq z good)
  · intro neq
    apply Classical.byContradiction
    exact fun no => neq fun z hz => Classical.byContradiction fun diff => no ⟨z,hz,diff⟩

private theorem no_open :
    check es f k .noOpening = true ↔ ¬ Opens es f := by
  have yes (r : View) : issued r = true ↔ ∃ w, r = .issued w := by cases r <;> simp [issued]
  simp only [check,Bool.not_eq_true',Bool.eq_false_iff,Ne, List.any_eq_true,yes,Opens]

private theorem changed :
    (∃ h e z, check es f k (.changed h e z) = true) ↔ ¬ Stable es f := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',Bool.eq_false_iff]
  constructor
  · rintro ⟨h,e,z,⟨⟨⟨hh,he⟩,no⟩,hz⟩,apart⟩ stable
    cases how : f h e with
    | issued _ => exact no (by rw [how]; rfl)
    | denied r w => exact apart (stable h hh e he r w how z hz)
  · intro bad
    apply Classical.byContradiction
    intro no
    apply bad
    intro h hh e he r w how z hz
    exact Classical.byContradiction fun apart =>
      no ⟨h,e,z,⟨⟨⟨hh,he⟩,by simp [how,issued]⟩,hz⟩,apart⟩

private theorem gather {A B : Type} {p : A → B → Prop} (xs : List A)
    (each : ∀ x ∈ xs, ∃ y, p x y) :
    ∃ ys : List B, ∀ x ∈ xs, ∃ y ∈ ys, p x y := by
  induction xs with
  | nil => exact ⟨[],by simp⟩
  | cons a xs ih =>
    obtain ⟨b,hb⟩ := each a List.mem_cons_self
    obtain ⟨ys,hy⟩ := ih (fun x mx => each x (List.mem_cons_of_mem _ mx))
    refine ⟨b :: ys,?_⟩
    intro x mem
    rcases List.mem_cons.mp mem with rfl | m
    · exact ⟨_,List.mem_cons_self,hb⟩
    obtain ⟨y,my,ok⟩ := hy x m
    exact ⟨y,List.mem_cons_of_mem _ my,ok⟩

private theorem probes {xs : List Word}
    (pairs : xs.Pairwise (fun a b => ¬ EqualFuture es f a b)) :
    ∃ zs, xs.Pairwise (separates es f zs) := by
  induction xs with
  | nil => exact ⟨[],by simp⟩
  | cons h xs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp pairs
    obtain ⟨u,hu⟩ := gather (p := splits es f h) xs
      (fun t m => (split_iff _ _).mpr (first t m))
    obtain ⟨v,hv⟩ := ih tail
    refine ⟨u ++ v,List.pairwise_cons.mpr ⟨?_,?_⟩⟩
    · intro t m
      obtain ⟨z,mz,ok⟩ := hu t m
      exact ⟨z,List.mem_append_left _ mz,ok⟩
    · apply hv.imp
      rintro _ _ ⟨z,mz,ok⟩
      exact ⟨z,List.mem_append_right _ mz,ok⟩

private theorem crowded :
    (∃ hs zs, check es f k (.crowded hs zs) = true) ↔
      ¬ ∀ r, Separate es f r → r.length < k := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,active_iff]
  constructor
  · rintro ⟨hs,zs,⟨len,live⟩,pairs⟩ bound
    have sep : Separate es f hs := by
      refine ⟨live,pairs.imp ?_⟩
      rintro a b ⟨z,_,hz,diff⟩ same
      exact diff (same z hz)
    have := bound hs sep
    omega
  · intro no
    rw [Classical.not_forall] at no
    obtain ⟨r,bad⟩ := no
    have sep : Separate es f r := Classical.byContradiction fun neg => bad fun h => (neg h).elim
    have lim : k ≤ r.length := Nat.le_of_not_gt fun lt => bad fun _ => lt
    obtain ⟨zs,ok⟩ := probes (xs := r.take k) sep.apart.take
    exact ⟨_,zs,⟨List.length_take_of_le lim, fun a m => sep.live a (List.mem_of_mem_take m)⟩,ok⟩

/-- Complete negative certificates on any duplicate-free declared alphabet. -/
theorem finite_refutation (nd : es.Nodup) :
    (∃ data, check es f k data = true) ↔ ¬ ∃ n, n ≤ k ∧ Uses es f n := by
  rw [budget_iff]
  constructor
  · rintro ⟨data,ok⟩ ⟨_,op,st,limit⟩
    cases data with
    | noOpening => exact no_open.mp ok op
    | changed h e z => exact changed.mp ⟨h,e,z,ok⟩ st
    | crowded hs zs => exact crowded.mp ⟨hs,zs,ok⟩ limit
  · intro fail
    by_cases op : Opens es f
    · by_cases st : Stable es f
      · obtain ⟨hs,zs,ok⟩ := (crowded (k:=k)).mpr fun lim => fail ⟨nd,op,st,lim⟩
        exact ⟨_,ok⟩
      · obtain ⟨h,e,z,ok⟩ := (changed (k:=k)).mpr st
        exact ⟨_,ok⟩
    · exact ⟨_,no_open.mpr op⟩

#print axioms finite_refutation
end Obstruction
