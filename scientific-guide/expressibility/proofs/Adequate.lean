import Composition
import Realization

namespace Composition
open Observation
variable {X U A I H E O D : Type} {p : Arena X U A I H E O D}
variable {S : I → Type} {m : (i : I) → Table (S i) H E O D}
  {R : Memory S → X → Prop}

/-- Project any global invariant. Unreported components need no access
    to the witness used in this existential relation. -/
theorem Bisim.projected (b : Bisim p m R) (i : I) :
    Match (project p i) (m i) (fun t x => ∃ s, R s x ∧ s i = t) := by
  constructor
  · rintro _ x ⟨u,rfl,start⟩
    exact ⟨_,b.entry u x start,rfl⟩
  · rintro _ x ⟨s,r,rfl⟩
    exact congrFun (b.mode s x r) i
  · rintro _ x y ⟨s,r,rfl⟩ ⟨a,t,h⟩
    exact ⟨_,b.preserve s x a y r t,by simp [advance,h]⟩
  · rintro _ x e _ y ⟨s,r,rfl⟩ ⟨a,t,h,rfl⟩
    have same : (m i).emit (s i) e = p.desired i x a := by
      simpa [response,reference,h] using congrFun (b.reply s x a r t.1) i
    refine ⟨same,fun yes => ⟨_,b.preserve s x a y r t,?_⟩,
                  fun no => ⟨_,b.preserve s x a y r t,?_⟩⟩
    · change p.writes i (p.desired i x a) at yes
      simp [advance,h,same,yes]
    · change ¬p.writes i (p.desired i x a) at no
      simp [advance,h,same,no]

theorem candidate_iff (total : Productive p) (mach : ∀ i, Table (S i) H E O D) :
    (∃ r, Bisim p mach r) ↔ ∀ i, Valid (project p i) (mach i) := by
  constructor
  · rintro ⟨_,h⟩ i
    exact (equivalence _ _).mpr ⟨_,h.projected i⟩
  · intro test
    have ok := fun i => (equivalence _ _).mp (test i)
    exact ⟨_,compose total (r := fun i => Classical.choose (ok i))
                          (fun i => Classical.choose_spec (ok i))⟩

theorem adequate (total : Productive p) [Nonempty O] [Nonempty D] :
    (∃ (s : I → Type) (mach : ∀ i, Table (s i) H E O D) (r : Memory s → X → Prop),
      Bisim p mach r) ↔ ∀ i, uniform (project p i) := by
  constructor
  · rintro ⟨_,_,_,ok⟩ i
    exact (ok.projected i).necessary
  · intro unif
    obtain ⟨ms,ok⟩ := (network (fun i => project p i)).mpr unif
    obtain ⟨r,h⟩ := (candidate_iff (S := fun _ => X → Prop) total ms).mpr ok
    exact ⟨_,ms,r,h⟩

#print axioms Bisim.projected
#print axioms candidate_iff
#print axioms adequate
end Composition
