import Fox.Equivalence.Aligned
import Fox.Equivalence.Relations

namespace Fox.Equivalence.Outputs
open Relations (Facts Holds)

-- First try an identity independent of the guards. If that fails, the
-- current branch may still force the two values to agree.
def value (fs : Facts) (x y : Expr) : Bool :=
  decide (x = y) || Affine.equal x y || Relations.forcesEqual fs x y ||
    (fs.any fun f => f.2 && Aligned.equal f.1 (.op (.cmp .eq) x y)) ||
    Relations.fixedByCuts fs x y

theorem value_sound {fs : Facts} {ρ : Assignment} (valid : Holds ρ fs)
    {x y : Expr} (ok : value fs x y) : x.val ρ = y.val ρ := by
  simp only [value,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with (((rfl | h) | h) | h) | h
  · rfl
  · exact Affine.sound h ρ
  · exact Relations.forced_value valid h
  · obtain ⟨f,mem,hit⟩ := List.any_eq_true.mp h
    obtain ⟨yes,eq⟩ := Bool.and_eq_true_iff.mp hit
    have fact := (valid f mem).trans yes
    unfold Guards.truth Expr.holds at fact
    rw [Aligned.sound eq ρ] at fact
    simpa [Expr.val] using fact
  · exact Relations.fixed_value valid h

-- The same order and multiplicity matter for fields, requests and
-- enabled arms. In particular, two matches still give an error.
private theorem mapped {xs ys : List α} {test : α → α → Bool} (f : α → β)
    (sound : ∀ x y, test x y → f x = f y) (ok : xs.isEqv ys test) :
    xs.map f = ys.map f := by
  obtain ⟨len,agree⟩ := (List.isEqv_eq_true_iff_getElem _).mp ok
  apply List.ext_getElem (by simp [len])
  intro i hi _
  rw [List.getElem_map,List.getElem_map]
  exact sound _ _ (agree i (by simpa using hi))

def field (fs : Facts) (x y : String × Expr) : Bool :=
  decide (x.1 = y.1) && value fs x.2 y.2

def record (fs : Facts) (x y : Record) : Bool :=
  decide (x.tag = y.tag) && x.fields.isEqv y.fields (field fs)

theorem record_sound {fs : Facts} {ρ : Assignment} (valid : Holds ρ fs)
    (x y : Record) (ok : record fs x y) : x.evaluate ρ = y.evaluate ρ := by
  obtain ⟨tag,fields⟩ := Bool.and_eq_true_iff.mp ok
  simp only [Record.evaluate,of_decide_eq_true tag,Record.mk.injEq,true_and]
  refine mapped _ ?_ fields
  intro a b h
  obtain ⟨name,val⟩ := Bool.and_eq_true_iff.mp h
  simp only [of_decide_eq_true name,value_sound valid val]

def answer (fs : Facts) : Answer → Answer → Bool
  | .reject c,.reject d => decide (c = d)
  | .commit s ws,.commit t us => record fs s t && ws.isEqv us (record fs)
  | _,_ => false

theorem answer_sound {fs : Facts} {ρ : Assignment} (valid : Holds ρ fs)
    (x y : Answer) (ok : answer fs x y) : evaluateAnswer ρ x = evaluateAnswer ρ y := by
  cases x <;> cases y <;> simp only [answer,decide_eq_true_eq,Bool.and_eq_true] at ok
  · cases ok; rfl
  · contradiction
  · contradiction
  · simp only [evaluateAnswer,record_sound valid _ _ ok.1,
      mapped (·.evaluate ρ) (record_sound valid) ok.2]

theorem sound {fs : Facts} {ρ : Assignment} (valid : Holds ρ fs)
    {xs ys : List Answer} (ok : xs.isEqv ys (answer fs)) :
    xs.map (evaluateAnswer ρ) = ys.map (evaluateAnswer ρ) :=
  mapped _ (answer_sound valid) ok

end Fox.Equivalence.Outputs
