import Fox.Portable.Call

/- The models come from independently bound sources. Equality here
   preserves all clock and scheduling data, even when a finite closure
   of concrete ages or command identifiers would be impossible. -/
namespace Fox.Equivalence.Bound

mutual
private def nodeEq : (a b : Node) → Decidable (a = b)
  | .mk k i ⟨xs⟩, .mk l j ⟨ys⟩ =>
    if h : k = l ∧ i = j then
      match listEq xs ys with
      | .isTrue ht => .isTrue (by simp [h.1,h.2,ht])
      | .isFalse ht => .isFalse (by simp [ht])
    else .isFalse (by intro eq; cases eq; exact h ⟨rfl,rfl⟩)
termination_by structural a => a
private def listEq : (xs ys : List Node) → Decidable (xs = ys)
  | [],[] => .isTrue rfl
  | [],_::_ | _::_,[] => .isFalse (by simp)
  | x::xs,y::ys =>
    match nodeEq x y with
    | .isFalse h => .isFalse (by simp [h])
    | .isTrue h =>
      match listEq xs ys with
      | .isFalse t => .isFalse (by simp [t])
      | .isTrue t => .isTrue (by simp [h,t])
termination_by structural xs => xs
end

local instance : DecidableEq Node := nodeEq
deriving instance DecidableEq for Program
deriving instance DecidableEq for Flow.Role
deriving instance DecidableEq for Flow.Model
deriving instance DecidableEq for Journal.Book

def linked (a b : Flow.Model) := decide (a = b)

theorem linked_sound {a b} (ok : linked a b) (p : Flow.Population) (xs : List Portable.Linked.Input) :
    Portable.Linked.turns (Portable.Linked.attempt a) p xs =
      Portable.Linked.turns (Portable.Linked.attempt b) p xs := by
  rw [show a = b from of_decide_eq_true ok]

def journal (a b : Program) (j k : Journal.Spec) :=
  decide (Journal.executable a = Journal.executable b ∧ j = k)

theorem journal_sound {a b j k} (ok : journal a b j k)
    (book : Journal.Book) (xs : List Portable.Receipts.Post) :
    Portable.Receipts.turns (Portable.Receipts.attempt a j) book xs =
      Portable.Receipts.turns (Portable.Receipts.attempt b k) book xs := by
  obtain ⟨same,rfl⟩ := of_decide_eq_true ok
  have eq : Portable.Receipts.attempt a j = Portable.Receipts.attempt b j := by
    funext c x
    have wf (p : Program) : Journal.wellFormed (Journal.executable p) x.command =
        Journal.wellFormed p x.command := by cases x.command <;> rfl
    unfold Portable.Receipts.attempt Portable.Receipts.submit Journal.submitChecked
    rw [← wf a,← Journal.submit_executable a,same,Journal.submit_executable,wf b]
  rw [eq]

end Fox.Equivalence.Bound
