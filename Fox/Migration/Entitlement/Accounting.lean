import Fox.Migration.Entitlement.Amounts
import Fox.Equivalence.Ordinary

namespace Fox.Migration.Entitlement
open Fox.Equivalence.Ordinary

-- Every key includes the whole saved frame, including the undo stack.
abbrev Bounds := List (State × Nat)

inductive Mode where
  | capped
  | exact
  | potential (bounds : Bounds)

def floorPort : Rules → Option String
  | [(p,c)] => if c.window = .running ∧ c.test = floorTest then some p else none
  | _ => none

private theorem floor_selected {rules : Rules} {p q : String} {c : Clause}
    (only : floorPort rules = some p) (sel : rules.lookup q = some c) :
    p = q ∧ c.window = .running ∧ c.test = floorTest := by
  unfold floorPort at only
  split at only
  · rename_i k rule
    split at only <;> try contradiction
    cases only
    by_cases h : q = p
    · subst q
      simp at sel
      subst rule
      exact ⟨rfl,by assumption⟩
    · simp [List.lookup_cons,show (q == p) = false by simp [h]] at sel
  · contradiction

-- A proposed bound is checked against the surplus AFTER checking every
-- credit in the turn. No unmatched work can be hidden by this operation.
private def retain (mode : Mode) (rules : Rules) (s : State) (due : Pending) :
    Option Pending := do
  let .potential table := mode | return due
  let p ← floorPort rules
  let (_,n) ← table.find? fun row => decide (row.1 = s)
  let a := atPort due p
  guard ((n : Int) ≤ a.proposed - a.prior)
  return store [] p ⟨0,0,n⟩

private theorem retained {mode rules s due saved} {port : String} {c : Clause} {actual}
    (sel : rules.lookup port = some c)
    (ok : retain mode rules s due = some saved)
    (prior : Covers c (atPort due port) actual) :
    Covers c (atPort saved port) actual := by
  cases mode with
  | capped | exact => cases ok; exact prior
  | potential table =>
    cases h : floorPort rules with
    | none => simp [retain,h] at ok
    | some p =>
      obtain ⟨rfl,simple⟩ := floor_selected h sel
      cases row : table.find? (fun r => decide (r.1 = s)) with
      | none => simp [retain,h,row] at ok
      | some entry =>
        obtain ⟨_,n⟩ := entry
        by_cases le : (n : Int) ≤ (atPort due p).proposed - (atPort due p).prior
        · simp [retain,h,row,le,guard,failure,Alternative.failure] at ok
          subst saved
          rw [stored,ite_eq_left rfl]
          simp only [Covers,ite_eq_left simple,Int.sub_zero] at prior ⊢
          exact Int.le_trans le prior
        · simp [retain,h,row,le,guard,failure,Alternative.failure] at ok

private def capped : Mode → Bool
  | .capped => true
  | _ => false

def account (mode : Mode) (rules : Rules) (s : State) (due : Pending) (items : Items) :
    Option Pending := do
  let last ← items.foldlM (collect (capped mode) rules) due
  retain mode rules s last

theorem account_totals {mode rules s due items saved} {port : String} {c : Clause}
    {actual : Balance} {rest : List Amount}
    (sel : rules.lookup port = some c)
    (ok : account mode rules s due items = some saved)
    (bound : Covers c (atPort due port) actual)
    (later : ∀ b, Covers c (atPort saved port) b → Totals c b rest) :
    Totals c actual (forPort port items ++ rest) := by
  obtain ⟨last,fold,kept⟩ := Option.bind_eq_some_iff.mp ok
  exact totalsThen sel fold bound (fun b h => later b (retained sel kept h))

end Fox.Migration.Entitlement
