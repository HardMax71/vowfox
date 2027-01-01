import Fox.Decision.Language

namespace Fox.Migration.Entitlement

inductive Window where
  | each
  | group (size : Nat)
  | running
  deriving BEq, DecidableEq, Repr

structure Clause where
  name : String
  field : String
  test : Expr
  window : Window := .each

abbrev Rules := Table Clause

def Clause.accepts (c : Clause) (x y : Int) : Bool :=
  c.test.holds [("oldValue",x),("newValue",y)]

def Clause.grouped (c : Clause) := c.window != .each

abbrev Amount := Int × Int
abbrev Items := Table Amount

structure Balance where
  count : Nat := 0
  prior : Int := 0
  proposed : Int := 0
  deriving BEq, DecidableEq, Repr, Inhabited

abbrev Pending := Table Balance

def Balance.add (s : Balance) (e : Amount) : Balance :=
  ⟨s.count+1,s.prior+e.1,s.proposed+e.2⟩

def dueNow (c : Clause) (s : Balance) : Bool :=
  match c.window with
  | .group n => s.count == n
  | _ => true

-- Running clauses retain both sums but do not depend on the length.
-- Completed groups start over. Incomplete groups carry no guarantee.
def carry (c : Clause) (s : Balance) : Balance :=
  match c.window with
  | .running => {s with count := 0}
  | _ => if dueNow c s then {} else s

def allowed (c : Clause) (s : Balance) :=
  !dueNow c s || c.accepts s.prior s.proposed

-- The specification reads the actual amounts. No budget or compression
-- enters this predicate.
def Totals (c : Clause) : Balance → List Amount → Prop
  | _, [] => True
  | s, e :: rest => allowed c (s.add e) ∧ Totals c (carry c (s.add e)) rest

/-- After every nonempty prefix the predicate holds on the two actual
    sums, even inside a turn with more than one request. -/
theorem prefixes {c : Clause} (running : c.window = .running)
    {xs : List Amount} (ok : Totals c {} xs) (i : Nat) (pos : 0 < i) (hi : i ≤ xs.length) :
    c.accepts ((xs.take i).map Prod.fst).sum ((xs.take i).map Prod.snd).sum := by
  suffices ∀ s, Totals c s xs →
      c.accepts (s.prior + ((xs.take i).map Prod.fst).sum)
        (s.proposed + ((xs.take i).map Prod.snd).sum) by
    simpa using this {} ok
  clear ok
  induction xs generalizing i with
  | nil => simp at hi; omega
  | cons e es ih =>
    intro s good
    obtain ⟨head,tail⟩ := good
    cases i with
    | zero => omega
    | succ k =>
      by_cases endHere : k = 0
      · simpa [endHere,allowed,dueNow,running,Balance.add] using head
      · simpa [carry,running,Balance.add,Int.add_assoc] using
          ih k (by omega) (by simpa using hi) _ tail

-- On a running floor or ceiling, only the surplus matters. Keeping a
-- lower bound allows positive cycles to close. A failed abstract step
-- must be replayed with the exact totals before it can count as a loss.
def floorTest := Expr.op (.cmp .ge) (.var "newValue") (.var "oldValue")
def ceilingTest := Expr.op (.cmp .le) (.var "newValue") (.var "oldValue")
def surplusLimit : Int := 32

def compress (c : Clause) (s : Balance) : Balance :=
  if c.window = .running ∧ c.test = floorTest then
    ⟨0,0,min surplusLimit (s.proposed-s.prior)⟩
  else if c.window = .running ∧ c.test = ceilingTest then
    ⟨0,min surplusLimit (s.prior-s.proposed),0⟩
  else s

def Covers (c : Clause) (saved actual : Balance) : Prop :=
  if c.window = .running ∧ c.test = floorTest then
    saved.proposed-saved.prior ≤ actual.proposed-actual.prior
  else if c.window = .running ∧ c.test = ceilingTest then
    saved.prior-saved.proposed ≤ actual.prior-actual.proposed
  else saved = actual

theorem advanceBound (summarize : Bool) {c : Clause} {s a : Balance} {e : Amount}
    (prior : Covers c s a) (ok : allowed c (s.add e)) :
    allowed c (a.add e) ∧ Covers c (if summarize then compress c (carry c (s.add e)) else carry c (s.add e)) (carry c (a.add e)) := by
  unfold Covers at prior ⊢
  unfold compress
  by_cases floor : c.window = .running ∧ c.test = floorTest
  · have law (z : Balance) : c.accepts z.prior z.proposed ↔ z.proposed ≥ z.prior := by
      unfold Clause.accepts
      rw [floor.2]
      change ((if z.proposed ≥ z.prior then (1 : Int) else 0) == 1) = true ↔ _
      split <;> simp_all
    simp only [ite_eq_left floor] at prior ⊢
    have old := (law (s.add e)).mp (by simpa [allowed,dueNow,floor.1] using ok)
    refine ⟨?_,?_⟩
    · simp [allowed,dueNow,floor.1,law]
      simp only [Balance.add] at old ⊢
      omega
    · cases summarize <;> simp only [Bool.false_eq_true,ite_false,ite_true,carry,floor.1,Balance.add] <;> omega
  by_cases ceiling : c.window = .running ∧ c.test = ceilingTest
  · have law (z : Balance) : c.accepts z.prior z.proposed ↔ z.proposed ≤ z.prior := by
      unfold Clause.accepts
      rw [ceiling.2]
      change ((if z.proposed ≤ z.prior then (1 : Int) else 0) == 1) = true ↔ _
      split <;> simp_all
    simp only [ite_eq_right floor,ite_eq_left ceiling] at prior ⊢
    have old := (law (s.add e)).mp (by simpa [allowed,dueNow,ceiling.1] using ok)
    refine ⟨?_,?_⟩
    · simp [allowed,dueNow,ceiling.1,law]
      simp only [Balance.add] at old ⊢
      omega
    · cases summarize <;> simp only [Bool.false_eq_true,ite_false,ite_true,carry,ceiling.1,Balance.add] <;> omega
  simp only [ite_eq_right floor,ite_eq_right ceiling] at prior ⊢
  subst a
  exact ⟨ok,by simp⟩

end Fox.Migration.Entitlement
