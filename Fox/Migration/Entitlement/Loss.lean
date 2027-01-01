import Fox.Migration.Entitlement
import Fox.Equivalence.Overdue

/- A refutation must be a possible history from the supplied age. Unlike
   the universal proof, the witness uses elapsed delays, never a choice
   of abstract clock readings. Read the credits from each policy separately. -/
namespace Fox.Migration.Entitlement.Loss
open Fox.Equivalence Ordinary

abbrev Input (es : List Event) := Nat × {e // e ∈ es}

structure Deficit where
  credit : Nat
  prior : Int
  proposed : Int
  deriving DecidableEq, Repr

private def scan (i : Nat) (a b : Int) : List Int → List Int → Option Deficit
  | x :: xs, y :: ys =>
    if b+y < a+x then some ⟨i+1,a+x,b+y⟩
    else scan (i+1) (a+x) (b+y) xs ys
  | _, _ => none

private theorem scanned {i a b xs ys d} (start : a ≤ b)
    (ok : scan i a b xs ys = some d) :
    ∃ k, 0 < k ∧ k ≤ xs.length ∧ d.credit = i+k ∧
      d.prior = a + (xs.take k).sum ∧ d.proposed = b + (ys.take k).sum ∧
      d.proposed < d.prior ∧
      ∀ j < k, a + (xs.take j).sum ≤ b + (ys.take j).sum := by
  induction xs generalizing i a b ys with
  | nil => cases ys <;> contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [scan] at ok
      split at ok
      · rename_i lt
        cases ok
        refine ⟨1,by decide,by simp,rfl,by simp,by simp,lt,?_⟩
        intro j hj
        have : j = 0 := by omega
        simpa [this] using start
      · rename_i ge
        obtain ⟨k,pos,len,idx,old,new,lt,earlier⟩ := ih (by omega : a+x ≤ b+y) ok
        refine ⟨k+1,by omega,by simpa using len,by omega,?_,?_,lt,?_⟩
        · simpa [Int.add_assoc] using old
        · simpa [Int.add_assoc] using new
        intro j hj
        cases j with
        | zero => simpa using start
        | succ j => simpa [Int.add_assoc] using earlier j (by omega)

def first (xs ys : List Int) : Option Deficit :=
  if xs.length = ys.length then scan 0 0 0 xs ys else none

def Earliest (xs ys : List Int) (d : Deficit) : Prop :=
  xs.length = ys.length ∧ 0 < d.credit ∧ d.credit ≤ xs.length ∧
  d.prior = (xs.take d.credit).sum ∧ d.proposed = (ys.take d.credit).sum ∧
  d.proposed < d.prior ∧
  ∀ j < d.credit, (xs.take j).sum ≤ (ys.take j).sum

theorem earliest {xs ys d} (ok : first xs ys = some d) : Earliest xs ys d := by
  unfold first at ok
  split at ok
  · rename_i same
    obtain ⟨k,hk,len,idx,old,new,lt,earlier⟩ := scanned (by decide : (0 : Int) ≤ 0) ok
    simp only [Nat.zero_add,Int.zero_add] at idx old new earlier
    rw [Earliest,idx]
    exact ⟨same,hk,len,old,new,lt,earlier⟩
  · contradiction

variable {es : List Event}

def check (p field : String) (a b : Ordinary.Model) (root : Overdue.Saved)
    (xs : List (Input es)) : Option Deficit := do
  let (l,_) ← run (Overdue.step a es) root xs
  let (r,_) ← run (Overdue.step b es) root xs
  first (amounts p field (l.map Prod.fst)) (amounts p field (r.map Prod.fst))

-- Keep the refutation attached to the exact word accepted by the CLI.
def Refutes (rules : Rules) (a b : Ordinary.Model) (root : Overdue.Saved)
    (xs : List (Input es)) (d : Deficit) : Prop :=
  ∃ p c, rules.lookup p = some c ∧ c.window = .running ∧ c.test = floorTest ∧
    ∃ l r s t, run (Overdue.step a es) root xs = some (l,s) ∧
      run (Overdue.step b es) root xs = some (r,t) ∧
      Earliest (amounts p c.field (l.map Prod.fst)) (amounts p c.field (r.map Prod.fst)) d ∧
      ¬ Honours rules (l.map Prod.fst) (r.map Prod.fst)

-- No assumptions on the cycle finder, path length or proposal. The same
-- nonnegative delays must define both runs from the real initial clock.
theorem sound {rules : Rules} {p : String} {c : Clause} {a b root d} {xs : List (Input es)}
    (sel : rules.lookup p = some c) (running : c.window = .running) (test : c.test = floorTest)
    (ok : check p c.field a b root xs = some d) :
    Refutes rules a b root xs d := by
  refine ⟨p,c,sel,running,test,?_⟩
  obtain ⟨⟨l,s⟩,hl,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨r,t⟩,hr,done⟩ := Option.bind_eq_some_iff.mp rest
  have found := earliest done
  refine ⟨l,r,s,t,hl,hr,found,?_⟩
  intro allowed
  obtain ⟨_,_,len,old,new,lt,_⟩ := found
  rw [old,new] at lt
  exact Int.not_le.mpr lt ((allowed.floor sel running test).2 _ len)

def verify (rules : Rules) (a b : Ordinary.Model) (root : Overdue.Saved)
    (xs : List (Input es)) : Option {d // Refutes rules a b root xs d} := do
  let p ← floorPort rules
  match sel : rules.lookup p with
  | none => none
  | some c =>
    if law : c.window = .running ∧ c.test = floorTest then
      match h : check p c.field a b root xs with
      | none => none
      | some d => some ⟨d,sound sel law.1 law.2 h⟩
    else none

end Fox.Migration.Entitlement.Loss
