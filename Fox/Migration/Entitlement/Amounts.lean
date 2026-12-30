import Fox.Decision.Language

namespace Fox.Migration.Entitlement

structure Clause where
  name : String
  field : String
  test : Expr
  perPair : Bool := false

abbrev Rules := Table Clause

def Clause.accepts (c : Clause) (x y : Int) : Bool :=
  c.test.holds [("oldValue",x),("newValue",y)]

abbrev Amount := Int × Int
abbrev Pending := Table Amount

-- Return the prior amounts when this request completes a pair.
def visit (due : Pending) (e : String × Amount) : Pending × Option Amount :=
  match due.lookup e.1 with
  | none => (e :: due,none)
  | some first => (due.filter (·.1 != e.1),some first)

def accumulate (rules : Rules) (due : Pending) (e : String × Amount) : Option Pending := do
  let c ← rules.lookup e.1
  let (rest,prior) := visit due e
  let some (x,y) := prior | return rest
  if c.accepts (x + e.2.1) (y + e.2.2) then return rest else none

-- Independent specification. For one port, compare disjoint consecutive
-- pairs of amounts. A lone trailing request has no completed total.
def Totals (c : Clause) : Option Amount → List Amount → Prop
  | _, [] => True
  | none, p :: rest => Totals c (some p) rest
  | some (x,y), (u,v) :: rest => c.accepts (x+u) (y+v) ∧ Totals c none rest

def forPort (port : String) (items : Pending) : List Amount :=
  items.filterMap fun (p,z) => if p = port then some z else none

private theorem cleared (p q : String) (due : Pending) :
    (due.filter (·.1 != p)).lookup q = if p = q then none else due.lookup q := by
  by_cases same : p = q
  · subst p
    simp [List.lookup_eq_none_iff,ne_comm]
  rw [ite_eq_right same]
  induction due with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨k,v⟩ := e
    by_cases h : k = p
    · subst k
      have diff : (q == p) = false := by simp [Ne.symm same]
      simp [List.lookup_cons,diff,ih]
    simp [List.lookup_cons,h,ih]

theorem totals {rules : Rules} {port : String} {c : Clause}
    (sel : rules.lookup port = some c) {items due last : Pending}
    (ok : items.foldlM (accumulate rules) due = some last) :
    Totals c (due.lookup port) (forPort port items) := by
  induction items generalizing due with
  | nil => simp [forPort,Totals]
  | cons e items ih =>
    obtain ⟨p,u,v⟩ := e
    rw [List.foldlM_cons] at ok
    obtain ⟨t,step,tail⟩ := Option.bind_eq_some_iff.mp ok
    have saved := ih tail
    cases clause : rules.lookup p with
    | none => simp [accumulate,clause] at step
    | some rule =>
      cases pending : due.lookup p with
      | none =>
        simp [accumulate,visit,clause,pending] at step
        subst t
        by_cases same : p = port
        · subst p
          simpa [forPort,pending,Totals] using saved
        · have diff : (port == p) = false := by simp [Ne.symm same]
          simpa [forPort,same,List.lookup_cons,diff] using saved
      | some amount =>
        obtain ⟨x,y⟩ := amount
        by_cases valid : rule.accepts (x+u) (y+v) <;>
          simp [accumulate,visit,clause,pending,valid] at step
        subst t
        rw [cleared] at saved
        by_cases same : p = port
        · subst p
          rw [sel] at clause
          cases clause
          simpa [forPort,pending,Totals,valid] using saved
        · simpa [forPort,same] using saved

private def DistinctPorts (rules : Rules) (due : Pending) : Prop :=
  (due.map Prod.fst).Nodup ∧ due.map Prod.fst ⊆ rules.map Prod.fst

private theorem kept {rules : Rules} {due after : Pending} {e}
    (valid : DistinctPorts rules due) (ok : accumulate rules due e = some after) :
    DistinctPorts rules after := by
  obtain ⟨p,u,v⟩ := e
  cases h : rules.lookup p with
  | none => simp [accumulate,h] at ok
  | some c =>
    cases prev : due.lookup p with
    | none =>
      simp [accumulate,visit,h,prev] at ok
      subst after
      have fresh : p ∉ due.map Prod.fst := by
        intro found
        obtain ⟨e,mem,eq⟩ := List.mem_map.mp found
        simpa [eq] using List.lookup_eq_none_iff.mp prev e mem
      obtain ⟨a,b,eq,_⟩ := List.lookup_eq_some_iff.mp h
      exact ⟨List.nodup_cons.mpr ⟨fresh,valid.1⟩,List.cons_subset.mpr ⟨by simp [eq],valid.2⟩⟩
    | some old =>
      obtain ⟨x,y⟩ := old
      by_cases accept : c.accepts (x+u) (y+v) <;>
        simp [accumulate,visit,h,prev,accept] at ok
      subst after
      have sub := List.Sublist.map Prod.fst
        (List.filter_sublist (l := due) (p := fun e => e.1 != p))
      exact ⟨valid.1.sublist sub, List.Subset.trans sub.subset valid.2⟩

/-- The number of pending entries is bounded by the contracted ports, regardless of
    the length of the continuation. -/
theorem bounded {rules : Rules} {items due : Pending}
    (ok : items.foldlM (accumulate rules) [] = some due) :
    (due.map Prod.fst).Nodup ∧ due.length ≤ rules.length := by
  suffices ∀ first, DistinctPorts rules first →
      items.foldlM (accumulate rules) first = some due → DistinctPorts rules due by
    obtain ⟨unique,sub⟩ := this [] (by simp [DistinctPorts]) ok
    exact ⟨unique,by simpa using unique.length_le_of_subset sub⟩
  clear ok
  induction items with
  | nil =>
    intro first h eq
    cases eq
    exact h
  | cons e items ih =>
    intro first h eq
    rw [List.foldlM_cons] at eq
    obtain ⟨next,step,tail⟩ := Option.bind_eq_some_iff.mp eq
    exact ih next (kept h step) tail

end Fox.Migration.Entitlement
