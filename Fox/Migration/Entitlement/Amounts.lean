import Fox.Migration.Entitlement.Balance

namespace Fox.Migration.Entitlement

def atPort (due : Pending) (p : String) : Balance := (due.lookup p).getD {}

def store (due : Pending) (port : String) (s : Balance) : Pending :=
  let rest := due.filter (·.1 != port)
  if s = {} then rest else (port,s) :: rest

def collect (summarize : Bool) (rules : Rules) (due : Pending)
    (e : String × Amount) : Option Pending := do
  let c ← rules.lookup e.1
  let total := (atPort due e.1).add e.2
  if !allowed c total then none
  let saved := carry c total
  return store due e.1 (if summarize then compress c saved else saved)

def forPort (port : String) (items : Items) : List Amount :=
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

theorem stored (due : Pending) (p q : String) (s : Balance) :
    atPort (store due p s) q = if p = q then s else atPort due q := by
  unfold atPort store
  split <;> by_cases same : p = q
  · subst p; simp_all [cleared]
  · simp [cleared,same]
  · subst p; simp
  · simp [List.lookup_cons,show (q == p) = false by simp [Ne.symm same],cleared,same]

-- A whole turn can contain several credits. Check all of them before
-- changing the stored lower bound at the boundary between two turns.
theorem totalsThen {summarize : Bool} {rules : Rules} {port : String} {c : Clause}
    (sel : rules.lookup port = some c) {items : Items} {due last : Pending} {actual : Balance}
    (ok : items.foldlM (collect summarize rules) due = some last)
    (bound : Covers c (atPort due port) actual) {rest : List Amount}
    (later : ∀ b, Covers c (atPort last port) b → Totals c b rest) :
    Totals c actual (forPort port items ++ rest) := by
  induction items generalizing due actual with
  | nil => cases ok; exact later _ bound
  | cons e items ih =>
    obtain ⟨p,z⟩ := e
    rw [List.foldlM_cons] at ok
    obtain ⟨t,step,tail⟩ := Option.bind_eq_some_iff.mp ok
    cases clause : rules.lookup p with
    | none => simp [collect,clause] at step
    | some rule =>
      by_cases good : allowed rule ((atPort due p).add z) <;>
        simp [collect,clause,good] at step
      subst t
      by_cases same : p = port
      · subst p
        rw [sel] at clause
        cases clause
        obtain ⟨head,next⟩ := advanceBound summarize bound good
        simp only [forPort,List.filterMap_cons]
        exact ⟨head,ih tail (by rw [stored,ite_eq_left rfl]; exact next)⟩
      · simpa [forPort,same] using ih tail
          (actual := actual) (by rw [stored,ite_eq_right same]; exact bound)

theorem totals {summarize : Bool} {rules : Rules} {port : String} {c : Clause}
    (sel : rules.lookup port = some c) {items : Items} {due last : Pending} {actual : Balance}
    (ok : items.foldlM (collect summarize rules) due = some last)
    (bound : Covers c (atPort due port) actual) :
    Totals c actual (forPort port items) := by
  simpa only [List.append_nil] using totalsThen sel ok bound (rest := []) (fun _ _ => trivial)

private def DistinctPorts (rules : Rules) (due : Pending) : Prop :=
  (due.map Prod.fst).Nodup ∧ due.map Prod.fst ⊆ rules.map Prod.fst

private theorem kept {summarize : Bool} {rules : Rules} {due after : Pending} {e}
    (valid : DistinctPorts rules due) (ok : collect summarize rules due e = some after) :
    DistinctPorts rules after := by
  obtain ⟨p,u,v⟩ := e
  cases h : rules.lookup p with
  | none => simp [collect,h] at ok
  | some c =>
    by_cases accept : allowed c ((atPort due p).add (u,v)) <;>
      simp [collect,h,accept] at ok
    subst after
    let rest := due.filter (·.1 != p)
    have sub : (rest.map Prod.fst).Sublist (due.map Prod.fst) :=
      List.Sublist.map Prod.fst (List.filter_sublist ..)
    have prev : DistinctPorts rules rest := ⟨valid.1.sublist sub,List.Subset.trans sub.subset valid.2⟩
    suffices ∀ s, DistinctPorts rules (store due p s) from this _
    intro s
    unfold store
    split
    · exact prev
    · have fresh : p ∉ rest.map Prod.fst := by simp [rest]
      obtain ⟨a,b,eq,_⟩ := List.lookup_eq_some_iff.mp h
      exact ⟨List.nodup_cons.mpr ⟨fresh,prev.1⟩,List.cons_subset.mpr ⟨by simp [eq],prev.2⟩⟩

/-- The number of pending entries is bounded by the contracted ports, regardless of
    the length of the continuation. -/
theorem bounded {summarize : Bool} {rules : Rules} {items : Items} {due : Pending}
    (ok : items.foldlM (collect summarize rules) [] = some due) :
    (due.map Prod.fst).Nodup ∧ due.length ≤ rules.length := by
  suffices ∀ first, DistinctPorts rules first →
      items.foldlM (collect summarize rules) first = some due → DistinctPorts rules due by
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
