import Fox.Decision.Obligations

namespace Fox
open Expr

-- Evaluate the substitutions generated for "next" and "state" in the
-- original environment, then shadow only the corresponding record fields.
def Record.assignment (p : String) (r : Record) : Assignment :=
  r.fields.map fun (k,v) => (p ++ "_" ++ k, v.val [])

-- Mapping the values retains the first match, even with repeated keys.
theorem Table.lookup_map {α β} (xs : Table α) (k : String) (f : α → β) :
    (xs.map fun (name,v) => (name,f v)).lookup k = (xs.lookup k).map f := by
  rw [List.lookup_eq_findSome?,List.findSome?_map,List.lookup_eq_findSome?,List.map_findSome?]
  congr 1
  funext pair
  simp [apply_ite (Option.map f)]

private theorem lookup_subst (ρ : Assignment) (env : Values) (k : String) :
    ((env.lookup k).getD (.var k)).val ρ =
      ((env.map (fun x : String × Expr => (x.1, x.2.val ρ)) ++ ρ).lookup k).getD 0 := by
  rw [List.lookup_append,Table.lookup_map]
  cases env.lookup k <;> rfl

theorem subst_preserves_semantics (e : Expr) (ρ : Assignment) (env : Values) :
    (e.subst env).val ρ = e.val (env.map (fun x : String × Expr => (x.1, x.2.val ρ)) ++ ρ) := by
  induction e with
  | var k => exact lookup_subst ρ env k
  | choose p x y ip ix iy => simp only [subst,val,ip,ix,iy]
  | op op a b ih il => simp only [subst,val,ih,il]
  | _ => rfl

theorem updated_fields (p : String) (r : Record) (e : Expr) (ρ : Assignment) :
    (replaceFields p r.fields e).Holds ρ ↔
      e.Holds ((r.evaluate ρ).assignment p ++ ρ) := by
  simp [Holds, replaceFields, subst_preserves_semantics, Record.assignment,
    Record.evaluate, List.map_map, Function.comp_def, val]

@[simp] theorem truth_iff (b : Bool) (ρ) : (Expr.truth b).Holds ρ ↔ b = true := by
  cases b <;> simp [Holds, val]

private theorem fields_iff (a b : Values) (ρ : Assignment) :
    (sameFields a b).Holds ρ ↔
      a.map (fun (k,v) => (k,Expr.num (v.val ρ))) =
      b.map (fun (k,v) => (k,Expr.num (v.val ρ))) := by
  induction a generalizing b with
  | nil => cases b <;> simp [sameFields]
  | cons x a ih =>
    rcases x with ⟨k,v⟩
    cases b with
    | nil => simp [sameFields]
    | cons y b =>
      rcases y with ⟨l,w⟩
      by_cases h : k = l
      · subst l
        simp only [sameFields, ite_true, beq_self_eq_true, conj_holds, ih]
        simp [Holds,val]
      · simp [sameFields,h]

theorem work_iff (a b : List Record) (ρ : Assignment) :
    (sameWork a b).Holds ρ ↔ a.map (·.evaluate ρ) = b.map (·.evaluate ρ) := by
  induction a generalizing b with
  | nil => cases b <;> simp [sameWork]
  | cons x a ih =>
    cases b with
    | nil => simp [sameWork]
    | cons y b =>
      by_cases h : x.tag = y.tag
      · simp [sameWork, h, fields_iff, ih, Record.evaluate]
      · simp [sameWork, h, Record.evaluate]

-- Step contracts inspect the actual destination and the entire ordered
-- output list. A postcondition sees the evaluated destination as "next".
def Claim.Satisfied (c : Claim) (ρ : Assignment) (a : Answer) : Prop :=
  if c.forbidden ≠ "" then ∀ w ∈ a.work, w.tag ≠ c.forbidden
  else match a with
    | .reject code => c.reason = code
    | .commit t ws =>
      c.target = t.tag ∧
      (match c.fields with
        | some fs => ({tag := c.target, fields := fs} : Record).evaluate ρ = t
        | none => c.guarantee.Holds (t.assignment "next" ++ ρ)) ∧
      (match c.work with
        | some wanted => ws = wanted.map (·.evaluate ρ)
        | none => True)

theorem contract_preserved (c : Claim) (d : Answer) (ρ : Assignment) :
    (c.met d).Holds ρ ↔ c.Satisfied ρ (evaluateAnswer ρ d) := by
  by_cases forbidden : c.forbidden = ""
  · cases d with
    | reject => simp [Claim.met, Claim.Satisfied, forbidden, evaluateAnswer]
    | commit t ws =>
      by_cases same : c.target = t.tag
      · cases hf : c.fields <;> cases hw : c.work <;>
          simp [Claim.met, Claim.Satisfied, forbidden, evaluateAnswer, same, hf, hw,
            work_iff, fields_iff, updated_fields] <;> simp [Record.evaluate]
      · simp [Claim.met, Claim.Satisfied, forbidden, evaluateAnswer, same, Record.evaluate]
  · cases d <;> simp [Claim.met, Claim.Satisfied, forbidden, evaluateAnswer, Result.work, Record.evaluate]

def Domain.Contains (t : Domain) (v : Int) : Prop :=
  match t with
  | .key => True
  | .number lo hi => lo ≤ v ∧ v ≤ hi
  | .instant => 0 ≤ v ∧ v ≤ (2^63-1 : Nat)

theorem bounds_iff (t : Domain) (v : Expr) (ρ : Assignment) :
    (t.bounds v).Holds ρ ↔ t.Contains (v.val ρ) := by
  cases t <;> simp only [Domain.bounds, Domain.Contains, conj_holds, yes_holds] <;> simp [Holds, val] <;> omega

def Program.Fits (m : Program) (schema : Schema) (r : Record) : Prop :=
  ∃ fs, schema.lookup r.tag = some fs ∧ fs.map Prod.fst = r.fields.map Prod.fst ∧
    ∀ x ∈ fs, ∃ t v, m.types.lookup x.2 = some t ∧ r.fields.lookup x.1 = some (.num v) ∧ t.Contains v

def Program.WellTyped (m : Program) : Answer → Prop
  | .reject _ => True
  | .commit t ws => m.Fits m.states t ∧ ∀ w ∈ ws, m.Fits m.sinks w

theorem field_lookup (vs : Values) (k : String) (ρ : Assignment) :
    (vs.map (fun x : String × Expr => (x.1,Expr.num (x.2.val ρ)))).lookup k =
      (vs.lookup k).map (fun v => Expr.num (v.val ρ)) :=
  Table.lookup_map vs k (fun v => Expr.num (v.val ρ))

private theorem safe_record_iff (m : Program) (schema : Schema) (r : Record) (ρ : Assignment) :
    (m.safeRecord schema r).Holds ρ ↔ m.Fits schema (r.evaluate ρ) := by
  cases hs : schema.lookup r.tag with
  | none => simp [Program.safeRecord, Program.Fits, hs, Record.evaluate]
  | some fs =>
    by_cases names : fs.map Prod.fst = r.fields.map Prod.fst
    · simp only [Program.safeRecord, Program.Fits, hs, names, Record.evaluate, beq_self_eq_true,
        ite_true, SchemaSet.bounds, every_holds, List.forall_mem_map, field_lookup, List.map_map, Function.comp_def]
      simp only [Option.some.injEq, exists_eq_left', names, eq_self, true_and]
      apply forall_congr'
      intro x
      apply forall_congr'
      intro hx
      cases ht : m.types.lookup x.2 <;> cases hv : r.fields.lookup x.1 <;> simp [bounds_iff]
    · simp [Program.safeRecord, Program.Fits, hs, Record.evaluate, names, List.map_map, Function.comp_def]

theorem safe_output_iff (m : Program) (d : Answer) (ρ : Assignment) :
    (m.safeOutput d).Holds ρ ↔ m.WellTyped (evaluateAnswer ρ d) := by
  cases d <;> simp [Program.safeOutput, Program.WellTyped, evaluateAnswer, safe_record_iff]

end Fox
