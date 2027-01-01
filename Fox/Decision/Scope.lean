import Fox.Decision.Language

namespace Fox

-- Use the same first-match lookup as substitution. Later duplicates in
-- a single row cannot make a missing or incompatible field available.
def Table.common {α} [DecidableEq α] (rows : List (Table α)) : Table α :=
  match rows with
  | [] => []
  | [row] => row
  | first :: _ => first.filter fun (k,v) => rows.all fun row => decide (row.lookup k = some v)

theorem Table.lookup_common {α} [DecidableEq α] {rows : List (Table α)} {k : String} {v : α} :
    (Table.common rows).lookup k = some v ↔ rows ≠ [] ∧ ∀ row ∈ rows, row.lookup k = some v := by
  match rows with
  | [] | [_] => simp [Table.common]
  | first :: next :: rest =>
    let rows := first :: next :: rest
    let keep := fun (f : String × α) => rows.all fun row => decide (row.lookup f.1 = some f.2)
    change (first.filter keep).lookup k = some v ↔ _
    constructor
    · intro h
      obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp h
      have mem : (k,v) ∈ first.filter keep := by rw [eq]; simp
      exact ⟨by simp, by simpa [keep,rows] using (List.mem_filter.mp mem).2⟩
    · rintro ⟨_,all⟩
      have ok : keep (k,v) := by simpa [keep,rows] using all
      obtain ⟨l,r,parts,none⟩ := List.lookup_eq_some_iff.mp (all first (by simp))
      rw [parts,List.filter_append,List.filter_cons_of_pos ok]
      exact List.lookup_eq_some_iff.mpr ⟨_,_,rfl,fun x hx => none x (List.mem_filter.mp hx).1⟩

def bindingTypes (part : Node) (fs : Fields) : Check Fields :=
  ((part.one "bindings").all "binding").mapM fun b => do
    return (b.parts.back!.kind,← lookup b fs (b.word 0))

-- Check references while the arguments of policy calls are still visible.
-- Only a qualified field read can require agreement across variants.
def Fields.shared (node : Node) (side : String) (rows : List Fields) : Check Fields := do
  let common := Table.common rows
  if rows.length > 1 then
    let refs := Node.fold (α := String × List (Nat × String)) (fun k line parts =>
      match k, parts with
      | "atom", [(owner,_),(".",_),(f,_)] =>
        (k,if owner == side then [(line,f)] else [])
      | _, _ => (k,parts.flatMap Prod.snd)) node
    for (line,f) in refs.2 do
      if (common.lookup f).isNone then
        if rows.any fun row => (row.lookup f).isNone then
          throw s!"line {line}: unknown {side}.{f}"
        throw s!"line {line}: inconsistent type of {side}.{f}"
  return common

def Schema.sharedState (states : Schema) (node : Node) (names : List String) : Check Fields := do
  Fields.shared node "state" (← names.mapM (lookup node states))

-- Aliases may refer to different source fields on different patterns.
-- Compare their names and types after resolving each pattern separately.
def Schema.blockScope (states : Schema) (block : Node) : Check (Fields × Fields) := do
  let pats := block.all "pattern"
  let fields ← Schema.sharedState states block (pats.map (·.word 0))
  let mut expected : Option Fields := none
  for pat in pats do
    let names ← bindingTypes pat (← lookup pat states (pat.word 0))
    if let some prev := expected then
      ensure pat (prev.length == names.length && prev.all names.contains)
        "inconsistent bindings in shared state block"
    else
      expected := some names
  return (expected.getD [],fields)

end Fox
