import Lean.Data.Json
import Std.Data.TreeMap.Raw.Lemmas
import Std.Data.TreeMap.Raw.WF

namespace Fox.CLI.JsonObject
open Lean (Json)

-- Model the outer object by its lookups. A proof about payloads should
-- not have to reduce the balancing operations of the JSON tree.
abbrev Lookup := String → Option Json

def Reads (j : Json) (f : Lookup) : Prop :=
  ∃ t, j = .obj t ∧ t.WF ∧ ∀ k, t[k]? = f k

-- Convert the tree comparison to equality once in Reads.set. On literal
-- field names the kernel can then skip the lexicographic comparison.
def put (f : Lookup) (name : String) (value : Json) : Lookup :=
  fun k => if name = k then some value else f k

theorem Reads.set {j f} (h : Reads j f) (name value) :
    Reads (j.setObjVal! name value) (put f name value) := by
  obtain ⟨t,rfl,wf,read⟩ := h
  refine ⟨_,rfl,wf.insert,fun k => ?_⟩
  simp only [Std.TreeMap.Raw.getElem?_insert wf,read,Std.compare_eq_iff_eq,put]

-- Test the key first so unrelated lookups reduce even when the value is unknown.
def put? (f : Lookup) (name : String) (value : Option Json) : Lookup :=
  fun k => if name = k then value.or (f k) else f k

theorem Reads.set? {j f} (h : Reads j f) (name : String) (value : Option Json) :
    Reads (value.elim j (j.setObjVal! name)) (put? f name value) := by
  cases value with
  | none =>
    have eq : put? f name none = f := by funext k; simp [put?,Option.or]
    rw [eq]; exact h
  | some v => exact h.set name v

theorem Reads.found {j f} (h : Reads j f) {k x} (ok : f k = some x) :
    j.getObjVal? k = .ok x := by
  obtain ⟨t,rfl,_,read⟩ := h
  rw [Json.getObjVal?,Std.TreeMap.Raw.get?_eq_getElem?,read,ok]
  rfl

theorem Reads.missing {j f} (h : Reads j f) {k} (absent : f k = none) :
    (j.getObjVal? k).toOption = none := by
  obtain ⟨t,rfl,_,read⟩ := h
  rw [Json.getObjVal?,Std.TreeMap.Raw.get?_eq_getElem?,read,absent]
  rfl

def insert (f : Lookup) (pair : String × Json) : Lookup := put f pair.1 pair.2

private theorem many {t : Std.TreeMap.Raw String Json compare} {f}
    (h : Reads (.obj t) f) (xs : List (String × Json)) :
    Reads (.obj (t.insertMany xs)) (xs.foldl insert f) := by
  induction xs generalizing t f with
  | nil => exact h
  | cons pair xs ih =>
    obtain ⟨k,v⟩ := pair
    rw [Std.TreeMap.Raw.insertMany_cons]
    exact ih (h.set k v)

theorem fromList (xs : List (String × Json)) :
    Reads (Json.mkObj xs) (xs.foldl insert (fun _ => none)) := by
  unfold Json.mkObj
  rw [Std.TreeMap.Raw.ofList_eq_insertMany_empty]
  exact many ⟨_,rfl,Std.TreeMap.Raw.WF.empty,fun _ => rfl⟩ xs

end Fox.CLI.JsonObject
