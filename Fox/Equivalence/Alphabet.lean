import Fox.Equivalence.Ordinary
import Fox.Equivalence.Linked

namespace Fox.Equivalence
open Flow

-- All values in a bounded numeric domain, including scaled amounts.
-- A key pool or a finite sample of instants would need its own transfer proof.
def finite (ds : Table Domain) : Bool := ds.all fun (_,d) =>
  match d with
  | .number .. => true
  | _ => false

def tuples (ds : Table Domain) := Payload.rows [] [] [] ds

theorem tuples_iff {ds xs} (ok : finite ds) :
    xs ∈ tuples ds ↔ Payload.valid (fun _ => true) ds xs := by
  rw [tuples,Payload.mem_rows]
  induction ds generalizing xs with
  | nil => cases xs <;> rfl
  | cons field ds ih =>
    obtain ⟨_,d⟩ := field
    simp only [finite,List.all_cons,Bool.and_eq_true] at ok
    cases d <;> try cases ok.1
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [Payload.valid,Payload.fits,Payload.extend,reduceCtorEq,ite_false,
        Bool.and_eq_true,ih ok.2]

namespace Ordinary

def schema (m : Program) (fs : Fields) : Table Domain :=
  fs.map fun (name,t) => (name,(m.types.lookup t).get!)

def message (name : String) (fs : Fields) (xs : List Int) : Event :=
  .event ⟨name,fs.zipWith (fun field x => (field.1,Expr.num x)) xs⟩

def events (m : Program) : List Event :=
  [.wake] ++ (if m.runtime.canUndo then [.undo] else []) ++
    m.events.flatMap fun (name,fs) => if name == "after" then [] else
      (tuples (schema m fs)).map (message name fs)

theorem covered {m : Program} {name fs xs} (port : (name,fs) ∈ m.events)
    (external : name ≠ "after") (ok : finite (schema m fs))
    (valid : Payload.valid (fun _ => true) (schema m fs) xs) :
    message name fs xs ∈ events m := by
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨_,port,?_⟩
  simp only [beq_eq_false_iff_ne.mpr external,Bool.false_eq_true,ite_false]
  exact List.mem_map.mpr ⟨xs,(tuples_iff ok).mpr valid,rfl⟩

end Ordinary

namespace Linked

def accepted (m : Flow.Model) : List Delivery :=
  m.accepts.flatMap fun ep => (tuples (Host.schema m ep)).map (Host.message m ep)

theorem covered {m : Flow.Model} {ep xs} (port : ep ∈ m.accepts)
    (ok : finite (Host.schema m ep)) (valid : Payload.valid (fun _ => true) (Host.schema m ep) xs) :
    Host.message m ep xs ∈ accepted m :=
  List.mem_flatMap.mpr ⟨ep,port,List.mem_map.mpr ⟨xs,(tuples_iff ok).mpr valid,rfl⟩⟩

end Linked
end Fox.Equivalence
