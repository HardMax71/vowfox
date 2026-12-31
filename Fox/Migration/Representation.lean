import Fox.Migration.Transport

namespace Fox.Migration.Representation
open Coordinates

abbrev Rows := Table Record

private def pairs (rows : Rows) := rows.map fun (k,r) => (k,r.tag)

-- Extend the finite correspondence to all raw tags. The per-state
-- check below tests that this permutation really does realise the map.
def forward (rows : Rows) : Templates := fun k =>
  ⟨FrameMap.tags (pairs rows) k,((rows.lookup k).getD default).fields⟩

-- An untrusted proposal for a left inverse. No algebraic assumption about
-- an operation is used until the composed record passes reversible.
private def solve (key : String) (out : String × Expr) : Option Expr :=
  let v := Expr.var ("state_" ++ out.1)
  match out.2 with
  | .var x => if x == key then some v else none
  | .op "-" (.num c) (.var x) => if x == key then some (.op "-" (.num c) v) else none
  | .op "-" (.var x) (.num c) => if x == key then some (.op "+" v (.num c)) else none
  | .op "+" (.var x) (.num c) | .op "+" (.num c) (.var x) =>
    if x == key then some (.op "-" v (.num c)) else none
  | _ => none

def backward (m : Program) (rows : Rows) : Templates := fun dst =>
  let (k,r) := (rows.find? (fun p => p.2.tag == dst)).getD default
  let fields := (m.states.lookup k).getD []
  ⟨k,fields.map fun (x,_) =>
    (x,(r.fields.findSome? (solve ("state_" ++ x))).getD (.num 0))⟩

def exact (m n : Program) (rows : Rows) :=
  m.states.all fun (k,fs) =>
    let s := source k fs
    let t := forward rows k
    decide (rows.lookup k = some t) &&
      decide ((n.states.lookup t.tag).map (List.map Prod.fst) = some (t.fields.map Prod.fst)) &&
      reversible (forward rows) (backward m rows) s &&
      valid m n (forward rows) s

def check (m n : Program) (rows : Rows) :=
  exact m n rows && Transport.check (forward rows) m n

theorem agrees {m n rows} (ok : check m n rows) :
    Simulation.Agrees m.runtime n.runtime (Coordinates.apply (forward rows)) id :=
  Transport.agrees (FrameMap.injective (pairs rows)) (Bool.and_eq_true_iff.mp ok).2

-- Quantify over all field assignments, even those absent from the roster.
theorem roundTrip {m n rows k fs} (ok : check m n rows) (mem : (k,fs) ∈ m.states)
    (ρ : Assignment) :
    let s := (source k fs).evaluate ρ
    let t := Coordinates.apply (forward rows) s
    rows.lookup k = some (forward rows k) ∧
    Coordinates.apply (backward m rows) t = s ∧
    ((History.Cycle.validity m s.tag).Holds (s.assignment "state") ↔
      (History.Cycle.validity n t.tag).Holds (t.assignment "state")) := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 _ mem
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1,recover h.1.2 ρ,valid_iff h.2 ρ⟩

end Fox.Migration.Representation
