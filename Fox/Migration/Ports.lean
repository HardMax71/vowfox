import Fox.Migration.Transport

/- Pair routes by state and public port. Test the union of both alphabets,
   so an extra route in either edition cannot silently disappear. -/
namespace Fox.Migration.Ports
open Coordinates
open Prepared (Entry project findEntry select execute reverse_flag)

private def routes (m : Program) := m.routes.map project

private def atPort (m : Program) (s e : String) :=
  findEntry (routes m) s e

private def ports (m n : Program) := ((routes m ++ routes n).map Entry.event).eraseDups

private def pairedAt (m n : Program) (f : Templates) (k : String) (guard : Expr) (e : String) :=
  match atPort m k e,atPort n (f k).tag e with
  | none,none => true
  | some a,some b => Transport.compatibleOn guard f a b
  | _,_ => false

def check (m n : Program) (f : Templates) (k : String) (guard : Expr) :=
  (ports m n).all (pairedAt m n f k guard)

variable {m n : Program} {f : Templates} {guard : Expr}

private theorem hit {a : Entry} {k e : String} (ok : atPort m k e = some a) :
    a ∈ routes m ∧ a.state = k ∧ a.event = e := by
  exact ⟨List.mem_of_find?_eq_some ok,by simpa using List.find?_some ok⟩

private theorem paired {k} (ok : check m n f k guard) (e : String) :
    pairedAt m n f k guard e := by
  by_cases mem : e ∈ ports m n
  · exact List.all_eq_true.mp ok _ mem
  unfold pairedAt
  cases a : atPort m k e with
  | some x =>
    have h := hit a
    exact (mem (List.mem_eraseDups.mpr (List.mem_map.mpr
      ⟨x,List.mem_append_left _ h.1,h.2.2⟩))).elim
  | none =>
    cases b : atPort n (f k).tag e with
    | none => rfl
    | some x =>
      have h := hit b
      exact (mem (List.mem_eraseDups.mpr (List.mem_map.mpr
        ⟨x,List.mem_append_right _ h.1,h.2.2⟩))).elim

theorem decision (s e : Record) (ok : check m n f s.tag guard)
    (hs : guard.Holds (s.assignment "state" ++ e.assignment "event")) :
    n.runtime.run (Coordinates.apply f s) e =
      (m.runtime.run s e).map (Simulation.answer (Coordinates.apply f)) ∧
    n.runtime.reversible (Coordinates.apply f s) e = m.runtime.reversible s e := by
  rw [execute,execute,reverse_flag,reverse_flag]
  have h := paired ok e.tag
  unfold pairedAt at h
  let t := Coordinates.apply f s
  change (atPort n (f s.tag).tag e.tag).bind
    (select (t.assignment "state" ++ e.assignment "event")) =
      ((atPort m s.tag e.tag).bind (select (s.assignment "state" ++ e.assignment "event"))).map
        (Simulation.answer (Coordinates.apply f)) ∧
    ((atPort n (f s.tag).tag e.tag).map Entry.reversible).getD false =
      ((atPort m s.tag e.tag).map Entry.reversible).getD false
  cases a : atPort m s.tag e.tag <;> cases b : atPort n (f s.tag).tag e.tag <;>
    rw [a,b] at h <;> try contradiction
  · exact ⟨rfl,rfl⟩
  · rename_i x y
    change Transport.compatibleOn guard f x y = true at h
    refine ⟨Transport.rowOn h s e (hit a).2.1 hs,?_⟩
    simp only [Transport.compatibleOn,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1.1.1.2.2

end Fox.Migration.Ports
