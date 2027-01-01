import Fox.Migration.Preimage

/- The solver suggests a word. This checker instead runs the two actual
   machines, starting at the saved age. A successful comparison licenses
   the next step from the mapped successor. -/
namespace Fox.Migration.Distinguish
open Fox.Equivalence FrameMap

abbrev Word := List (Nat × Ordinary.Event)

def separates (a b : Ordinary.Model) (f : Map) (s : Ordinary.State) (age : Nat) :
    Word → Bool
  | [] => a.delay s.current != b.delay (f s.current)
  | (now,e)::xs =>
    if now < age then false else
    match Ordinary.call a s (now,e), Ordinary.call b (Simulation.frame f s) (now,e) with
    | some l, some r =>
      if project f l = r then separates a b f l.2 (now - l.1.2) xs else true
    | _,_ => false

theorem refutes {a b f s age xs} (found : separates a b f s age xs) :
    ¬ Safe a b f (fun _ => True) s := by
  rintro ⟨R,root,step⟩
  induction xs generalizing s age with
  | nil => simp [separates,(step s root).1] at found
  | cons x xs ih =>
    obtain ⟨now,e⟩ := x
    obtain ⟨eq,next⟩ := (step s root).2 (now,e) trivial
    rw [separates,eq] at found
    split at found
    · contradiction
    cases out : Ordinary.call a s (now,e) with
    | none => simp [out] at found
    | some l =>
      simp only [out,Option.map_some,ite_true] at found
      exact ih found (next l.1 l.2 out)

end Fox.Migration.Distinguish
