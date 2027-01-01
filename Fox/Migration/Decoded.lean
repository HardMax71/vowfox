import Fox.Migration.Partition

/- The decoder produces concrete records. Symbolic conversion proofs start
   with a declared schema and an assignment. Reconstitute each record from
   its own assignment so that a missing, reordered or unevaluated field
   cannot be mistaken for a value in that domain. -/
namespace Fox.Migration.Decoded
open Fox.Equivalence FrameMap

def represents (m : Program) (r : Record) : Bool :=
  match m.states.lookup r.tag with
  | none => false
  | some fs =>
    decide ((Coordinates.source r.tag fs).evaluate (r.assignment "state") = r) &&
      (History.Cycle.validity m r.tag).holds (r.assignment "state")

def accepts (m : Program) (s : Ordinary.State) :=
  (s.current :: s.stack).all (represents m)

variable {m n : Program} {s : Ordinary.State} {r : Record} {rs : Guarded.Rules} {f : Map}

theorem represented (ok : represents m r) :
    Guarded.Admitted m r ∧
    (Coordinates.source r.tag ((m.states.lookup r.tag).getD [])).evaluate
      (r.assignment "state") = r := by
  unfold represents at ok
  cases h : m.states.lookup r.tag with
  | none => simp [h] at ok
  | some fs =>
    simp only [h,Bool.and_eq_true,decide_eq_true_eq,Expr.holds,beq_iff_eq] at ok
    obtain ⟨l,t,eq,_⟩ := List.lookup_eq_some_iff.mp h
    exact ⟨⟨r.tag,fs,r.assignment "state",by rw [eq]; simp,ok.1.symm,ok.2⟩,ok.1⟩

-- The map used for future calls is an index. No caller can supply a
-- different function for writing the replacement.
inductive Method (m n : Program) (rs : Guarded.Rules) : Map → Type where
  | finite (domain : List Record) (rows : Conversion.Rows) (ok : Conversion.exactOn rs domain rows) :
      Method m n rs (Conversion.forward rows)
  | template (rows : Representation.Rows) (ok : Representation.exact m n rows) :
      Method m n rs (Coordinates.apply (Representation.forward rows))
  | guarded (ok : Guarded.check m n rs) : Method m n rs (Guarded.forward rs)
  | partition (ok : Guarded.check m n rs) : Method m n rs (Partition.image m rs)

def Method.back : Method m n rs f → Map
  | .finite _ rows _ => Conversion.inverse rows
  | .template rows _ => Coordinates.apply (Representation.backward m rows)
  | .guarded _ | .partition _ => Coordinates.apply (Guarded.inverse m rs)

-- Only test premises that do not already follow from the decoded schema
-- and the global proof. A template can implement several guarded clauses.
def Method.acceptsRoot (method : Method m n rs f) (s : Ordinary.State) : Bool :=
  match method with
  | .finite domain _ _ =>
    (s.current :: s.stack).all fun r => domain.any fun old => decide (old = r)
  | .template rows _ =>
    (s.current :: s.stack).all fun r =>
      decide (Conversion.select rs r = [Coordinates.apply (Representation.forward rows) r])
  | .guarded _ | .partition _ => true

theorem Method.sound (method : Method m n rs f) (read : accepts m s)
    (ok : method.acceptsRoot s) :
    (∀ r ∈ s.current :: s.stack, Conversion.select rs r = [f r]) ∧
    Simulation.frame method.back (Simulation.frame f s) = s := by
  have every := List.all_eq_true.mp read
  cases method with
  | finite domain rows exactOn =>
    have mem : ∀ r ∈ s.current :: s.stack, r ∈ domain := by
      simpa [acceptsRoot,List.all_eq_true,List.any_eq_true] using ok
    exact ⟨fun _ h => (Conversion.unique exactOn (mem _ h)).1,Conversion.undo exactOn s mem⟩
  | template rows exact =>
    refine ⟨fun r h => of_decide_eq_true (List.all_eq_true.mp ok r h),Conversion.restore ?_⟩
    intro r h
    obtain ⟨k,fs,ρ,declared,rfl,_⟩ := (represented (every r h)).1
    exact (Representation.roundTrip exact declared ρ).2.1
  | guarded valid =>
    have each := fun r h => Guarded.sound valid (represented (every r h)).1
    exact ⟨fun r h => (each r h).1,Conversion.restore fun r h => (each r h).2.1⟩
  | partition valid =>
    have each (r) (h : r ∈ s.current :: s.stack) :
        Conversion.select rs r = [Partition.image m rs r] ∧
        Coordinates.apply (Guarded.inverse m rs) (Partition.image m rs r) = r := by
      obtain ⟨admitted,canonical⟩ := represented (every r h)
      rw [Partition.image_eq canonical]
      exact ⟨(Guarded.sound valid admitted).1,(Guarded.sound valid admitted).2.1⟩
    exact ⟨fun r h => (each r h).1,Conversion.restore fun r h => (each r h).2⟩

end Fox.Migration.Decoded
