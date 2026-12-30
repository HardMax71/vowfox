import Fox.Portable.FlowCheckpoint

/- Project the FIFO queue onto a single participant. A commit appends
   one ordered block per recipient. Only block boundaries need to be
   closed under all the inputs allowed by the caller. -/
namespace Fox.Equivalence.Composition
open Flow

local instance : BEq Slot := instBEqOfDecidableEq
local instance : BEq Record := instBEqOfDecidableEq

abbrev Block := List Record

structure Summary where
  states : List Slot := [{}]
  inputs : List Block := []
  outputs : List Block := []

-- Concrete fields are fixed points of the case's key normalisation.
-- A negative representative might be renamed by another participant.
def concrete (s : Slot) :=
  s.stack.isEmpty && s.state.fields.all fun (_,v) => decide (v = .num (v.val []) ∧ 0 ≤ v.val [])

-- Compare every intermediate answer, including refusals. An internal
-- refusal stops the cascade immediately, so no suffix is consumed.
def reads (r t : Role) (s : Summary) (x : Slot) : Block → Bool
  | [] => decide (x ∈ s.states)
  | e :: tail =>
    match x.turn r false e, x.turn t false e with
    | .ok l, .ok u => decide (l = u) &&
      match l with
      | .reject _ => true
      | .commit y ws => decide (ws ∈ s.outputs) && reads r t s y tail
    | _,_ => false

def child (r t : Role) (s : Summary) :=
  decide (({} : Slot) ∈ s.states) &&
  s.states.all fun x => concrete x && s.inputs.all (reads r t s x)

variable {r t : Role} {s : Summary} {x : Slot} {es : Block}

theorem guarantee (ok : child r t s) (hx : x ∈ s.states) (he : es ∈ s.inputs) :
    reads r t s x es :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 x hx)).2 _ he

theorem head {e} (ok : reads r t s x (e :: es)) :
    ∃ answer, x.turn r false e = .ok answer ∧ x.turn t false e = .ok answer ∧
      ∀ y ws, answer = .commit y ws → ws ∈ s.outputs ∧ reads r t s y es := by
  rw [reads] at ok
  split at ok
  · rename_i l u hl hu
    obtain ⟨eq,h⟩ := Bool.and_eq_true_iff.mp ok
    cases of_decide_eq_true eq
    refine ⟨l,hl,hu,?_⟩
    rintro y ws rfl
    simpa using h
  · contradiction

-- A later sender can append more work before this participant has
-- consumed its earlier block. Its pending suffix still has to run first.
theorem append (ok : child r t s) (pending : reads r t s x es)
    {more : Block} (allowed : more = [] ∨ more ∈ s.inputs) :
    reads r t s x (es ++ more) := by
  rcases allowed with rfl | allowed
  · simpa
  induction es generalizing x with
  | nil => exact guarantee ok (by simpa [reads] using pending) allowed
  | cons e es ih =>
    obtain ⟨answer,l,u,step⟩ := head pending
    simp only [List.cons_append,reads,l,u,decide_true,Bool.true_and]
    cases answer with
    | reject => rfl
    | commit y ws =>
      obtain ⟨mem,rest⟩ := step y ws rfl
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true mem,ih rest⟩

def project (k : String) (q : List Delivery) : Block :=
  q.filterMap fun (j,e) => if j = k then some e else none

theorem project_append (k : String) (xs ys : List Delivery) :
    project k (xs ++ ys) = project k xs ++ project k ys := by
  simp [project]

def forward (links : Table Endpoint) (k : String) (ws : Block) :=
  ws.filterMap (Cascade.forward links k)

theorem fifo (links : Table Endpoint) (k : String) (ws : Block) (q out : List Delivery) :
    (Cascade.route links k ws q out).1 = q ++ forward links k ws := by
  induction ws generalizing q out with
  | nil => simp [Cascade.route,forward]
  | cons w ws ih =>
    simp only [Cascade.route,List.foldl_cons,forward,List.filterMap_cons] at *
    cases Cascade.forward links k w <;> simp [ih]

end Fox.Equivalence.Composition
