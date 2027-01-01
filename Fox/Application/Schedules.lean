import Fox.Application.Placement

/- Exhaustion for an arbitrary remaining history. A suffix has to agree
   for every valuation of the same matrix, including coordinates of calls
   that have already happened. A failed prefix stays failed. -/
namespace Fox.Placement
open Flow.Zone Fox.Runtime

variable {S E W : Type}

def Origin.next (o : Origin) (i : Nat) (keep : Bool) :=
  if keep then o else ⟨i,0⟩

/-- Computing the next age from the reset coordinate agrees with adding
    the elapsed gap to the exact age in the previous runtime reply. -/
theorem Origin.elapsed (o : Origin) (m : Machine S E W) (f : Frame S) (input : Input E)
    {i j v} (prior : v o.index ≤ v i) (later : v i ≤ v j) {t}
    (ok : turn m {frame := f} (o.age i v) input = some t) :
    (o.next i (decide (t.entered = 0))).age j v =
      (o.age i v - t.entered) + (v j - v i).toNat := by
  by_cases same : t.entered = 0
  · simp [next,same,age]
    omega
  · have reset : o.age i v - t.entered = 0 := by
      by_cases pos : 0 < o.age i v
      · have self := ClockWindow.turn_retime m f input pos (o.age i v) rfl
        rw [ok,Option.map_some,Option.some.injEq] at self
        have h := congrArg Turn.entered self
        simp only [ClockWindow.retime,ite_eq_right same] at h
        omega
      · omega
    simp [next,same,reset]
    simp [age]

/-- A test can inspect the whole frame and ordered replies. When an exact
    post-age is requested it must also hold, even for an idle wake. -/
structure Observation (S E W : Type) where
  input : Input E
  age : Option Nat
  accepts : Frame S → List (Result S W) → Bool

structure Position (S : Type) where
  frame : Frame S
  origin : Origin

namespace Schedules
variable (m : Machine S E W) (obs : Nat → Observation S E W) (pre : Before)

def effect (f : Frame S) (i n : Nat) : Option (Frame S × Bool) := do
  let call := obs i
  let some (frame,answers,keep,age) :=
    (turn m {frame := f} n call.input).map (signature call.age n) | none
  guard (age.getD true && call.accepts frame answers)
  return (frame,keep)

def advance (p : Position S) (i : Nat) (v : Valuation) : Option (Position S) :=
  (effect m obs p.frame i (p.origin.age i v)).map fun (frame,keep) =>
    ⟨frame,p.origin.next i keep⟩

def replay (v : Valuation) : Option (Position S) → List Nat → Bool
  | none,_ => false
  | some _,[] => true
  | some p,i::xs => replay v (advance m obs p i v) xs

def All (p : Option (Position S)) (xs : List Nat) (z : Matrix) (want : Bool) :=
  ∀ v ys, ys.Perm xs → ordered pre v ys → Sat z v → replay m obs v p ys = want

def parts (p : Position S) (i : Nat) (rest : List Nat) (z : Matrix) :=
  split (cuts p.origin i (m.delay p.frame.current) (obs i).age) (first i rest ++ z)

theorem advance_eq {p : Position S} {i rest z c u v}
    (cell : c ∈ parts m obs p i rest z) (hu : Sat c u) (hv : Sat c v) :
    advance m obs p i u = advance m obs p i v := by
  unfold advance effect
  simp only [stable m p.frame (obs i).input cell hu hv]

/-- The universal claim for either verdict is equivalent to the suffix
    claims for all ready heads and all their feasible cells. A sample fixes
    the next position only. The suffix retains every original valuation. -/
theorem all_iff {p : Position S} {xs z want} (more : xs ≠ []) :
    All m obs pre (some p) xs z want ↔
      ∀ i ∈ xs, ready pre (xs.erase i) i →
        ∀ c ∈ parts m obs p i (xs.erase i) z, ∀ u, Sat c u →
          All m obs pre (advance m obs p i u) (xs.erase i) c want := by
  constructor
  · intro h i mem enabled c cell u point v ys perm order valid
    have both := (uniform cell point valid).2.1
    rw [sat_append] at both
    have step := (order_iff pre v xs i ys).mpr ⟨mem,perm,enabled,both.1,order⟩
    rw [advance_eq m obs cell point valid]
    exact h v _ step.1 step.2 both.2
  · intro h v ys perm order valid
    cases ys with
    | nil => exact (more (List.Perm.nil_eq perm).symm).elim
    | cons i ys =>
      obtain ⟨mem,rest,enabled,head,tail⟩ := (order_iff pre v xs i ys).mp ⟨perm,order⟩
      have z' := (sat_append _ _ v).mpr ⟨head,valid⟩
      obtain ⟨c,cell,ok⟩ := (split_iff (cuts p.origin i (m.delay p.frame.current)
        (obs i).age) _ v).mpr z'
      exact h i mem enabled c cell v ok v ys rest tail ok

/-- Obligations using the same feasibility decision as the CLI. Failure to
    extract a sample leaves an obligation open. -/
def Checked (n : Nat) (p : Position S) (i : Nat) (rest : List Nat) (c : Matrix)
    (want : Bool) : Prop :=
  match solve n c with
  | .empty _ => True
  | .unknown => False
  | .point atMs _ _ =>
    All m obs pre (advance m obs p i (fun j => atMs j)) rest c want

theorem samples {n p xs z want} (more : xs ≠ [])
    (done : ∀ i ∈ xs, ready pre (xs.erase i) i →
      ∀ c ∈ parts m obs p i (xs.erase i) z,
        Checked m obs pre n p i (xs.erase i) c want) :
    All m obs pre (some p) xs z want := by
  apply (all_iff m obs pre more).mpr
  intro i mem enabled c cell v valid
  have h := done i mem enabled c cell
  unfold Checked at h
  generalize solve n c = result at h
  cases result with
  | empty nope => exact (nope v valid).elim
  | unknown => exact False.elim h
  | point atMs _ ok =>
    rw [advance_eq m obs cell valid ok]
    exact h

/-- A cache entry discharges suffixes only under the same observations,
    position, remaining IDs and verdict. -/
theorem reuse {n p xs z past want} (ok : covered n z past)
    (done : ∀ c ∈ past, All m obs pre p xs c want) : All m obs pre p xs z want := by
  intro v ys perm order valid
  obtain ⟨c,mem,inside⟩ := covered_sound ok valid
  exact done c mem v ys perm order inside

end Schedules
end Fox.Placement
