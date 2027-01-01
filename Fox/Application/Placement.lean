import Fox.Application.ClockWindow
import Fox.Flow.Zone.Matrix

/- A completed call occurs at one integral time. Retain the identity of
   the last reset so a later observation can constrain that same time. -/
namespace Fox.Placement
open Flow.Zone Fox.Runtime

inductive Feasibility (z : Matrix)
  | empty (proof : ∀ v, ¬ Sat z v)
  | point (atMs : Nat → Nat) (zero : atMs 0 = 0)
      (proof : Sat z (fun i => (atMs i : Int)))
  | unknown

-- A certificate for an empty cell is a walk back to its starting
-- coordinate with negative total bound. Its producer is untrusted.
def negative (z : Matrix) (root : Nat) : Nat → Int → List Bound → Bool
  | _,_,[] => false
  | i,d,b::bs => decide (b.j = i ∧ b ∈ z) &&
    (decide (b.i = root ∧ d+b.k < 0) || negative z root b.i (d+b.k) bs)

theorem negative_empty {z root i d path} (ok : negative z root i d path) {v}
    (valid : Sat z v) (start : v i - v root ≤ d) : False := by
  induction path generalizing i d with
  | nil => contradiction
  | cons b bs ih =>
    simp only [negative,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨rfl,mem⟩,done⟩ := ok
    have link := valid b mem
    unfold Bound.holds at link
    rcases done with ⟨rfl,_⟩ | next
    · omega
    · exact ih next (by omega)

-- Relax only the supplied differences. Keep an explanation for each
-- improved lower bound. A repeated vertex proposes a negative cycle.
private def propose (n : Nat) (z : Matrix) :
    (Nat × List Bound) ⊕ Array (Nat × List Bound) := Id.run do
  let mut points : Array (Nat × List Bound) := Array.replicate (n+1) (0,[])
  for _ in [:n+1] do
    let mut changed := false
    for b in z do
      let (x,path) := points[b.i]?.getD (0,[])
      let y := ((x : Int) - b.k).toNat
      if y ≤ (points[b.j]?.getD (0,[])).1 then continue
      if b.i == b.j || path.any (·.i == b.j) then return .inl (b.j,b::path)
      points := points.setIfInBounds b.j (y,b::path)
      changed := true
    if !changed then break
  return .inr points

-- Expose the checked cycle for callers that need its individual edges.
-- The predecessor chain can continue past the first return to the root.
def negativeCycle? (n : Nat) (z : Matrix) : Option Matrix := do
  let .inl (root,path) := propose n z | none
  let cycle := path.take (path.findIdx (·.i == root) + 1)
  guard (negative z root root 0 cycle)
  return cycle

def solve (n : Nat) (z : Matrix) : Feasibility z :=
  match propose n z with
  | .inl (i,path) =>
    if ok : negative z i i 0 path then
      .empty fun _ h => negative_empty ok h (by omega)
    else .unknown
  | .inr points =>
    let atMs : Nat → Nat := fun i => (points[i]?.getD (0,[])).1
    if zero : atMs 0 = 0 then
      if ok : z.all (fun b => decide ((atMs b.i : Int) - atMs b.j ≤ b.k)) then
        .point atMs zero (by
          intro b hb
          unfold Bound.holds
          exact of_decide_eq_true (List.all_eq_true.mp ok b hb))
      else .unknown
    else .unknown

-- Every continuation using the new constraints was already possible
-- under one earlier set. Never replace a union by its convex hull.
def covered (n : Nat) (z : Matrix) (old : Region) : Bool :=
  if old.isEmpty then false else
  let c := close n z
  old.any (inside c)

theorem covered_sound {n z old} (ok : covered n z old) {v} (h : Sat z v) : Covers old v := by
  unfold covered at ok
  split at ok
  · contradiction
  obtain ⟨prior,mem,sub⟩ := List.any_eq_true.mp ok
  exact ⟨prior,mem,inside_sound sub ((close_iff n z v).mpr h)⟩

def split : List Bound → Matrix → List Matrix
  | [],z => [z]
  | b::bs,z => split bs (b::z) ++ split bs (b.flip::z)

theorem split_iff (bs : List Bound) (z : Matrix) (v : Valuation) :
    Covers (split bs z) v ↔ Sat z v := by
  induction bs generalizing z with
  | nil => simp [Covers,split]
  | cons b bs ih =>
    have union (a b : List Matrix) : Covers (a ++ b) v ↔ Covers a v ∨ Covers b v := by
      simp only [Covers,List.mem_append]; grind
    rw [split,union,ih,ih,sat_cons,sat_cons,flip_iff]
    grind

theorem uniform {bs z cell u v} (mem : cell ∈ split bs z) (hu : Sat cell u) (hv : Sat cell v) :
    Sat z u ∧ Sat z v ∧ ∀ b ∈ bs, b.holds u ↔ b.holds v := by
  induction bs generalizing z with
  | nil => simp [split] at mem; subst cell; simp [hu,hv]
  | cons b bs ih =>
    rw [split,List.mem_append] at mem
    rcases mem with h | h <;> have x := ih h <;>
      simp only [sat_cons,flip_iff] at x <;> simp only [List.forall_mem_cons] <;> grind

-- A prefix can choose any remaining call with no unplaced predecessor.
-- Its instant must precede or tie every remaining call's instant.
abbrev Before := Nat → Nat → Bool

def ready (pre : Before) (xs : List Nat) (i : Nat) :=
  xs.all fun j => !pre j i

def first (i : Nat) (rest : List Nat) : Matrix := rest.map fun j => ⟨i,j,0⟩

def ordered (pre : Before) (v : Valuation) : List Nat → Prop
  | [] => True
  | i::ys => (∀ j ∈ ys, pre j i = false ∧ v i ≤ v j) ∧ ordered pre v ys

theorem order_iff (pre : Before) (v : Valuation) (xs : List Nat) (i : Nat) (ys : List Nat) :
    (i::ys).Perm xs ∧ ordered pre v (i::ys) ↔
      i ∈ xs ∧ ys.Perm (xs.erase i) ∧ ready pre (xs.erase i) i ∧
        Sat (first i (xs.erase i)) v ∧ ordered pre v ys := by
  rw [List.cons_perm_iff_perm_erase,ordered]
  simp only [ready,List.all_eq_true,Bool.not_eq_true',Sat,first,List.forall_mem_map,Bound.holds,
    show ∀ a b : Int, a - b ≤ 0 ↔ a ≤ b by omega]
  constructor
  · rintro ⟨⟨mem,perm⟩,ok,rest⟩
    exact ⟨mem,perm,fun j h => (ok j (perm.mem_iff.mpr h)).1,
      fun j h => (ok j (perm.mem_iff.mpr h)).2,rest⟩
  · rintro ⟨mem,perm,r,t,rest⟩
    exact ⟨⟨mem,perm⟩,fun j h => ⟨r j (perm.mem_iff.mp h),t j (perm.mem_iff.mp h)⟩,rest⟩

structure Origin where
  index : Nat
  initial : Nat

def Origin.age (o : Origin) (i : Nat) (v : Valuation) :=
  (v i - v o.index + o.initial).toNat

def Origin.le (o : Origin) (i k : Nat) : Bound := ⟨i,o.index,(k : Int) - o.initial⟩

theorem Origin.le_iff (o : Origin) (i k : Nat) (v : Valuation) :
    (o.le i k).holds v ↔ o.age i v ≤ k := by
  simp only [le,Bound.holds,age,Int.toNat_le,Int.add_le_iff_le_sub]

-- In a full reply the only time-dependent fields are ageMs and
-- wakeInMs, the latter determined by ageMs and the resulting frame.
def cuts (o : Origin) (i : Nat) (delay observed : Option Nat) : List Bound :=
  o.le i 0 :: (delay.toList.map (o.le i) ++
    observed.toList.flatMap fun k => [o.le i k,o.le i (k-1)])

variable {S E W : Type}

def signature (want : Option Nat) (n : Nat) (t : Turn S W) :=
  (t.frame,t.answers,decide (t.entered = 0),want.map (fun k => decide (n - t.entered = k)))

theorem stable (m : Machine S E W) (f : Frame S) (input : Input E)
    {o i want z cell u v} (mem : cell ∈ split (cuts o i (m.delay f.current) want) z)
    (hu : Sat cell u) (hv : Sat cell v) :
    (turn m {frame := f} (o.age i u) input).map (signature want (o.age i u)) =
    (turn m {frame := f} (o.age i v) input).map (signature want (o.age i v)) := by
  have tests := (uniform mem hu hv).2.2
  have le (k : Nat) (hk : o.le i k ∈ cuts o i (m.delay f.current) want) :
      o.age i u ≤ k ↔ o.age i v ≤ k := by
    rw [← Origin.le_iff,← Origin.le_iff]; exact tests _ hk
  have zero := le 0 (by simp [cuts])
  by_cases pos : 0 < o.age i v
  · have due : Timed.due m.delay f.current (o.age i u) = Timed.due m.delay f.current (o.age i v) := by
      unfold Timed.due
      cases h : m.delay f.current with
      | none => rfl
      | some d =>
        have same := le d (by simp [cuts,h])
        apply Bool.eq_iff_iff.mpr
        simp only [Option.any_some,decide_eq_true_eq]
        omega
    rw [ClockWindow.turn_retime m f input pos _ due]
    cases hit : turn m {frame := f} (o.age i v) input with
    | none => rfl
    | some t =>
      have self := ClockWindow.turn_retime m f input pos (o.age i v) rfl
      rw [hit,Option.map_some,Option.some.injEq] at self
      have reset := congrArg Turn.entered self
      simp only [ClockWindow.retime] at reset
      by_cases e : t.entered = 0
      · cases hw : want with
        | none => simp [signature,ClockWindow.retime,e]
        | some k =>
          have hi := le k (by simp [cuts,hw])
          have lo := le (k-1) (by simp [cuts,hw])
          have eq : o.age i u = k ↔ o.age i v = k := by omega
          simp [signature,ClockWindow.retime,e,eq]
      · simp only [ite_eq_right e] at reset
        have pu : 0 < o.age i u := by omega
        simp [signature,ClockWindow.retime,reset,Nat.ne_of_gt pos,Nat.ne_of_gt pu]
  · have eq : o.age i u = o.age i v := by omega
    rw [eq]

end Fox.Placement
