import Fox.Flow.Zone.Control
import Fox.Flow.Zone.Temporal

namespace Fox.Flow.Zone

-- Work backward from each subformula to find the
-- valuations that satisfy it. Store a union of boxes per control state.
abbrev Sets := Array World

structure System where
  model : Flow.Model
  count : Nat
  cs : Array Control
  full : Sets
  stuck : Sets

def pointwise (f : World → World → World) (x y : Sets) : Sets :=
  x.zipWithAll (fun a b => f (a.getD []) (b.getD [])) y

def intersection (n : Nat) (x y : Sets) : Sets :=
  pointwise (fun a b => World.prune (World.meet n a b)) x y

def union (x y : Sets) : Sets := pointwise (fun a b => World.prune (a ++ b)) x y

def diff (n : Nat) (full x : Sets) : Sets := pointwise (World.minus n) full x

-- Pull the destination constraints back through the same permutation
-- before applying the selected case's reset and elapsed time.
def realign (o : Array Nat) (z : Box) : Box :=
  if o.isEmpty then z else z.map fun (i,g) => (source o i,g)

theorem realign_iff (o : Array Nat) (z : Box) (v : Clocks) :
    Holds (realign o z) v ↔ Holds z (v ∘ source o) := by
  unfold realign
  split
  · rename_i h
    have eq : o = #[] := Array.isEmpty_iff.mp h
    subst o
    simp
  · simp [Holds]; grind

def predecessors (n : Nat) (cs : Array Control) (full x : Sets) : Sets :=
  cs.zipWith (fun c src =>
    let raw := c.edges.flatMap fun e =>
      (x[e.dest]?.getD []).flatMap fun z =>
        permits n c.active e.index e.guard (fun i => if e.retain.contains i then i else 0) (realign e.order z)
    World.prune (World.meet n src raw)) full

theorem predecessors_iff {n i : Nat} {cs : Array Control} {full x : Sets}
    {c : Control} {r : World} (ctrl : cs[i]? = some c) (src : full[i]? = some r)
    (v : Clocks) :
    Member ((predecessors n cs full x)[i]?.getD []) v ↔
      Member r v ∧ ∃ e ∈ c.edges, Member (access n c.active e.index) v ∧
        ∃ d, (d = 0 ∨ (Sat (ready c.active[e.index]!) (v e.index) ∧
          ∃ b ∈ limits c.active[e.index]!, b.holds (advance (v e.index) d))) ∧
        Sat e.guard (advance (v e.index) d) ∧ Member (x[e.dest]?.getD [])
          (replaceAt v e.index (advance (v e.index) d ∘ (fun j => if e.retain.contains j then j else 0)) ∘ source e.order) := by
  simp only [predecessors, Array.getElem?_zipWith, ctrl, src, Option.getD_some,
    World.prune_iff, World.meet_iff, member_flatMap, permits_iff, realign_iff]
  apply and_congr_right
  intro _
  apply exists_congr
  intro e
  apply and_congr_right
  intro _
  exact ⟨fun ⟨t,mem,access,d,lock,g,h⟩ => ⟨access,d,lock,g,t,mem,h⟩,
    fun ⟨access,d,lock,g,t,mem,h⟩ => ⟨t,mem,access,d,lock,g,h⟩⟩

-- Ages are natural numbers. With unrestricted integer valuations a
-- reset loop can keep discovering earlier, negative start times forever.
def nonnegative (ds : Array Timers) : Box :=
  (List.range ds.size).map fun i => (i,ds[i]!.map fun t => ⟨0,t.1,0⟩)

def system (m : Flow.Model) (cs : Array Control) (count := 1) : System :=
  let n := m.roles.length
  let full : Sets := cs.map fun r => [nonnegative r.active]
  ⟨m,count,cs,full,diff n full (predecessors n cs full full)⟩

namespace System

def neg (s : System) := diff s.model.roles.length s.full

def step (s : System) (all : Bool) (x : Sets) : Sets :=
  let n := s.model.roles.length
  let y := if all then s.neg x else x
  -- A sink stutters on a path. Test deadlock before adding that loop.
  let z := union (predecessors n s.cs s.full y) (intersection n s.stuck y)
  if all then s.neg z else z

def solver (s : System) : Zone.Solver Sets where
  full := s.full
  atom := fun a =>
    (Array.range s.cs.size).map fun i =>
      if !reads s.model s.cs[i]!.slots true a then [] else if a == .deadlock then s.stuck[i]?.getD [] else s.full[i]?.getD []
  neg := s.neg
  meet := intersection s.model.roles.length
  join := union
  step := s.step
  subset := fun a b => (diff s.model.roles.length a b).all List.isEmpty
  -- Each row already has storage for one zone. Bound additional pieces
  -- created by temporal fixed points independently of the row count.
  fits := fun a => a.foldl (fun extra r => extra + (r.length - 1)) 0 ≤ 4096

def index (s : System) (p : Population) :=
  locate s.cs (flat p)

def ages (p : Population) : Clocks := fun i => age p[i]!

def Mem (s : System) (x : Sets) (p : Population) :=
  Member (x[s.index p]?.getD []) (ages p)

def contains (s : System) (x : Sets) (p : Population) : Bool :=
  let v := ages p
  (x[s.index p]?.getD []).any fun z => z.all fun (i,t) => t.all fun b => v i b.i - v i b.j ≤ b.k

theorem contains_iff (s : System) (x : Sets) (p : Population) :
    s.contains x p ↔ s.Mem x p := by
  simp [contains, Mem, Member, Holds, Sat, Bound.holds]

private theorem at_index (f : World → World → World) (zero : f [] [] = [])
    (x y : Sets) (i : Nat) :
    (pointwise f x y)[i]?.getD [] = f (x[i]?.getD []) (y[i]?.getD []) := by
  rw [pointwise,Array.getElem?_zipWithAll]
  cases x[i]? <;> cases y[i]? <;> simp [zero]

theorem union_iff (s : System) (x y : Sets) (p : Population) :
    s.Mem (union x y) p ↔ s.Mem x p ∨ s.Mem y p := by
  unfold Mem union
  rw [at_index _ rfl, World.prune_iff, member_append]

theorem intersection_iff (s : System) (n : Nat) (x y : Sets) (p : Population) :
    s.Mem (intersection n x y) p ↔ s.Mem x p ∧ s.Mem y p := by
  unfold Mem intersection
  rw [at_index _ rfl, World.prune_iff, World.meet_iff]

theorem diff_iff (s : System) (n : Nat) (x y : Sets) (p : Population) :
    s.Mem (diff n x y) p ↔ s.Mem x p ∧ ¬s.Mem y p := by
  unfold Mem diff
  rw [at_index _ rfl, World.minus_iff]

theorem empty_of_all {s : System} {x : Sets} (h : x.all List.isEmpty)
    (p : Population) : ¬ s.Mem x p := by
  have empty : x[s.index p]?.getD [] = [] := by
    by_cases hi : s.index p < x.size
    · simpa [hi] using List.isEmpty_iff.mp (Array.all_eq_true.mp h _ hi)
    · simp [Array.getElem?_eq_none (Nat.le_of_not_gt hi)]
  simp [Mem, empty]

-- The temporal proof only needs observations and one exact step at each reachable state.
structure Adequate (s : System) : Prop where
  domain : ∀ p, Host.Reachable s.model s.count p → s.Mem s.full p
  atom : ∀ p, Host.Reachable s.model s.count p → ∀ a, s.Mem (s.solver.atom a) p ↔ Host.Atom s.model p a
  stuck : s.stuck = diff s.model.roles.length s.full (predecessors s.model.roles.length s.cs s.full s.full)
  step : ∀ p, Host.Reachable s.model s.count p → ∀ x,
    (s.Mem (predecessors s.model.roles.length s.cs s.full x) p ↔
      ∃ q, Host.Step s.model p q ∧ s.Mem x q)

variable {s : System} {p : Population}

private theorem Adequate.stuck_iff (h : s.Adequate) (hp : Host.Reachable s.model s.count p) :
    s.Mem s.stuck p ↔ Host.Stuck s.model p := by
  rw [h.stuck, diff_iff, h.step p hp s.full]
  refine ⟨fun ⟨_,missing⟩ ⟨q,e⟩ => missing ⟨q,e,h.domain q (hp.next e)⟩, ?_⟩
  exact fun halt => ⟨h.domain p hp,fun ⟨q,e,_⟩ => halt ⟨q,e⟩⟩

private theorem Adequate.some_step (h : s.Adequate) (hp : Host.Reachable s.model s.count p)
    (x : Sets) :
    s.Mem (s.step false x) p ↔ ∃ q, Host.Move s.model p q ∧ s.Mem x q := by
  simp only [System.step, Bool.false_eq_true, ite_false, union_iff, intersection_iff,
    h.step p hp x, h.stuck_iff hp]
  constructor
  · rintro (⟨q,e,mem⟩|⟨halt,mem⟩)
    · exact ⟨q,.inl e,mem⟩
    · exact ⟨p,.inr ⟨halt,rfl⟩,mem⟩
  · rintro ⟨q,e|⟨halt,rfl⟩,mem⟩
    · exact .inl ⟨q,e,mem⟩
    · exact .inr ⟨halt,mem⟩

theorem Adequate.sound (h : s.Adequate) : s.solver.Sound s.model s.count s.Mem where
  full := h.domain
  atom := h.atom
  meet := fun p _ x y => s.intersection_iff _ x y p
  join := fun p _ x y => s.union_iff x y p
  neg := by
    intro p hp a
    exact (s.diff_iff _ _ _ p).trans (and_iff_right (h.domain p hp))
  subset := by
    intro a b sub p _ mem
    exact Classical.byContradiction fun no =>
      empty_of_all (s := s) sub p ((s.diff_iff _ a b p).mpr ⟨mem,no⟩)
  step := by
    intro p hp b a
    cases b
    · exact h.some_step hp a
    change s.Mem (s.neg (s.step false (s.neg a))) p ↔ ∀ q, Host.Move s.model p q → s.Mem a q
    rw [neg, diff_iff, and_iff_right (h.domain p hp), h.some_step hp (diff _ s.full a)]
    constructor
    · intro no q e
      have hq : Host.Reachable s.model s.count q := by
        rcases e with step | ⟨_,rfl⟩
        · exact hp.next step
        · exact hp
      exact Classical.byContradiction fun bad =>
        no ⟨q,e,(s.diff_iff _ _ _ q).mpr ⟨h.domain q hq,bad⟩⟩
    · rintro all ⟨q,e,mem⟩
      exact ((s.diff_iff _ _ _ q).mp mem).2 (all q e)

theorem check_iff (h : s.Adequate) {a : Assertion} {fuel : Nat} {out : Sets}
    (ok : s.solver.eval fuel a = some out) :
    s.contains out (initial s.model s.count) ↔ Host.Holds s.model a (initial s.model s.count) :=
  (s.contains_iff ..).trans (h.sound.eval_correct a ok _ .initial)

def matchingErrors (s : System) (keep : Fault → Bool) : Sets :=
  s.cs.map fun r => World.prune <| (faults s.model r.slots).flatMap fun f =>
    if keep f then permits s.model.roles.length r.active f.index f.guard id [] else []

def errors (s : System) := s.matchingErrors (fun _ => true)

-- No path from fresh may reach a failed batch, even in a flow without
-- temporal assertions. A failed fixed point search gives no verdict.
def excludes (s : System) (bad : Sets) : Option Bool := do
  if bad.all List.isEmpty then return true
  let x ← s.solver.iterate false s.full bad 64
  return !s.contains x (initial s.model s.count)

def safe (s : System) := s.excludes s.errors

-- A control row can contain several potential errors. Only name one
-- if a backward search reaches the initial population for that reason.
def explain (s : System) : String := Id.run do
  let reasons := (s.cs.toList.flatMap fun r => (faults s.model r.slots).map (·.reason)).eraseDups
  if let [reason] := reasons then return reason
  for reason in reasons.take 8 do
    if s.excludes (s.matchingErrors (·.reason == reason)) == some false then return reason
  if reasons.any (·.startsWith "inconclusive:") then
    return "inconclusive: reachable batch failure or batch budget exceeded"
  return "a reachable batch failed"

end System
end Fox.Flow.Zone
