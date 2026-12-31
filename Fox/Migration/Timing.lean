import Fox.Application.Schedules
import Fox.Migration.Distinguish

/- A timing assumption restricts diagnostic histories only. The first
   delivery may wait from the cut. Every subsequent public call, including
   undo and wake, has one elapsed gap shared by the two policies. -/
namespace Fox.Migration.Timing
open Fox.Equivalence Fox.Placement Fox.Flow.Zone ClockWindow

-- A run with n+1 calls needs n gaps. This bound is exact for an
-- isolated on-time run without a reset, and necessary inside a longer
-- history. The caller still has to place the prefix and suffix together.
def limit (gap age cap : Nat) (timer : Option Nat) : Nat :=
  match timer with
  | none => cap
  | some d => if age > d then 0 else if gap == 0 then cap else min cap ((d-age)/gap + 1)

theorem limit_iff (r : Range) (age cap d n : Nat) :
    n+1 ≤ limit r.low age cap (some d) ↔ n+1 ≤ cap ∧ ∃ t : Nat → Nat,
      age ≤ t 0 ∧ (∀ i ≤ n, t i ≤ d) ∧
      ∀ i < n, t i + r.low ≤ t (i+1) ∧ t (i+1) ≤ t i + r.high := by
  have bound : n+1 ≤ limit r.low age cap (some d) ↔
      n+1 ≤ cap ∧ age + n*r.low ≤ d := by
    by_cases late : age > d
    · simp [limit,late]; omega
    by_cases h : r.low = 0
    · simp [limit,late,h,Nat.le_of_not_gt late]
    simp only [limit,ite_eq_right late,beq_iff_eq,ite_eq_right h,Nat.le_min,
      Nat.add_le_add_iff_right,Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero h)]
    omega
  rw [bound]
  constructor
  · rintro ⟨le,ok⟩
    refine ⟨le,fun i => age+i*r.low,by simp,?_,?_⟩
    · intro i hi
      exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _) ok
    · intro i _
      simp only [Nat.succ_mul,← Nat.add_assoc]
      exact ⟨Nat.le_refl _,Nat.add_le_add_left r.ordered _⟩
  · rintro ⟨le,t,start,onTime,next⟩
    have earliest (i : Nat) (hi : i ≤ n) : age+i*r.low ≤ t i := by
      induction i with
      | zero => simpa using start
      | succ i ih =>
        rw [Nat.succ_mul,← Nat.add_assoc]
        exact Nat.le_trans (Nat.add_le_add_right (ih (by omega)) _) (next i hi).1
    exact ⟨le,Nat.le_trans (earliest n (Nat.le_refl _)) (onTime n (Nat.le_refl _))⟩

def allowed (r : Range) (waits : List Nat) :=
  waits.tail.all fun dt => decide (r.low ≤ dt ∧ dt ≤ r.high)

theorem allowed_iff {r waits} :
    allowed r waits ↔ ∀ dt ∈ waits.tail, r.low ≤ dt ∧ dt ≤ r.high := by
  simp [allowed, List.all_eq_true]

-- Coordinate zero is the snapshot. There is no preceding delivery in
-- the reviewed history to constrain how long we wait for the first one.
def between (r : Range) (i : Nat) : Matrix :=
  [⟨i,i+1,-(r.low : Int)⟩,⟨i+1,i,r.high⟩]

theorem between_iff (r : Range) (i : Nat) (v : Valuation) :
    Sat (between r i) v ↔ r.low ≤ v (i+1) - v i ∧ v (i+1) - v i ≤ r.high := by
  simp [between,Sat,Bound.holds]
  omega

def deadline (o : Origin) (i d hint : Nat) :=
  if hint ≤ d then o.le i d else (o.le i d).flip

theorem deadline_iff (o : Origin) (i d hint : Nat) (v : Valuation) :
    (deadline o i d hint).holds v ↔ (o.age i v ≤ d ↔ hint ≤ d) := by
  by_cases h : hint ≤ d <;> simp [deadline,h,flip_iff,Origin.le_iff]

-- Keep the side of expiry and any required positive reading. At zero,
-- evaluate a positive representative if one is available on that side.
-- This distinguishes a clock reset from a same-stage commit. When the
-- only permitted age is zero, keeping the old origin has the same effect.
def constraints (r : Range) (m : Ordinary.Model) (root : Ordinary.State)
    (age : Nat) (path : Distinguish.Word) : Option Matrix := do
  let mut s := root
  let mut o : Origin := ⟨0,age⟩
  let mut z := #[]
  for (hint,e) in path, k in [:path.length] do
    let i := k+1
    -- Keep the first arrival on or after the cut even in the integer
    -- matrix. Otherwise a spent deadline can appear feasible at t < 0.
    if k == 0 then z := z.push ⟨0,i,0⟩
    else z := z ++ (between r k).toArray
    let timer := m.delay s.current
    if let some d := timer then z := z.push (deadline o i d hint)
    if hint > 0 then z := z.push (o.le i 0).flip
    let probe := if hint == 0 && timer != some 0 then 1 else hint
    let some ((_,entered),t) := Ordinary.call m s (probe,e) | none
    o := o.next i (entered == 0)
    s := t
  return z.toList

inductive Failure where
  | noSchedule
  | unknown
  | replay

def propose (r : Range) (m : Ordinary.Model) (s : Ordinary.State)
    (age : Nat) (path : Distinguish.Word) : Except Failure (List Nat) := do
  let some z := constraints r m s age path | throw .replay
  match Placement.solve path.length z with
  | .point atMs _ _ => return (List.range path.length).map fun i => atMs (i+1) - atMs i
  | .empty _ => throw .noSchedule
  | .unknown => throw .unknown

-- Check the actual gaps again, independently of the chosen coordinates.
-- The old and new clocks coincide up to the first distinguishing turn.
inductive Follows (m : Ordinary.Model) :
    Ordinary.State → Nat → Distinguish.Word → List Nat → Distinguish.Word → Prop
  | nil {s age} : Follows m s age [] [] []
  | step {s age hint e dt path rest word answer entered t}
      (same : Timed.due m.delay s.current (age+dt) = Timed.due m.delay s.current hint)
      (call : Ordinary.call m s (age+dt,e) = some ((answer,entered),t))
      (next : Follows m t (age+dt-entered) path rest word) :
      Follows m s age ((hint,e)::path) (dt::rest) ((age+dt,e)::word)

theorem Follows.shape {m s age path waits word} (h : Follows m s age path waits word) :
    waits.length = word.length ∧ word.map Prod.snd = path.map Prod.snd := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | step _ _ _ ih => simp [ih.1,ih.2]

def replay (m : Ordinary.Model) (s : Ordinary.State) (age : Nat)
    (path : Distinguish.Word) (waits : List Nat) :
    Option {word // Follows m s age path waits word} :=
  match path,waits with
  | [],[] => some ⟨[],.nil⟩
  | (hint,e)::xs, dt::ds => do
    let now := age+dt
    if same : Timed.due m.delay s.current now = Timed.due m.delay s.current hint then
      match eq : Ordinary.call m s (now,e) with
      | none => none
      | some ((_,entered),t) =>
        let tail ← replay m t (now-entered) xs ds
        return ⟨(now,e)::tail.val,.step same eq tail.property⟩
    else none
  | _,_ => none

structure Evidence (r : Range) (a b : Ordinary.Model) (f : FrameMap.Map)
    (s : Ordinary.State) (age : Nat) (path : Distinguish.Word) where
  waits : List Nat
  word : Distinguish.Word
  gaps : allowed r waits
  times : Follows a s age path waits word
  differs : Distinguish.separates a b f s age word

def verify (r : Range) (a b : Ordinary.Model) (f : FrameMap.Map) (s : Ordinary.State)
    (age : Nat) (path : Distinguish.Word) (waits : List Nat) :
    Option (Evidence r a b f s age path) := do
  if gaps : allowed r waits then
    let ⟨word,times⟩ ← replay a s age path waits
    if differs : Distinguish.separates a b f s age word then
      return ⟨waits,word,gaps,times,differs⟩
    else none
  else none

-- This is the sequence the CLI encodes. Neither projection of the zip
-- can lose the last input, even when it is a separate wake.
def Evidence.deliveries {r a b f s age path} (e : Evidence r a b f s age path) :=
  e.waits.zip e.word

theorem Evidence.complete {r a b f s age path} (e : Evidence r a b f s age path) :
    e.deliveries.map Prod.fst = e.waits ∧ e.deliveries.map Prod.snd = e.word ∧
    e.word.map Prod.snd = path.map Prod.snd :=
  ⟨List.map_fst_zip (Nat.le_of_eq e.times.shape.1),
   List.map_snd_zip (Nat.le_of_eq e.times.shape.1.symm),e.times.shape.2⟩

theorem Evidence.sound {r a b f s age path} (e : Evidence r a b f s age path) :
    (∀ dt ∈ e.waits.tail, r.low ≤ dt ∧ dt ≤ r.high) ∧
    Follows a s age path e.waits e.word ∧ ¬ FrameMap.Safe a b f (fun _ => True) s :=
  ⟨allowed_iff.mp e.gaps,e.times,Distinguish.refutes e.differs⟩

end Fox.Migration.Timing
