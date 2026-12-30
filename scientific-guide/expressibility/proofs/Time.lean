import Std

/- A turn sees elapsed integer milliseconds only through a strict expiry guard.
The complete ordered reply and the joint transition may depend on that guard.
Reset records whether any command in the turn changed the stage. -/
namespace TurnTime

def cap (D t : Nat) := min t (D + 1)

theorem bound (D x : Nat) : cap D x ≤ D+1 := by unfold cap; omega

theorem cap_add (D x y : Nat) :
    cap D (cap D x + cap D y) = cap D (x + y) := by
  unfold cap
  omega

theorem strict {D d : Nat} (h : d ≤ D) (x : Nat) : d < cap D x ↔ d < x := by
  unfold cap
  omega

theorem countdown {D d : Nat} (h : d ≤ D) (x : Nat) :
    d + 1 - cap D x = d + 1 - x := by
  unfold cap
  omega

/-- Every pre-turn age class is indispensable if the due decision itself
    must remain observable after any further nonnegative delay. -/
theorem distinguish {M : Type} (d : Nat) (summary : Nat → M)
    (test : M → Nat → Prop)
    (faithful : ∀ a dt, test (summary a) dt ↔ d < a + dt)
    (i j : Nat) (less : i < j) (maxAge : j ≤ d+1) : summary i ≠ summary j := by
  intro same
  have separate : ¬ test (summary i) (d+1-j) := by rw [faithful]; omega
  rw [same] at separate
  exact separate ((faithful j (d+1-j)).mpr (by omega))

structure Machine (S E O : Type) (D : Nat) where
  delay : S → Option Nat
  bounded : ∀ s d, delay s = some d → d ≤ D
  action : S → E → Bool → S × O × Bool

variable {S E O : Type} {D : Nat} (m : Machine S E O D)

def due (s : S) (age : Nat) := (m.delay s).any (age > ·)
def wake (s : S) (age : Nat) := (m.delay s).map (fun d => d + 1 - age)

theorem due_cap (s : S) (age : Nat) : due m s (cap D age) = due m s age := by
  cases h : m.delay s with
  | none => simp [due,h]
  | some d => simp [due,h,strict (m.bounded _ _ h)]

theorem wake_cap (s : S) (age : Nat) : wake m s (cap D age) = wake m s age := by
  cases h : m.delay s with
  | none => simp [wake,h]
  | some d => simp [wake,h,countdown (m.bounded _ _ h)]

abbrev Reply (S O : Type) := S × O × Option Nat

/-- A full trace of frames, answers and remaining times, plus the *capped*
    final age. The exact evaluator leaves the age unbounded between calls. -/
def run (cut : Bool) (s : S) (age : Nat) : List (Nat × E) → List (Reply S O) × Nat
  | [] => ([], cap D age)
  | (dt,e) :: rest =>
    let age' := if cut then cap D (age + dt) else age + dt
    let a := m.action s e (due m s age')
    let after := if a.2.2 then 0 else age'
    let r := run cut a.1 after rest
    ((a.1, a.2.1, wake m a.1 after) :: r.1, r.2)

theorem traces (s : S) (age : Nat) (xs : List (Nat × E)) :
    run m true s (cap D age) (xs.map (fun x => (cap D x.1, x.2))) = run m false s age xs := by
  induction xs generalizing s age with
  | nil => simp [run,cap]
  | cons x xs ih =>
    obtain ⟨dt,e⟩ := x
    have reset (b : Bool) (x : Nat) :
        (if b then 0 else cap D x) = cap D (if b then 0 else x) := by
      cases b <;> simp [cap]
    simp [run, cap_add, due_cap, reset, wake_cap, ih]

/- Scheduling obligations. Calls are successful observation times. Age is
   measured from the initial entry, which counts as observation zero. -/
def firstDue (atTime : Nat → Nat) (d k : Nat) :=
  d < atTime k ∧ ∀ j, j < k → atTime j ≤ d

private theorem first (atTime : Nat → Nat) (d : Nat) (n : Nat) (h : d < atTime n) :
    ∃ k, firstDue atTime d k := by
  by_cases earlier : ∃ j, j < n ∧ d < atTime j
  · obtain ⟨j,hj,h'⟩ := earlier
    exact first atTime d j h'
  · refine ⟨n,h,fun j hj => ?_⟩
    exact Nat.le_of_not_gt (fun tooLate => earlier ⟨j,hj,tooLate⟩)
termination_by n

theorem poll {atTime : Nat → Nat} {gap : Nat}
    (start : atTime 0 = 0)
    (step : ∀ i, atTime (i+1) ≤ atTime i + gap)
    (progress : ∀ t, ∃ i, t < atTime i) (d : Nat) :
    ∃ k, firstDue atTime d k ∧ d + 1 ≤ atTime k ∧ atTime k ≤ d + gap := by
  obtain ⟨i,h⟩ := progress d
  obtain ⟨k,hk⟩ := first atTime d i h
  refine ⟨k,hk,hk.1,?_⟩
  cases k with
  | zero => have := hk.1; omega
  | succ k =>
    have prev := hk.2 k (Nat.lt_succ_self _)
    have next := step k
    omega

/-- For every positive gap, unit observations through d followed by a full
    gap attain the upper bound. This schedule continues forever. -/
theorem sharp (d gap : Nat) (pos : 0 < gap) :
    ∃ a : Nat → Nat, a 0 = 0 ∧ (∀ i, a i < a (i+1) ∧ a (i+1) ≤ a i + gap) ∧
      (∀ t, ∃ i, t < a i) ∧ firstDue a d (d+1) ∧ a (d+1) = d + gap := by
  let a := fun i : Nat => if i ≤ d then i else i + gap - 1
  refine ⟨a,by simp [a],?_,?_,?_,?_⟩
  · intro i
    unfold a
    split <;> split <;> omega
  · intro t
    exact ⟨t+1, by unfold a; split <;> omega⟩
  · constructor
    · unfold a; split <;> omega
    · intro j hj; unfold a; split <;> omega
  · unfold a; split <;> omega

/-- Exact criterion for a deadline measured from entry. -/
theorem guarantee (d gap deadline : Nat) (pos : 0 < gap) :
    (∀ a : Nat → Nat, a 0 = 0 →
      (∀ i, a i ≤ a (i+1) ∧ a (i+1) ≤ a i + gap) →
      (∀ t, ∃ i, t < a i) → ∃ k, firstDue a d k ∧ a k ≤ deadline) ↔
    d + gap ≤ deadline := by
  constructor
  · intro always
    obtain ⟨a,start,step,progress,late,hit⟩ := sharp d gap pos
    obtain ⟨k,firstK,time⟩ := always a start (fun i => ⟨Nat.le_of_lt (step i).1,(step i).2⟩) progress
    have eq : k = d+1 := by
      by_cases before : k < d+1
      · exact False.elim ((Nat.not_lt.mpr (late.2 k before)) firstK.1)
      by_cases after : d+1 < k
      · exact False.elim ((Nat.not_lt.mpr (firstK.2 (d+1) after)) late.1)
      omega
    rw [eq,hit] at time
    exact time
  · intro room a start step progress
    obtain ⟨k,hk,_,upper⟩ := poll start (fun i => (step i).2) progress d
    exact ⟨k,hk,Nat.le_trans upper room⟩

#print axioms distinguish
#print axioms guarantee
#print axioms traces
#print axioms poll
#print axioms sharp
end TurnTime

/- Costs of finite prefixes ending no later than first closure. A zero-cost
loop is harmless for a duration bound, but not for untimed termination. -/
namespace Cost
variable {X : Type}
structure Graph (X : Type) where
  pending : X → Prop
  edge : X → Nat → X → Prop

variable (p : Graph X)

inductive Prefix : X → Nat → Prop
  | stop (x) : Prefix x 0
  | step {x y w n} : p.pending x → p.edge x w y → Prefix y n → Prefix x (w+n)

def limit (x : X) (k : Nat) := ∀ n, Prefix p x n → n ≤ k

def localBound (r : X → Nat) :=
  ∀ x w y, p.pending x → p.edge x w y → w + r y ≤ r x

theorem upper {r : X → Nat} (good : localBound p r) (x : X) :
    limit p x (r x) := by
  intro n path
  induction path with
  | stop => omega
  | @step x y w n pending edge _ ih =>
    have := good x w y pending edge
    omega

private theorem least (x : X) (k : Nat) (bounded : limit p x k) :
    ∃ r, limit p x r ∧ ∀ z, limit p x z → r ≤ z := by
  by_cases smaller : ∃ t, t < k ∧ limit p x t
  · obtain ⟨t,lt,h⟩ := smaller
    exact least x t h
  · exact ⟨k,bounded,fun z h => Nat.le_of_not_gt (fun lt => smaller ⟨z,lt,h⟩)⟩
termination_by k

/-- A statewise duration budget holds exactly when it dominates some
    nonnegative potential paying for every step while pending. -/
theorem criterion (budget : X → Nat) :
    (∀ x, limit p x (budget x)) ↔
      ∃ r, localBound p r ∧ ∀ x, r x ≤ budget x := by
  constructor
  · intro h
    let r := fun x => Classical.choose (least p x _ (h x))
    have hr (x) : limit p x (r x) ∧ ∀ z, limit p x z → r x ≤ z :=
      Classical.choose_spec (least p x _ (h x))
    refine ⟨r,?_,fun x => (hr x).2 _ (h x)⟩
    intro x w y pending edge
    have single := (hr x).1 _ (.step pending edge (.stop y))
    have next : r y ≤ r x - w := by
      apply (hr y).2
      intro n suffix
      have total := (hr x).1 _ (.step pending edge suffix)
      omega
    omega
  · rintro ⟨r,good,fits⟩ x n path
    exact Nat.le_trans (upper p good x n path) (fits x)

/-- A time-divergent execution must have stopped being pending. -/
theorem response {r : X → Nat} (good : localBound p r)
    (x : Nat → X) (time : Nat → Nat) (w : Nat → Nat)
    (moves : ∀ i, p.edge (x i) (w i) (x (i+1)))
    (advances : ∀ i, time (i+1) = time i + w i)
    (progress : ∀ t, ∃ i, t < time i) :
    ∃ i, ¬p.pending (x i) ∧ time i ≤ time 0 + r (x 0) := by
  apply Classical.byContradiction
  intro never
  have invariant (i : Nat) : time i + r (x i) ≤ time 0 + r (x 0) := by
    induction i with
    | zero => omega
    | succ i ih =>
      have live : p.pending (x i) := Classical.byContradiction
        (fun h => never ⟨i,h,by omega⟩)
      have := good _ _ _ live (moves i)
      rw [advances]
      omega
  obtain ⟨i,late⟩ := progress (time 0 + r (x 0))
  have := invariant i
  omega

#print axioms criterion
#print axioms response
end Cost

/- Independent phase abstraction of the escalation experiment. Hide the
   flag, requests and work after checking how they affect the timing. -/
namespace Escalation
inductive State
  | waiting (age credits : Nat)
  | escalated (age credits : Nat)
  | closed

open State
variable (g : Nat)

/-- Reopening an escalated case or reopening on the turn that expired a
    waiting case consumes one credit. Include every admissible stop. -/
inductive Move : State → Nat → State → Prop
  | tickW {a k w} : w ≤ g → a+w ≤ 2 → Move (.waiting a k) w (.waiting (a+w) k)
  | tickE {a k w} : w ≤ g → a+w ≤ 4 → Move (.escalated a k) w (.escalated (a+w) k)
  | expire {a k w} : w ≤ g → a ≤ 2 → 2 < a+w → Move (.waiting a k) w (.escalated 0 k)
  | retry {a k w} : w ≤ g → a+w ≤ 4 → Move (.escalated a (k+1)) w (.waiting 0 k)
  | late {a k w} : w ≤ g → a ≤ 2 → 2 < a+w → Move (.waiting a (k+1)) w (.waiting 0 k)
  | closeW {a k w} : w ≤ g → a ≤ 2 → Move (.waiting a k) w .closed
  | closeE {a k w} : w ≤ g → a ≤ 4 → Move (.escalated a k) w .closed
  | idle {w} : w ≤ g → Move .closed w .closed

def graph : Cost.Graph State := ⟨fun s => s ≠ closed, Move g⟩

def rank : State → Nat
  | .waiting a k => k*(6+g) + 6 + 2*g - a
  | .escalated a k => k*(6+g) + 4 + g - a
  | .closed => 0

theorem paying : Cost.localBound (graph g) (rank g) := by
  intro x w y active move
  change x ≠ closed at active
  change Move g x w y at move
  cases move <;> first | contradiction | simp only [rank,Nat.succ_mul] <;> omega

/-- All positive integer gaps attain the bound. Advance by one through
    every on-time age, take a full gap at each final expiration, and
    exhaust each credit at the last possible instant before archiving. -/
theorem attains (positive : 0 < g) (k : Nat) :
    Cost.Prefix (graph g) (waiting 0 k) (k*(6+g) + 6 + 2*g) := by
  have one : 1 ≤ g := positive
  have prep (c n : Nat) (tail : Cost.Prefix (graph g) (escalated 0 c) n) :
      Cost.Prefix (graph g) (waiting 0 c) (1+(1+(g+n))) :=
    .step (by simp [graph]) (Move.tickW one (by decide))
      (.step (by simp [graph]) (Move.tickW one (by decide))
        (.step (by simp [graph]) (Move.expire (Nat.le_refl g) (by decide) (by omega)) tail))
  induction k with
  | zero =>
    have last : Cost.Prefix (graph g) (escalated 0 0) (1+(1+(1+(1+(g+0))))) :=
      .step (by simp [graph]) (Move.tickE one (by decide))
        (.step (by simp [graph]) (Move.tickE one (by decide))
          (.step (by simp [graph]) (Move.tickE one (by decide))
            (.step (by simp [graph]) (Move.tickE one (by decide))
              (.step (by simp [graph]) (Move.closeE (Nat.le_refl g) (by decide)) (.stop _)))))
    rw [show 0*(6+g) + 6 + 2*g = (1+(1+(g+(1+(1+(1+(1+(g+0)))))))) by omega]
    exact prep 0 _ last
  | succ k ih =>
    have restart : Cost.Prefix (graph g) (escalated 0 (k+1))
        (1+(1+(1+(1+(k*(6+g)+6+2*g))))) :=
      .step (by simp [graph]) (Move.tickE one (by decide))
        (.step (by simp [graph]) (Move.tickE one (by decide))
          (.step (by simp [graph]) (Move.tickE one (by decide))
            (.step (by simp [graph]) (Move.retry one (by decide)) ih)))
    rw [show (k+1)*(6+g) + 6 + 2*g =
      (1+(1+(g+(1+(1+(1+(1+(k*(6+g)+6+2*g)))))))) by rw [Nat.succ_mul]; omega]
    exact prep (k+1) _ restart

#print axioms paying
#print axioms attains
end Escalation
