import Fox.Application.Runtime

/- An observation bounds elapsed time. The caller must justify the endpoints.
   In particular a bound on simultaneous skew alone does not bound elapsed time. -/
namespace Fox.ClockWindow

structure Range where
  low : Nat
  high : Nat
  ordered : low ≤ high

def Range.crosses (r : Range) (deadline : Nat) :=
  decide (r.low ≤ deadline ∧ deadline < r.high)

def Range.remaining (r : Range) (d : Nat) : Range :=
  ⟨d + 1 - r.high, d + 1 - r.low, Nat.sub_le_sub_left r.ordered _⟩

def Range.after (r : Range) (entered : Nat) : Range :=
  if entered = 0 then r else ⟨0,0,Nat.le_refl _⟩

theorem crossing_iff (r : Range) (d : Nat) :
    r.crosses d = true ↔ ∃ a b, r.low ≤ a ∧ a ≤ r.high ∧ r.low ≤ b ∧ b ≤ r.high ∧ a ≤ d ∧ d < b := by
  simp only [Range.crosses, decide_eq_true_eq]
  exact ⟨fun h => ⟨r.low,r.high,by omega⟩,
    fun ⟨_,_,ha,_,_,hb,h,k⟩ => by omega⟩

theorem remaining_exact (r : Range) (d k : Nat) :
    (r.remaining d).low ≤ k ∧ k ≤ (r.remaining d).high ↔
      ∃ n, r.low ≤ n ∧ n ≤ r.high ∧ k = d + 1 - n := by
  have := r.ordered
  simp only [Range.remaining]
  constructor
  · intro h
    exact ⟨max r.low (min r.high (d+1-k)), by omega⟩
  · rintro ⟨n,h⟩
    omega

open Fox.Runtime
variable {S E W : Type}

private def retime (n : Nat) (t : Turn S W) : Turn S W :=
  {t with entered := if t.entered = 0 then 0 else n}

private theorem step_retime (m : Machine S E W) (t : Turn S W) (e : E)
    {u : Nat} (pos : 0 < u) (n : Nat) :
    step m (retime n t) n e = (step m t u e).map (retime n) := by
  cases h : m.run t.frame.current e with
  | none => simp [step,retime,h]
  | some d =>
    simp [step,retime,h]
    split <;> simp_all [Nat.ne_of_gt]

private theorem expire_retime (m : Machine S E W) (f : Frame S) {u : Nat} (pos : 0 < u)
    (n : Nat) (agree : Timed.due m.delay f.current n = Timed.due m.delay f.current u) :
    expire m {frame := f} n = (expire m {frame := f} u).map (retime n) := by
  simp only [expire,Nat.sub_zero,agree]
  split
  · cases m.expiry with
    | none => rfl
    | some e => exact step_retime m ⟨f,0,[]⟩ e pos n
  · rfl

-- Even undo and an expiry followed by a refusal share exactly the same
-- ordered answers. Only the origin of the next clock can depend on now.
theorem turn_retime (m : Machine S E W) (f : Frame S) (input : Input E)
    {u : Nat} (pos : 0 < u) (n : Nat)
    (agree : Timed.due m.delay f.current n = Timed.due m.delay f.current u) :
    turn m {frame := f} n input = (turn m {frame := f} u input).map (retime n) := by
  unfold turn
  rw [expire_retime m f pos n agree]
  cases expire m {frame := f} u with
  | none => rfl
  | some t =>
    cases input with
    | wake => rfl
    | event e =>
      cases h : m.internal e
      · simpa [guard,h] using step_retime m t e pos n
      · simp [guard,h]; rfl
    | undo =>
      cases h : m.canUndo
      · rfl
      · simp [guard,retime]
        split <;> simp_all [Nat.ne_of_gt]

theorem uniform (m : Machine S E W) (f : Frame S) (input : Input E)
    (r : Range) (d : Nat) (timer : m.delay f.current = some d) (clear : r.crosses d = false)
    (t : Turn S W) (ok : turn m {frame := f} r.high input = some t)
    (n : Nat) (lo : r.low ≤ n) (hi : n ≤ r.high) :
    ∃ actual, turn m {frame := f} n input = some actual ∧
      actual.frame = t.frame ∧ actual.answers = t.answers ∧
      n - actual.entered = (if t.entered = 0 then n else 0) := by
  by_cases pos : 0 < r.high
  · have agree : Timed.due m.delay f.current n = Timed.due m.delay f.current r.high := by
      simp [Range.crosses] at clear
      simp [Timed.due,timer]
      omega
    rw [turn_retime m f input pos n agree,ok]
    refine ⟨retime n t,rfl,rfl,rfl,?_⟩
    simp [retime]; split <;> simp_all
  · have zero : n = 0 := by omega
    refine ⟨t,by rwa [show n = r.high by omega],rfl,rfl,?_⟩
    simp [zero]

-- Observed age x differs from true age by an integer in [-early, late].
-- The rule never fires early. Its maximum additional wait is slack ticks.
def SoundAlarm (d early late slack : Nat) (alarm : Nat) : Prop :=
  ∀ t x : Nat, t ≤ x + early → x ≤ t + late →
    (x ≥ alarm → d < t) ∧ (d + 1 + slack ≤ t → x ≥ alarm)

theorem alarm_iff (d early late slack alarm : Nat) :
    SoundAlarm d early late slack alarm ↔
      d + 1 + late ≤ alarm ∧ alarm + early ≤ d + 1 + slack := by
  constructor
  · intro h
    have a := (h d (d+late) (by omega) (by omega)).1
    have b := (h (d+1+slack) (d+1+slack-early) (by omega) (by omega)).2 (by omega)
    omega
  · intro h t x ht hx
    omega

theorem slack_iff (d early late slack : Nat) :
    (∃ alarm, SoundAlarm d early late slack alarm) ↔ early + late ≤ slack := by
  simp only [alarm_iff]
  exact ⟨by rintro ⟨k,h⟩; omega, fun h => ⟨d+1+late,by omega⟩⟩

/-- A nonmonotone predicate on the same single observation cannot improve
    the bound. Both possible worlds can report x = d + late. -/
theorem predicate_slack_iff (d early late slack : Nat) :
    (∃ fires : Nat → Prop, ∀ t x : Nat, t ≤ x + early → x ≤ t + late →
      (fires x → d < t) ∧ (d + 1 + slack ≤ t → fires x)) ↔ early + late ≤ slack := by
  constructor
  · rintro ⟨fires,ok⟩
    apply Classical.byContradiction
    intro insufficient
    exact (Nat.lt_irrefl d) ((ok d (d+late) (by omega) (by omega)).1
      ((ok (d+1+slack) (d+late) (by omega) (by omega)).2 (by omega)))
  · intro enough
    obtain ⟨k,sound⟩ := (slack_iff d early late slack).mpr enough
    exact ⟨fun x => x ≥ k,sound⟩

end Fox.ClockWindow
