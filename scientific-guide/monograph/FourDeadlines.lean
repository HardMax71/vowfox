import Std

/- A permanent one-bit sensor for the permit office in Chapter 10.
   t ∈ {0,...,4}, b ∈ {0,1}, d ∈ {0,...,3}. The lower bound even gives the
   decoder the exact deadline. The upper bound uses only "Is age 2 late?". -/
namespace FourDeadlines
abbrev Encoder := Nat → Bool
abbrev Decoder := Nat → Bool → Bool

def Safe (code : Encoder) (fire : Decoder) : Prop :=
  ∀ d < 4, ∀ t ≤ d, ∀ b ≤ 1, fire d (code (t+b)) = false

def lost (code : Encoder) (fire : Decoder) (d t : Nat) : Nat :=
  if d < t then
    (if fire d (code t) then 0 else 1) +
    (if fire d (code (t+1)) then 0 else 1)
  else 0

def misses (code : Encoder) (fire : Decoder) (d : Nat) : Nat :=
  lost code fire d 0 + lost code fire d 1 + lost code fire d 2 +
    lost code fire d 3 + lost code fire d 4

-- If deadline 2 can use both bits for timely readings, it must miss
-- all four late pairs. Otherwise readings 0,...,3 share one code,
-- so deadline 0 must miss the four pairs at ages 1 and 2.
theorem lower (code : Encoder) (fire : Decoder) (safe : Safe code fire) :
    4 ≤ misses code fire 0 ∨ 4 ≤ misses code fire 2 := by
  by_cases never : ∀ a, fire 2 a = false
  · right
    simp [misses,lost,never]
  · left
    have same : ∀ a b, fire 2 a = false → fire 2 b = false → a = b := by
      intro a b ha hb
      cases a <;> cases b <;> first | rfl | exact False.elim (never (by
        intro x; cases x <;> assumption))
    have low (x : Nat) (hx : x ≤ 3) : fire 0 (code x) = false := by
      have early : fire 2 (code x) = false := by
        have h := safe 2 (by decide) (min x 2) (by omega) (x - min x 2) (by omega)
        rwa [show min x 2 + (x - min x 2) = x by omega] at h
      rw [same _ (code 0) early (safe 2 (by decide) 0 (by decide) 0 (by decide))]
      exact safe 0 (by decide) 0 (by decide) 0 (by decide)
    have one : lost code fire 0 1 = 2 := by
      simp [lost, low 1 (by decide), low 2 (by decide)]
    have two : lost code fire 0 2 = 2 := by
      simp [lost, low 2 (by decide), low 3 (by decide)]
    unfold misses
    omega

def sensor (x : Nat) : Bool := decide (3 ≤ x)
def alarm (d : Nat) (bit : Bool) : Bool := decide (d < 2) && bit

theorem upper_safe : Safe sensor alarm := by
  intro d hd t ht b hb
  simp [sensor, alarm]
  omega

theorem upper_counts :
    (misses sensor alarm 0, misses sensor alarm 1,
      misses sensor alarm 2, misses sensor alarm 3) = (3,1,4,2) := by decide

theorem attainable : ∃ (code : Encoder) (dec : Bool → Bool → Bool),
    let fire := fun d => dec (decide (d < 2))
    Safe code fire ∧ ∀ d < 4, misses code fire d ≤ 4 := by
  refine ⟨sensor, Bool.and, upper_safe, ?_⟩
  intro d hd
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

#print axioms lower
#print axioms upper_safe
#print axioms upper_counts
#print axioms attainable
end FourDeadlines
