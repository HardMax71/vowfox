import Std

/- A finite certificate for a shared lottery. Ages 0..5 and offsets 0,1
   make seven possible readings. One bit is fixed before the interview.
   No probabilities enter the kernel. All inequalities are scaled by the
   common denominators of the two proposed probability vectors. -/
namespace FiveDeadlines

-- A timely reading at deadline d can be any integer in [0,d+1].
-- Even a decoder told d cannot release a cell hit by this prefix.
def forced (code : List Bool) (d x : Nat) : Nat :=
  if (code.take (d+2)).contains (code[x]?.getD false) then 1 else 0

def misses (code : List Bool) (d : Nat) : Nat :=
  ((List.range 6).map fun t =>
    if d < t then forced code d t + forced code d (t+1) else 0).sum

def expensive (c : List Bool) : Prop :=
  391 ≤ 35 * misses c 0 + 10 * misses c 1 + 18 * misses c 2 + 42 * misses c 3

instance (c : List Bool) : Decidable (expensive c) := by unfold expensive; infer_instance

-- No choice of the seven bits has smaller weighted loss, even given d.
set_option maxHeartbeats 2500000 in
theorem lower : ∀ a b c d e f g : Bool, expensive [a,b,c,d,e,f,g] := by
  decide +kernel

-- One question asks whether exact age (k-1) is late. For k=2,3,4,5,
-- its yes answer is equivalent to d+1 < k. The saved bit is k ≤ t+b.
def fires (k d t b : Nat) : Prop := d + 1 < k ∧ k ≤ t+b
instance (k d t b : Nat) : Decidable (fires k d t b) := by unfold fires; infer_instance

theorem safe (k d t b : Nat) (timely : t ≤ d) (err : b ≤ 1) :
    ¬fires k d t b := by unfold fires; omega

def cost (k d : Nat) : Nat :=
  ((List.range 6).map fun t =>
    if d < t then
      (if fires k d t 0 then 0 else 1) + (if fires k d t 1 then 0 else 1)
    else 0).sum

def scaled (d : Nat) := 70 * cost 2 d + 90 * cost 3 d + 126 * cost 4 d + 29 * cost 5 d

theorem upper (d : Nat) (h : d < 5) : scaled d ≤ 3 * 391 := by
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

theorem weights : 70 + 90 + 126 + 29 = 315 ∧ 35 + 10 + 18 + 42 = 105 := by decide

#print axioms lower
#print axioms safe
#print axioms upper
#print axioms weights
end FiveDeadlines
