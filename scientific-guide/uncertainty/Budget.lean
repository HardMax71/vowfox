import Std

/- One observation, one stored symbol, one later query. A decoding rule
   specifies a response for each possible query. Weights are integer counts. -/
namespace Budget

variable {O M Q A H : Type}

def score (obs : List O) (f : O → Nat) := (obs.map f).sum

theorem pointwise (obs : List O) (f g : O → Nat) (better : ∀ o ∈ obs, f o ≤ g o) :
    score obs f ≤ score obs g := by
  induction obs with
  | nil => exact Nat.le_refl _
  | cons o obs ih =>
    simp only [score,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (better o (by simp)) (ih fun x h => better x (by simp [h]))

def gain (w : O → Q → A → Nat) (queries : List Q) (o : O) (rule : Q → A) :=
  score queries fun q => w o q (rule q)

-- For a fixed decoder table, maximise independently at each observation.
-- This remains valid if the query and observation are correlated.
theorem best_encoder (obs : List O) (w : O → Q → A → Nat) (qs : List Q)
    (decode : M → Q → A) (pick : O → M)
    (best : ∀ o ∈ obs, ∀ m, gain w qs o (decode m) ≤ gain w qs o (decode (pick o))) :
    ∀ encode : O → M,
      score obs (fun o => gain w qs o (decode (encode o))) ≤
      score obs (fun o => gain w qs o (decode (pick o))) :=
  fun enc => pointwise obs _ _ (fun o h => best o h (enc o))

-- Correct answers to one fixed query, when the required answers are
-- pairwise distinct, must be encoded using pairwise distinct symbols.
theorem capacity [DecidableEq A] (histories : List H) (symbols : List M)
    (required : H → A) (encode : H → M) (decode : M → A)
    (different : (histories.map required).Nodup)
    (allowed : ∀ h ∈ histories, encode h ∈ symbols) :
    (histories.filter fun h => decide (decode (encode h) = required h)).length ≤ symbols.length := by
  let ok := fun h => decide (decode (encode h) = required h)
  have distinct : ((histories.filter ok).map encode).Nodup := by
    apply List.pairwise_map.mpr
    apply ((List.pairwise_map.mp different).filter ok).imp_of_mem
    intro x y hx hy ne eq
    have cx := of_decide_eq_true (List.mem_filter.mp hx).2
    have cy := of_decide_eq_true (List.mem_filter.mp hy).2
    exact ne (cx.symm.trans ((congrArg decode eq).trans cy))
  have sub : (histories.filter ok).map encode ⊆ symbols := by
    intro m hm
    obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hm
    exact allowed h (List.mem_filter.mp hh).1
  simpa only [List.length_map] using distinct.length_le_of_subset sub

end Budget
