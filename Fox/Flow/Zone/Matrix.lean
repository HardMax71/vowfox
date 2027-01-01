import Std

/- Integer difference bounds for Fox flow timers.
   Index 0 is the reference clock. Missing entries mean infinity. -/
namespace Fox.Flow.Zone

structure Bound where
  i : Nat
  j : Nat
  k : Int
  deriving DecidableEq, Repr, Inhabited

abbrev Matrix := List Bound
abbrev Valuation := Nat → Int

def Bound.holds (b : Bound) (v : Valuation) := v b.i - v b.j ≤ b.k

def Sat (z : Matrix) (v : Valuation) := ∀ b ∈ z, b.holds v

def Bound.flip (b : Bound) : Bound := ⟨b.j, b.i, -b.k - 1⟩

theorem flip_iff (b : Bound) (v : Valuation) : b.flip.holds v ↔ ¬ b.holds v := by
  simp only [Bound.flip, Bound.holds]
  omega

def pull (f : Nat → Nat) (z : Matrix) : Matrix := z.map fun b => ⟨f b.i, f b.j, b.k⟩

-- Use f i = 0 for a reset clock, f i = i for a retained one.
theorem pull_iff (f : Nat → Nat) (z : Matrix) (v : Valuation) :
    Sat (pull f z) v ↔ Sat z (v ∘ f) := by
  simp [Sat, pull, Bound.holds]

private def tighten (b : Bound) : Matrix → Matrix
  | [] => [b]
  | a :: as =>
    if a.i = b.i ∧ a.j = b.j then {a with k := min a.k b.k} :: as
    else a :: tighten b as

@[simp] theorem sat_cons (b : Bound) (z : Matrix) (v : Valuation) :
    Sat (b :: z) v ↔ b.holds v ∧ Sat z v := List.forall_mem_cons

@[simp] theorem sat_append (x y : Matrix) (v : Valuation) :
    Sat (x ++ y) v ↔ Sat x v ∧ Sat y v := List.forall_mem_append

private theorem tighten_iff (b : Bound) (z : Matrix) (v : Valuation) :
    Sat (tighten b z) v ↔ b.holds v ∧ Sat z v := by
  induction z with
  | nil => simp [tighten, Sat]
  | cons a as ih =>
    rw [tighten]
    split
    · rename_i h
      simp only [sat_cons, Bound.holds, h.1, h.2]
      grind
    · simp only [sat_cons, ih]
      grind

private def compact (xs z : Matrix) := xs.foldr tighten z

private theorem compact_iff (xs z : Matrix) (v : Valuation) :
    Sat (compact xs z) v ↔ Sat xs v ∧ Sat z v := by
  induction xs with
  | nil => simp [compact, Sat]
  | cons a as ih =>
    change Sat (tighten a (compact as z)) v ↔ _
    rw [tighten_iff, ih, sat_cons, and_assoc]

private def pairs (left right : Matrix) : Matrix :=
  left.flatMap fun a => right.map fun b => ⟨a.i,b.j,a.k + b.k⟩

private theorem pairs_iff (left right : Matrix) (v : Valuation) :
    Sat (pairs left right) v ↔ ∀ a ∈ left, ∀ b ∈ right, v a.i - v b.j ≤ a.k + b.k := by
  simp [Sat, pairs, Bound.holds]; grind

-- One Floyd-Warshall pivot. Store only the tightest bound for each pair.
private def via (z : Matrix) (k : Nat) :=
  compact (pairs (z.filter (·.j == k)) (z.filter (·.i == k))) z

private theorem via_iff (z : Matrix) (k : Nat) (v : Valuation) :
    Sat (via z k) v ↔ Sat z v := by
  rw [via, compact_iff, pairs_iff]
  refine and_iff_right_of_imp ?_
  intro h a ha b hb
  obtain ⟨ma, ea⟩ := List.mem_filter.mp ha
  obtain ⟨mb, eb⟩ := List.mem_filter.mp hb
  have ha := h a ma
  have hb := h b mb
  simp only [Bound.holds, eq_of_beq ea, eq_of_beq eb] at ha hb
  omega

def close (n : Nat) (z : Matrix) : Matrix :=
  (List.range (n+1)).foldl via (compact z [])

theorem close_iff (n : Nat) (z : Matrix) (v : Valuation) :
    Sat (close n z) v ↔ Sat z v := by
  have step (ks : List Nat) (m : Matrix) : Sat (ks.foldl via m) v ↔ Sat m v := by
    induction ks generalizing m with
    | nil => rfl
    | cons k ks ih => rw [List.foldl_cons, ih, via_iff]
  rw [close, step, compact_iff]
  simp [Sat]

def inconsistent (z : Matrix) := z.any fun b => b.i == b.j && b.k < 0

theorem inconsistent_empty {z : Matrix} (h : inconsistent z) (v : Valuation) : ¬ Sat z v := by
  obtain ⟨b,mem,hb⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
  intro valid
  have := valid b mem
  simp only [Bound.holds, hb.1] at this
  omega

-- Eliminate a common nonnegative integer delay. An upper bound still
-- applies at the start. Every lower bound must fit under every upper
-- bound at the end. Diagonal differences are unchanged by the delay.
def advance (v : Valuation) (dt : Nat) : Valuation :=
  fun i => if i = 0 then v i else v i + dt

private def lower (b : Bound) := b.i == 0 && b.j != 0
private def upper (b : Bound) := b.i != 0 && b.j == 0

def past (z : Matrix) : Matrix :=
  z.filter (fun b => !lower b) ++ pairs (z.filter upper) (z.filter lower)

private def waitFor (v : Valuation) : Matrix → Nat
  | [] => 0
  | b :: bs => max (v 0 - v b.j - b.k).toNat (waitFor v bs)

-- The same constructive choice used by past_iff is available to the trace reader.
def firstDelay (v : Valuation) (z : Matrix) := waitFor v (z.filter lower)

private theorem wait_le (v : Valuation) (z : Matrix) (dt : Nat) :
    waitFor v z ≤ dt ↔ ∀ b ∈ z, v 0 - v b.j - b.k ≤ dt := by
  induction z with
  | nil => simp [waitFor]
  | cons a as ih =>
    simp only [waitFor, Nat.max_le, ih, List.forall_mem_cons]
    exact and_congr (by omega) Iff.rfl

theorem past_iff (z : Matrix) (v : Valuation) :
    Sat (past z) v ↔ ∃ dt, Sat z (advance v dt) := by
  rw [past, sat_append, pairs_iff]
  simp only [Sat, List.mem_filter, lower, upper, Bool.and_eq_true,
    bne_iff_ne, beq_iff_eq]
  constructor
  · rintro ⟨keep, cross⟩
    let dt := waitFor v (z.filter lower)
    have enough := (wait_le v (z.filter lower) dt).mp (Nat.le_refl _)
    refine ⟨dt, ?_⟩
    intro b mem
    by_cases hi : b.i = 0
    · by_cases hj : b.j = 0
      · simpa [Bound.holds, advance, hi, hj] using keep b (by simp [mem, hj])
      · have := enough b (by simp [lower,mem,hi,hj])
        simp only [Bound.holds, advance, hi, hj, ↓reduceIte]
        omega
    · have h := keep b (by simp [mem, hi])
      by_cases hj : b.j = 0
      · have lim := cross b ⟨mem,hi,hj⟩
        simp only [Bound.holds, hj] at h
        have le : dt ≤ (b.k + v 0 - v b.i).toNat := by
          apply (wait_le ..).mpr
          intro c mc
          simp [lower] at mc
          specialize lim c mc
          omega
        simp only [Bound.holds, advance, hi, hj, ↓reduceIte]
        omega
      · simp only [Bound.holds, advance, hi, hj, ↓reduceIte] at h ⊢
        omega
  · rintro ⟨dt, valid⟩
    constructor
    · rintro b ⟨mem,ok⟩
      have h := valid b mem
      by_cases hi : b.i = 0 <;> by_cases hj : b.j = 0 <;>
        simp [Bound.holds, advance, hi, hj] at h ok ⊢ <;> omega
    · rintro a ⟨ha,ai,aj⟩ b ⟨hb,bi,bj⟩
      have x := valid a ha
      have y := valid b hb
      simp [Bound.holds, advance, ai, aj, bi, bj] at x y
      omega

-- A current expiry locks the scheduler. Only a source satisfying ready
-- may advance time. Zero delay is always allowed by the clock policy.
def pre (ready limits guard : Matrix) (f : Nat → Nat) (target : Matrix) : List Matrix :=
  let now := guard ++ pull f target
  now :: limits.map fun b => ready ++ past (b :: now)

def Covers (zs : List Matrix) (v : Valuation) := ∃ z ∈ zs, Sat z v

theorem pre_iff (ready limits guard : Matrix) (f : Nat → Nat) (target : Matrix) (v : Valuation) :
    Covers (pre ready limits guard f target) v ↔
      ∃ dt, (dt = 0 ∨ (Sat ready v ∧ ∃ b ∈ limits, b.holds (advance v dt))) ∧ Sat guard (advance v dt) ∧
        Sat target (advance v dt ∘ f) := by
  have zero : advance v 0 = v := by funext i; simp [advance]
  conv => lhs; simp only [Covers, pre, List.mem_cons, List.mem_map, or_and_right,
    exists_or, exists_eq_left, sat_append, pull_iff]
  constructor
  · rintro (now | ⟨_,⟨b,hb,rfl⟩,ok⟩)
    · exact ⟨0,.inl rfl,by rwa [zero]⟩
    · rw [sat_append,past_iff] at ok
      obtain ⟨r,d,h⟩ := ok
      rw [sat_cons,sat_append,pull_iff] at h
      exact ⟨d,.inr ⟨r,b,hb,h.1⟩,h.2⟩
  · rintro ⟨d,rfl | ⟨r,b,hb,hit⟩,h⟩
    · exact .inl (by rwa [zero] at h)
    · refine .inr ⟨_,⟨b,hb,rfl⟩,?_⟩
      rw [sat_append,past_iff]
      exact ⟨r,d,by rwa [sat_cons,sat_append,pull_iff,and_iff_right hit]⟩

def reduce (n : Nat) (z : Matrix) : List Matrix :=
  let c := close n z
  if inconsistent c then [] else [c]

theorem reduce_iff (n : Nat) (z : Matrix) (v : Valuation) :
    Covers (reduce n z) v ↔ Sat z v := by
  rw [← close_iff n z v, reduce]
  dsimp only
  split
  · rename_i h
    simp [Covers, inconsistent_empty h v]
  · simp [Covers]

def impliesBound (s : Matrix) (b : Bound) :=
  s.any fun a => a.i == b.i && a.j == b.j && a.k ≤ b.k

private theorem implied {s : Matrix} {b : Bound} (h : impliesBound s b)
    {v : Valuation} (hs : Sat s v) : b.holds v := by
  obtain ⟨a,ma,ok⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  have ha := hs a ma
  simp only [Bound.holds, ok.1.1, ok.1.2] at ha ⊢
  omega

-- Split by the first violated bound. Each piece stays convex even when
-- the complement of the entire matrix is nonconvex.
def subtract (n : Nat) (s : Matrix) : Matrix → List Matrix
  | [] => []
  | b :: bs =>
    if impliesBound s b then subtract n s bs
    else reduce n (b.flip :: s) ++ subtract n (b :: s) bs

@[simp] theorem covers_append (xs ys : List Matrix) (v : Valuation) :
    Covers (xs ++ ys) v ↔ Covers xs v ∨ Covers ys v := by
  simp [Covers, or_and_right, exists_or]

theorem subtract_iff (n : Nat) (s t : Matrix) (v : Valuation) :
    Covers (subtract n s t) v ↔ Sat s v ∧ ¬Sat t v := by
  induction t generalizing s with
  | nil => simp [Covers, subtract, Sat]
  | cons b bs ih =>
    rw [subtract, sat_cons]
    split
    · rename_i h
      rw [ih]
      have := fun hs : Sat s v => implied h hs
      grind
    · rw [covers_append, reduce_iff, sat_cons, flip_iff, ih, sat_cons]
      grind

-- Finite unions of zones. Never fill gaps by taking a convex hull.
abbrev Region := List Matrix

def inside (s t : Matrix) := t.all (impliesBound s)
def apart (s t : Matrix) := t.any fun b => impliesBound s b.flip

theorem inside_sound {s t : Matrix} (h : inside s t) {v : Valuation} (hs : Sat s v) :
    Sat t v :=
  fun b hb => implied (List.all_eq_true.mp h b hb) hs

theorem apart_sound {s t : Matrix} (h : apart s t) {v : Valuation} (hs : Sat s v) :
    ¬ Sat t v := by
  obtain ⟨b,mem,hb⟩ := List.any_eq_true.mp h
  exact fun ht => (flip_iff b v).mp (implied hb hs) (ht b mem)

def intersect (n : Nat) (s t : Matrix) : Region :=
  if inside s t then [s] else if inside t s then [t] else
  if apart s t then [] else reduce n (s ++ t)

@[simp] theorem covers_nil (v : Valuation) : ¬Covers [] v := by simp [Covers]
@[simp] theorem covers_cons (z : Matrix) (zs : Region) (v : Valuation) :
    Covers (z::zs) v ↔ Sat z v ∨ Covers zs v := by simp [Covers, or_and_right, exists_or]

theorem intersect_iff (n : Nat) (s t : Matrix) (v : Valuation) :
    Covers (intersect n s t) v ↔ Sat s v ∧ Sat t v := by
  unfold intersect
  split
  · rename_i h
    simp [and_iff_left_of_imp (inside_sound h (v := v))]
  split
  · rename_i h
    simp [and_iff_right_of_imp (inside_sound h (v := v))]
  split
  · rename_i h
    simpa using apart_sound h (v := v)
  rw [reduce_iff, sat_append]

def difference (n : Nat) (s t : Matrix) : Region :=
  if inside s t then [] else if apart s t then [s] else subtract n s t

theorem difference_iff (n : Nat) (s t : Matrix) (v : Valuation) :
    Covers (difference n s t) v ↔ Sat s v ∧ ¬Sat t v := by
  unfold difference
  split
  · rename_i h
    simpa using inside_sound h (v := v)
  split
  · rename_i h
    simp [and_iff_left_of_imp (apart_sound h (v := v))]
  exact subtract_iff ..

theorem covers_flatMap {α} (xs : List α) (f : α → Region) (v : Valuation) :
    Covers (xs.flatMap f) v ↔ ∃ x ∈ xs, Covers (f x) v := by
  simp [Covers]; grind

end Fox.Flow.Zone
