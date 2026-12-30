import Boundary

/- Count internal state names, including the reserved origin. The public
   trace consists of exactly one refusal reason or ordered work list per input. -/
namespace Minimum
open Fox Tables Realize Boundary

abbrev Word := List String

def Implements (es : Word) (f : Demand) (ss ws : Word) (g : TableFn) : Prop :=
  Closed ss es ws g ∧ Correct (program ss es ws g) ∧
  ∀ xs, Good es xs →
    (run (program ss es ws g) (bare "fresh") xs).map (List.map observe) =
      .ok (expected f [] xs)

def Uses (es : Word) (f : Demand) (n : Nat) :=
  ∃ ss ws g, Implements es f ss ws g ∧ ss.length = n

/-- A residual is the entire reply function on future legal words. -/
def EqualFuture (es : Word) (f : Demand) (h k : Word) :=
  ∀ z, Good es z → expected f h z = expected f k z

/-- Include a commit with empty work. A later refusal never unopens the case. -/
def Opened (es : Word) (f : Demand) (h : Word) :=
  Good es h ∧ ∃ ws, Except.ok ws ∈ expected f [] h

structure Separate (es : Word) (f : Demand) (reps : List Word) : Prop where
  live : ∀ h ∈ reps, Opened es f h
  apart : reps.Pairwise (fun h k => ¬ EqualFuture es f h k)

structure Basis (es : Word) (f : Demand) (reps : List Word) : Prop extends Separate es f reps where
  total : ∀ h, Opened es f h → ∃ k ∈ reps, EqualFuture es f h k

variable {es ss ws : Word} {f : Demand} {g : TableFn} {reps : List Word}

def finish (g : TableFn) (h : Word) : String := h.foldl (step g) "fresh"
def out (g : TableFn) (s : String) (xs : Word) := (reference g s xs).map observe

theorem join {h z : Word} (hh : Good es h) (hz : Good es z) : Good es (h ++ z) := by
  intro e mem
  exact (List.mem_append.mp mem).elim (hh e) (hz e)

theorem expected_cat (f : Demand) (h u v : Word) :
    expected f h (u ++ v) = expected f h u ++ expected f (h ++ u) v := by
  induction u generalizing h with
  | nil => simp [expected]
  | cons e u ih => simp [expected,ih]

theorem out_cat (g : TableFn) (s : String) (u v : Word) :
    out g s (u ++ v) = out g s u ++ out g (u.foldl (step g) s) v := by
  induction u generalizing s with
  | nil => simp [out,reference]
  | cons e u ih =>
    change observe (answer (g s e)) :: out g (step g s e) (u ++ v) =
      (observe (answer (g s e)) :: out g (step g s e) u) ++ _
    rw [ih,List.cons_append,List.foldl_cons]

theorem full (ok : Implements es f ss ws g) {h : Word} (hh : Good es h) :
    out g "fresh" h = expected f [] h := by
  have eq := ok.2.2 h hh
  rw [all_traces _ _ _ _ (reachable ok.1) _ ok.1.fresh _ hh] at eq
  exact Except.ok.inj eq

theorem suffix (ok : Implements es f ss ws g) {h z : Word}
    (hh : Good es h) (hz : Good es z) : out g (finish g h) z = expected f h z := by
  have eq := full ok (join hh hz)
  rw [out_cat,expected_cat,full ok hh,List.nil_append] at eq
  exact List.append_cancel_left eq

theorem inNames (c : Closed ss es ws g) {h : Word} (hh : Good es h) :
    finish g h ∈ ss := by
  suffices all : ∀ s ∈ ss, h.foldl (step g) s ∈ ss from all _ c.fresh
  induction h with
  | nil => exact fun _ mem => mem
  | cons e h ih =>
    intro s mem
    exact ih (fun x mx => hh x (by simp [mx])) _
      (reachable c s mem e (hh e (by simp)))

private theorem stays (c : Closed ss es ws g) {h : Word} (hh : Good es h)
    (s : String) (mem : s ∈ ss) (live : s ≠ "fresh" ∨ ∃ w, Except.ok w ∈ out g s h) :
    h.foldl (step g) s ≠ "fresh" := by
  induction h generalizing s with
  | nil => simpa [out,reference] using live
  | cons e h ih =>
    have he := hh e (by simp)
    have cell := c.cells s mem e he
    apply ih (fun x mx => hh x (by simp [mx])) _ (reachable c s mem e he)
    cases eq : g s e with
    | accept t work =>
      rw [eq] at cell
      left
      exact cell.2.1
    | refuse reason =>
      change s ≠ "fresh" ∨ ∃ w, Except.ok w ∈ out g s h
      simpa [out,reference,eq,answer,observe,after] using live

theorem nonorigin (ok : Implements es f ss ws g) {h : Word} (op : Opened es f h) :
    finish g h ≠ "fresh" := by
  apply stays ok.1 op.1 _ ok.1.fresh
  right
  rw [full ok op.1]
  exact op.2

def keep (g : TableFn) (reps : List Word) := "fresh" :: reps.map (finish g)

theorem kept (ok : Implements es f ss ws g) (a : Separate es f reps) :
    (keep g reps).Nodup ∧ keep g reps ⊆ ss := by
  constructor
  · rw [keep,List.nodup_cons]
    constructor
    · intro mem
      obtain ⟨h,m,eq⟩ := List.mem_map.mp mem
      exact nonorigin ok (a.live h m) eq
    · apply List.pairwise_map.mpr
      refine a.apart.imp_of_mem ?_
      intro h k mh mk diff same
      apply diff
      intro z hz
      rw [← suffix ok (a.live h mh).1 hz,← suffix ok (a.live k mk).1 hz,same]
  · intro s mem
    rcases List.mem_cons.mp mem with rfl | m
    · exact ok.1.fresh
    obtain ⟨h,mh,rfl⟩ := List.mem_map.mp m
    exact inNames ok.1 (a.live h mh).1

theorem lower (a : Separate es f reps) {n : Nat} (impl : Uses es f n) :
    reps.length + 1 ≤ n := by
  obtain ⟨ss,ws,g,ok,rfl⟩ := impl
  have k := kept ok a
  simpa [keep] using k.1.length_le_of_subset k.2

/-- Repeatedly extend a separated family. A concrete implementing table
    bounds the number of possible extensions. This is a classical argument. -/
theorem bounded_basis {n : Nat}
    (bound : ∀ r, Separate es f r → r.length < n) : ∃ reps, Basis es f reps := by
  suffices aux : ∀ fuel : Nat, ∀ xs : List Word, Separate es f xs →
      n ≤ xs.length + fuel → ∃ reps, Basis es f reps by
    exact aux n [] ⟨by simp, by simp⟩ (by simp)
  intro fuel
  induction fuel with
  | zero =>
    intro xs sep room
    have := bound xs sep
    omega
  | succ fuel ih =>
    intro xs sep room
    by_cases total : ∀ h, Opened es f h → ∃ k ∈ xs, EqualFuture es f h k
    · exact ⟨xs,sep,total⟩
    rw [Classical.not_forall] at total
    obtain ⟨h,fail⟩ := total
    have live : Opened es f h := Classical.byContradiction fun no => fail fun yes => (no yes).elim
    apply ih (h :: xs) _ (by simp; omega)
    constructor
    · intro k mk
      rcases List.mem_cons.mp mk with rfl | m
      · exact live
      · exact sep.live k m
    · exact List.pairwise_cons.mpr ⟨fun k m eq => fail (fun _ => ⟨k,m,eq⟩),sep.apart⟩

theorem representatives (fits : Boundary.Fits es f) : ∃ reps, Basis es f reps := by
  obtain ⟨ss,ws,g,c,correct',traces⟩ := fits
  have used : Uses es f ss.length := ⟨ss,ws,g,⟨c,correct',traces⟩,rfl⟩
  exact bounded_basis (n := ss.length) (fun _ sep => lower sep used)

#print axioms lower
#print axioms representatives
end Minimum
