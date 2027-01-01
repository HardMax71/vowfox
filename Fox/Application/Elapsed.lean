import Fox.Application.Verdict

/- The search keeps a reset coordinate. A caller keeps only the last
   returned age and adds each new gap. Relate the two for a whole trace. -/
namespace Fox.Placement.Schedules
open Fox.Runtime Flow.Zone

variable {S E W : Type} (m : Machine S E W) (obs : Nat → Observation S E W)
  (v : Valuation)

def elapsed : Nat → Nat → Frame S → List Nat → Bool
  | _,_,_,[] => true
  | last,age,f,i::ys =>
    let n := age + (v i - v last).toNat
    let o := obs i
    match turn m {frame := f} n o.input with
    | none => false
    | some t =>
      let remaining := n - t.entered
      (o.age.all (· == remaining) && o.accepts t.frame t.answers) &&
        elapsed i remaining t.frame ys

theorem gaps {pre last ys} {p : Position S} (prior : v p.origin.index ≤ v last)
    (starts : ∀ i ∈ ys, v last ≤ v i) (ord : ordered pre v ys) :
    replay m obs v (some p) ys = elapsed m obs v last (p.origin.age last v) p.frame ys := by
  induction ys generalizing p last with
  | nil => rfl
  | cons i ys ih =>
    have early := starts i List.mem_cons_self
    have age : p.origin.age last v + (v i - v last).toNat = p.origin.age i v := by
      unfold Origin.age
      omega
    rw [replay,elapsed,age]
    unfold advance effect
    dsimp only
    cases step : turn m {frame := p.frame} (p.origin.age i v) (obs i).input with
    | none => simp [replay]
    | some t =>
      have earlier : v (p.origin.next i (decide (t.entered = 0))).index ≤ v i := by
        unfold Origin.next
        split
        · exact Int.le_trans prior early
        · exact Int.le_refl _
      have after := p.origin.elapsed m p.frame (obs i).input (show v p.origin.index ≤ v i from by omega) (Int.le_refl _) step
      simp only [Int.sub_self,Int.toNat_zero,Nat.add_zero] at after
      have tail := ih (p := ⟨t.frame,p.origin.next i (decide (t.entered = 0))⟩)
        earlier (fun j h => (ord.1 j h).2) ord.2
      simp only [after] at tail
      cases claim : (obs i).age with
      | none =>
        cases seen : (obs i).accepts t.frame t.answers <;>
          simp [signature,guard,Option.all,bind,pure,failure,seen,replay,tail]
      | some a =>
        by_cases eq : a = p.origin.age i v - t.entered
        · subst a
          cases seen : (obs i).accepts t.frame t.answers <;>
            simp [signature,guard,Option.all,bind,pure,failure,seen,replay,tail]
        · simp [signature,guard,Option.all,bind,failure,replay,eq,Ne.symm eq]

end Fox.Placement.Schedules

namespace Fox.Placement.Exhaustion
open Schedules Fox.Runtime

variable {S E W : Type} {q : Problem S E W} {e : Evidence}
  {f : Frame S} {age : Nat}

/-- A returned bit is present exactly when one admissible order and
    assignment reproduces it with ordinary, successive elapsed gaps. -/
theorem Verdict.exactlyElapsed (r : Verdict q ⟨f,⟨0,age⟩⟩ e) (pre : q.pre = e.pre) (b : Bool) :
    r.includes b ↔ ∃ w, Admits e w ∧ elapsed q.machine q.obs w.val 0 age f w.ids = b := by
  rw [r.exactly pre]
  apply exists_congr
  intro w
  apply and_congr_right
  intro ok
  have starts : ∀ i ∈ w.ids, w.val 0 ≤ w.val i := by
    intro i hi
    have := (ok.2.2.2.1 i (ok.2.1.mem_iff.mp hi)).1
    omega
  have eq := gaps q.machine q.obs w.val (p := ⟨f,⟨0,age⟩⟩) (Int.le_refl _) starts ok.2.2.1
  simp only [Origin.age,Int.sub_self,Int.zero_add,Int.toNat_natCast] at eq
  rw [observes,eq]

end Fox.Placement.Exhaustion
