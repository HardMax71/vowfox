import Fox.Application.Verdict

/- A block at one instant can change state on every turn. At each depth
   compare the actual effect of every possible ID on the common frame,
   including the complete undo stack, observation and age. We can safely
   overapproximate the remaining IDs by trying even those already used. -/
namespace Fox.Placement.Exhaustion
open Schedules Fox.Runtime Flow.Zone

variable {S E W : Type} (q : Problem S E W)

private abbrev View (S : Type) := S × List S × Nat

private def view (v : Valuation) (t : Int) (p : Position S) : View S :=
  (p.frame.current,p.frame.stack,(t - v p.origin.index + p.origin.initial).toNat)

private def tick (r : View S) (i : Nat) : Option (View S) :=
  (effect q.machine q.obs ⟨r.1,r.2.1⟩ i r.2.2).map fun (f,keep) =>
    (f.current,f.stack,if keep then r.2.2 else 0)

private theorem tick_eq (p : Position S) (v : Valuation) (t : Int) (i : Nat) (atTime : v i = t) :
    (Schedules.advance q.machine q.obs p i v).map (view v t) = tick q (view v t p) i := by
  subst t
  unfold Schedules.advance tick
  rw [Option.map_map]
  apply Option.map_congr
  rintro ⟨f,keep⟩ _
  cases keep <;> simp [view,Function.comp,Origin.next]

variable [DecidableEq S]

private def block (xs : List Nat) : Nat → View S → Option Bool
  | 0,_ => some true
  | n+1,r => do
    let i ← xs.head?
    let result := tick q r i
    guard (xs.all fun j => decide (tick q r j = result))
    match result with
    | none => some false
    | some next => if next = r then some true else block xs n next

private theorem fixed {xs n r b} (ok : block q xs n r = some b)
    {v t ys} (len : List.length ys = n) (mem : ∀ i ∈ ys, i ∈ xs ∧ v i = t)
    {p} (atStart : view v t p = r) :
    Schedules.replay q.machine q.obs v (some p) ys = b := by
  induction n generalizing r ys p with
  | zero =>
    simp [block] at ok
    simp [List.length_eq_zero_iff.mp len,Schedules.replay,ok]
  | succ n ih =>
    cases ys with
    | nil => contradiction
    | cons i ys =>
      have step := mem i List.mem_cons_self
      have more := fun j (h : j ∈ ys) => mem j (List.mem_cons_of_mem _ h)
      have next := tick_eq q p v t i step.2
      rw [atStart] at next
      have tail := Nat.succ.inj len
      cases xs with
      | nil => simp at step
      | cons x xs =>
        simp only [block,List.head?_cons,Option.bind_some,bind,pure,guard] at ok
        by_cases all : (x::xs).all fun j => decide (tick q r j = tick q r x)
        · have eq := of_decide_eq_true (List.all_eq_true.mp all i step.1)
          rw [eq] at next
          simp [all] at ok
          rw [Schedules.replay]
          cases h : Schedules.advance q.machine q.obs p i v with
          | none =>
            rw [h,Option.map_none] at next
            simp [←next] at ok
            simp [Schedules.replay,ok]
          | some u =>
            rw [h,Option.map_some] at next
            rw [←next] at ok
            apply ih _ tail more rfl
            by_cases same : view v t u = r
            · simp [same] at ok
              rw [same]
              cases n with
              | zero => simp [block,ok]
              | succ k =>
                have hx := next.symm.trans (congrArg some same)
                simp only [block,List.head?_cons,Option.bind_some,bind,pure,guard,all,ite_true]
                simp [hx,ok]
            · simpa [same] using ok
        · simp [all,failure] at ok

def simultaneous (e : Evidence) (f : Frame S) (age atMs : Nat) : Option Bool := do
  guard (e.ids.all fun i => (e.window i).low == atMs && (e.window i).high == atMs)
  block q e.ids e.ids.length (f.current,f.stack,age+atMs)

theorem simultaneous_sound {e f age atMs b} (ok : simultaneous q e f age atMs = some b) :
    Goal q ⟨f,⟨0,age⟩⟩ e.ids e.compile b := by
  intro v ys perm _ valid
  have bounds := ((e.compile_iff _).mp valid).1
  unfold simultaneous at ok
  by_cases all : e.ids.all fun i => (e.window i).low == atMs && (e.window i).high == atMs
  · simp [guard,all] at ok
    apply fixed q ok perm.length_eq (v := v) (t := v 0 + atMs)
    · intro i h
      have m := perm.mem_iff.mp h
      have pair := List.all_eq_true.mp all i m
      simp only [Bool.and_eq_true,beq_iff_eq] at pair
      have := bounds i m
      exact ⟨m,by omega⟩
    · simp [view]; omega
  · simp [guard,all,failure] at ok

end Fox.Placement.Exhaustion
