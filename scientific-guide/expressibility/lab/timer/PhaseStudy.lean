import EscalationStudy

/- A total finite check against the compiled timed interpreter. Keep elapsed
   costs uncapped. Charge only a successful Open on an already started case. -/
namespace PhaseStudy
open Fox Fox.Runtime RuntimeStudy TurnTime
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
set_option synthInstance.maxSize 4096

inductive Stage | waiting (flag : Bool) | escalated | closed
inductive Offer | wake | reopen | flag | finish
open Stage

def row : Stage → Record
  | .waiting f => ⟨"Waiting", [("flag", .num (if f then 1 else 0))]⟩
  | .escalated => ⟨"Escalated", []⟩
  | .closed => ⟨"Closed", []⟩

def offer : Offer → Input Record
  | .wake => .wake
  | .reopen => .event ⟨"Desk.Open", []⟩
  | .flag => .event ⟨"Desk.Flag", []⟩
  | .finish => .event ⟨"Desk.Close", []⟩

def phase (s : Stage) (a k : Nat) : Escalation.State :=
  match s with
  | .waiting _ => .waiting a k
  | .escalated => .escalated a k
  | .closed => .closed

def valid (s : Stage) (a : Nat) : Prop :=
  match s with
  | .waiting _ => a ≤ 2
  | .escalated => a ≤ 4
  | .closed => True

structure Next where
  stage : Stage
  age : Nat
  spent : Nat

def alerted (age : Nat) : Offer → Next
  | .reopen => ⟨.waiting false, 0, 1⟩
  | .finish => ⟨.closed, 0, 0⟩
  | _ => ⟨.escalated, age, 0⟩

def next (s : Stage) (age : Nat) (i : Offer) : Next :=
  match s with
  | .waiting f =>
    if 2 < age then alerted 0 i else
    match i with
    | .finish => ⟨.closed, 0, 0⟩
    | .flag => ⟨.waiting true, age, 0⟩
    | _ => ⟨.waiting f, age, 0⟩
  | .escalated => if 4 < age then ⟨.closed, 0, 0⟩ else alerted age i
  | .closed => ⟨.closed, age, 0⟩

def charge (i : Offer) (v : View Record Record) : Nat :=
  match i, v.answers.getLast? with
  | .reopen, some (.commit _ _) => 1
  | _, _ => 0

def project (i : Offer) (v : View Record Record) :=
  (v.frame.current, v.frame.stack, v.age, charge i v)

abbrev cell (p : Program) (s : Stage) (a : Nat) (i : Offer) :=
  let n := next s a i
  (boundedTurn p.runtime ⟨⟨row s, []⟩, a, []⟩ (offer i)).map (project i)
    = some (row n.stage, [], n.age, n.spent)

def stages := [waiting false, waiting true, escalated, closed]
def offers := [Offer.wake, .reopen, .flag, .finish]

def audit (p : Program) : Bool :=
  stages.all fun s => (List.range 6).all fun a => offers.all fun i =>
    decide (cell p s a i)

theorem audited (p : Program) (compiled : Source.exampleProgram Generated.parsed = .ok p) :
    audit p = true := by
  have ok : (Source.exampleProgram Generated.parsed).toOption.map audit = some true := by
    decide +kernel
  simpa [compiled,Except.toOption] using ok

theorem turn_cell {p : Program} (ok : audit p = true)
    (s : Stage) (x : Nat) (i : Offer) : cell p s (cap 4 x) i := by
  have mem : s ∈ stages := by
    cases s with
    | waiting b => cases b <;> simp [stages]
    | _ => simp [stages]
  have lt : cap 4 x ∈ List.range 6 := by simp [cap]; omega
  have inp : i ∈ offers := by cases i <;> simp [offers]
  unfold audit at ok
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp ok _ mem) _ lt) _ inp)


theorem step_bound (s : Stage) (a k g w : Nat) (i : Offer)
    (age : valid s a) (gap : w ≤ g) :
    let n := next s (cap 4 (a+w)) i
    n.spent ≤ k → valid n.stage n.age ∧
      Escalation.Move g (phase s a k) w (phase n.stage n.age (k - n.spent)) := by
  intro n credit
  dsimp only [n] at credit ⊢
  clear n
  by_cases h : 2 < min (a+w) 5 <;> by_cases j : 4 < min (a+w) 5 <;>
    cases s <;> cases i <;>
    simp only [next,cap,Nat.reduceAdd,h,j,ite_true,ite_false,alerted,
      phase,valid,Nat.sub_zero] at credit age ⊢ <;>
    constructor
    <;> first
      | trivial
      | omega
      | exact .closeW gap age
      | exact .closeE gap age
      | exact .idle gap
      | exact .expire gap age (by omega)
      | (rw [show min (a+w) 5 = a+w by omega]; exact .tickW gap (by omega))
      | (rw [show min (a+w) 5 = a+w by omega]; exact .tickE gap (by omega))
      | (cases k with
         | zero => omega
         | succ k => first | exact .retry gap (by omega) | exact .late gap age (by omega))


/-- Prefix of the concrete process up to and including the first closing
    turn. The restriction on paid reopens is a premise on the input stream. -/
abbrev Saved := Store Record Record
def elapsed (st : Saved) := cap 4 (st.clock - st.entered)

inductive Prefix (p : Program) (g : Nat) : Saved → Nat → Nat → Prop
  | stop (st k) : Prefix p g st k 0
  | step {st : Saved} {k w b : Nat} {t : Turn Record Record} (i : Offer) :
      st.frame.current.tag ≠ "Closed" → w ≤ g →
      turn p.runtime st (st.clock+w) (offer i) = some t →
      charge i (observe 4 (st.clock+w) t) ≤ k →
      Prefix p g (save st (toString st.revision) (st.clock+w) t)
        (k - charge i (observe 4 (st.clock+w) t)) b →
      Prefix p g st k (w+b)

theorem lift {p : Program} (bounded : Bounded p.runtime 4) (good : audit p = true)
    {g k cost : Nat} {st : Saved} (run : Prefix p g st k cost)
    (early : st.entered ≤ st.clock) (s : Stage)
    (frame : st.frame.current = row s) (stack : st.frame.stack = [])
    (safe : valid s (elapsed st)) :
    Cost.Prefix (Escalation.graph g) (phase s (elapsed st) k) cost := by
  induction run generalizing s with
  | stop => exact .stop _
  | @step st k w b t i live gap executed credit _ ih =>
    have active : (Escalation.graph g).pending (phase s (elapsed st) k) := by
      cases s <;> simp [Escalation.graph,phase] <;> simp [frame,row] at live
    have result := simulation p.runtime 4 bounded st (st.clock+w) (offer i)
    have time : cap 4 (st.clock+w-st.entered) = cap 4 (elapsed st + w) := by
      unfold elapsed cap
      omega
    rw [executed] at result
    have fr : st.frame = ⟨row s, []⟩ := by
      rw [← frame, ← stack]
    simp only [Option.map_some,start,time,fr] at result
    have table := turn_cell good s (elapsed st + w) i
    unfold cell at table
    dsimp only at table
    rw [← result] at table
    simp only [Option.map_some,Option.some.injEq,project,Prod.mk.injEq] at table
    obtain ⟨rowEq,empty,ageEq,spentEq⟩ := table
    have paid := step_bound s (elapsed st) k g w i safe gap
      (by rw [← spentEq]; exact credit)
    refine .step active paid.2 ?_
    · have timeOk : t.entered ≤ st.clock + w := turn_time p.runtime executed (by omega)
      have h := ih timeOk _ rowEq empty
      dsimp only [elapsed,save] at h
      simp only [observe] at ageEq
      rw [ageEq,spentEq] at h
      exact h paid.1

theorem result :
    Generated.inputLines.map (String.intercalate "\n") = [EscalationStudy.sourceText] ∧
    Parser.DerivedFiles Generated.inputLines Generated.parsed ∧
    ∃ p, Source.exampleProgram Generated.parsed = .ok p ∧ Correct p ∧
      ∀ g k cost (st : Saved), Prefix p g st k cost → st.entered = st.clock →
        st.frame.current = row (.waiting false) → st.frame.stack = [] →
        cost ≤ k * (6+g) + 6 + 2*g := by
  obtain ⟨src,tree,p,compiled,correct,delays,_⟩ := EscalationStudy.result
  refine ⟨src,tree,p,compiled,correct,?_⟩
  intro g k cost st run initial frame stack
  have zero : elapsed st = 0 := by simp [elapsed,initial,cap]
  have lifted := lift (EscalationStudy.bounded p delays) (audited p compiled) run
    (by omega) (.waiting false) frame stack (by simp [zero,valid])
  rw [zero] at lifted
  exact Cost.upper _ (Escalation.paying g) _ _ lifted

#print axioms audited
#print axioms lift
#print axioms result
end PhaseStudy
