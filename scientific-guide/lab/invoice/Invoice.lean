import Workflow
import Obstruction
import Consulting_Invoice

/- Check the concrete invoice source against the independent Boolean workflow.
   Each cell is reduced, then a single invariant lifts the check to all words. -/
namespace Invoice
open Fox Tables Realize Boundary Minimum Generated Workflow.Approval
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
set_option synthInstance.maxSize 4096

def sourceText := include_str "approval.fox"
def states := ["fresh","Ready","ManagerOnly","FinanceOnly","Both","Issued"]
def mask : String → BitVec 3
  | "ManagerOnly" => 1
  | "FinanceOnly" => 2
  | "Both" => 3
  | "Issued" => 7
  | _ => 0

def raw (s e : String) : Answer :=
  (decideStep typedProgram (bare s) (bare e)).toOption.getD (.reject "unexpected")

def dest (s e : String) := ((raw s e).after (bare s)).tag

theorem cells (s e : String) (hs : s ∈ states) (he : e ∈ events) :
    decideStep typedProgram (bare s) (bare e) = .ok (raw s e) ∧
    observe (raw s e) = (policy.reply (mask s) e).observe ∧
    (raw s e).after (bare s) = bare (dest s e) ∧
    dest s e ∈ states ∧ mask (dest s e) = policy.step (mask s) e := by
  simp only [states,events,List.mem_cons,List.not_mem_nil,or_false] at hs he
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases he with rfl | rfl | rfl | rfl <;>
    exact ⟨rfl,rfl,rfl,by decide +kernel,rfl⟩

theorem traces (m : Program) (same : m.routes = typedProgram.routes)
    (s : String) (h z : Word) (hs : s ∈ states)
    (rel : mask s = policy.process.state h) (good : Good events z) :
    (run m (bare s) z).map (List.map observe) = .ok (Realize.expected demand h z) := by
  induction z generalizing s h with
  | nil => rfl
  | cons e z ih =>
    obtain ⟨d,a,b,c,k⟩ := cells s e hs (good e (by simp))
    have step : decideStep m (bare s) (bare e) = .ok (raw s e) := by
      unfold decideStep Program.route at d ⊢
      rw [same]
      exact d
    have link : mask (dest s e) = policy.process.state (h ++ [e]) := by
      rw [policy.process.next,k,rel]
      rfl
    have rest := ih _ _ c link (fun e he => good e (by simp [he]))
    have head : observe (raw s e) = (demand h e).observe := by
      rw [a,rel]
      rfl
    cases t : run m (bare (dest s e)) z with
    | error err => simp [t,Except.map] at rest
    | ok ds =>
      simp [t,Except.map] at rest
      simp [run,step,b,t,Realize.expected,head,Bind.bind,Except.bind,Pure.pure,Except.pure,
        Except.map,rest]

def witness := Obstruction.Evidence.crowded
  [["Desk.Revise"],["Desk.Manager"],["Desk.Finance"],
   ["Desk.Manager","Desk.Finance"],["Desk.Manager","Desk.Finance","Desk.Issue"]]
  [["Desk.Manager"],["Desk.Finance"],["Desk.Issue"]]

theorem minimum : Uses events demand 6 ∧ ¬ ∃ m, m ≤ 5 ∧ Uses events demand m := by
  have lower : ¬ ∃ m, m ≤ 5 ∧ Uses events demand m :=
    (Obstruction.finite_refutation (by decide : events.Nodup)).mp ⟨witness,by decide +kernel⟩
  obtain ⟨n,bound,ok⟩ := six
  have neq : ¬ n ≤ 5 := fun le => lower ⟨_,le,ok⟩
  have eq : n = 6 := by omega
  exact ⟨eq ▸ ok,lower⟩

private def snapshot (m : Program) := (Source.core m,generateVCs m,m.states,m.events,m.routes)

theorem result :
    inputLines.map (String.intercalate "\n") = [sourceText] ∧
    Parser.DerivedFiles inputLines parsed ∧
    ∃ m, Source.exampleProgram parsed = .ok m ∧ Correct m ∧
      m.states = states.map (·,[]) ∧ m.events = events.map (·,[]) ∧
      (∀ z, Good events z →
        (run m (bare "fresh") z).map (List.map observe) =
          .ok (Realize.expected demand [] z)) ∧
      ¬ ∃ n, n ≤ 5 ∧ Uses events demand n := by
  refine ⟨by decide +kernel,sourceDerived,?_⟩
  have facts : (Source.exampleProgram parsed).toOption.map snapshot =
    some (Source.core typedProgram, generateVCs typedProgram,
      states.map (·,[]), events.map (·,[]), typedProgram.routes) := by decide +kernel
  cases h : Source.exampleProgram parsed with
  | error => simp [h,Except.toOption] at facts
  | ok m =>
    simp [h,Except.toOption,snapshot] at facts
    obtain ⟨_,eq,ss,es,rs⟩ := facts
    refine ⟨m,rfl,verification_sound _ ?_,ss,es,fun z hz =>
      traces m rs "fresh" [] z (by decide) rfl hz,minimum.2⟩
    rw [eq]
    exact (AllSatisfied.append.mp evidence).1

#print axioms minimum
#print axioms result
end Invoice
