import Imported
import Branch
import Controller

/- View the compiled invoice decisions through one public request for the
   next action. The requester chooses the action. An outstanding signature
   can come from either authorized role, hidden from this observer.
   This projection neither authenticates the signer nor schedules work. -/
namespace Menu
open Fox Tables Generated Imported
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
set_option synthInstance.maxSize 4096
local instance : BEq Record := instBEqOfDecidableEq

inductive Action where
  | approve | revise | issue | closed
  deriving DecidableEq

inductive Phase where
  | zero | one | both | issued
  deriving DecidableEq

/-- Only commits with the stated work list implement the action.
    No action is taken merely by computing the available alternatives. -/
def commit (p : Program) (x : Record) (event : String) (work : List Record) : List Record :=
  match decideStep p x (bare event) with
  | .ok (.commit y ws) => if ws = work then [y] else []
  | _ => []

def targets (p : Program) (x : Record) : Action → List Record
  | .approve => commit p x "Desk.Manager" [] ++ commit p x "Desk.Finance" []
  | .revise => commit p x "Desk.Revise" []
  | .issue => commit p x "Desk.Issue" [bare "Ledger.Invoice"]
  | .closed => if x = bare "Issued" then [x] else []

def step (p : Program) : Branch.Step Record Action := fun x a y => y ∈ targets p x a
def start (u : Intake) (x : Record) := x = bare (entry u)
def fixed (a : Action) := a = .closed

/-- A public table specified without the role-specific routes. -/
def offers : Phase → List Action
  | .zero | .one => [.approve, .revise]
  | .both => [.revise, .issue]
  | .issued => [.closed]

def advance : Phase → Action → Phase
  | .zero, .approve => .one
  | .one, .approve => .both
  | _, .revise => .zero
  | _, .issue => .issued
  | s, _ => s

def table : Branch.Machine Intake Phase Action where
  enter := fun | .draft => .zero | .endorsed => .one
  offers := fun s a => a ∈ offers s
  advance := advance

def rows : Phase → List Record
  | .zero => [bare "Ready"]
  | .one => [bare "ManagerOnly", bare "FinanceOnly"]
  | .both => [bare "Both"]
  | .issued => [bare "Issued"]

def rel (x : Record) (s : Phase) := x ∈ rows s

/-- Check each offer and every destination, including both possible signers. -/
theorem cells :
    ∀ s ∈ [Phase.zero, .one, .both, .issued], ∀ x ∈ rows s,
      ∀ a ∈ [Action.approve, .revise, .issue, .closed],
        (targets typedProgram x a ≠ [] ↔ a ∈ offers s) ∧
        ∀ y ∈ targets typedProgram x a, y ∈ rows (advance s a) := by
  decide +kernel

theorem exact_menu : Branch.Match (step typedProgram) start table rel fixed := by
  constructor
  · intro u x h
    rw [show x = _ from h]
    cases u <;> unfold rel <;> decide
  · intro x s h a
    have facts := cells s (by cases s <;> decide) x h a (by cases a <;> decide)
    exact Iff.trans
      ⟨fun ⟨_,mem⟩ => List.ne_nil_of_mem mem, List.exists_mem_of_ne_nil _⟩ facts.1
  · intro x s h a y t
    exact (cells s (by cases s <;> decide) x h a (by cases a <;> decide)).2 y t
  · intro s a _ h
    change a = .closed at h
    rw [h]
    cases s <;> rfl

theorem fork :
    targets typedProgram (bare "Ready") .approve =
      [bare "ManagerOnly", bare "FinanceOnly"] := by decide +kernel

/-- Remove only the right to issue. All retained choices remain legal. -/
def missing : Branch.Machine Intake Phase Action :=
  { table with offers := fun s a => table.offers s a ∧ a ≠ .issue }

theorem lost :
    Branch.future (step typedProgram) (bare (entry .draft)) [.approve,.approve,.issue] ∧
    ¬ missing.language (missing.enter .draft) [.approve,.approve,.issue] := by
  refine ⟨?_,?_⟩
  · rw [exact_menu.language (exact_menu.entry .draft _ rfl)]
    simp [Branch.Machine.language, table, offers, advance]
  · simp [Branch.Machine.language, missing, table, offers, advance]

theorem incomplete : ¬ ∃ r, Branch.Match (step typedProgram) start missing r fixed := by
  rintro ⟨r,h⟩
  exact lost.2 ((congrFun (h.language (h.entry .draft _ rfl)) _).mp lost.1)

theorem retained :
    (∀ s, ∃ a, missing.offers s a) ∧
    ∀ x s, rel x s → ∀ a, missing.offers s a →
      Branch.enabled (step typedProgram) x a ∧
      ∀ y, step typedProgram x a y → rel y (missing.advance s a) := by
  constructor
  · intro s
    cases s
    · exact ⟨.revise,by simp [missing,table,offers]⟩
    · exact ⟨.revise,by simp [missing,table,offers]⟩
    · exact ⟨.revise,by simp [missing,table,offers]⟩
    · exact ⟨.closed,by simp [missing,table,offers]⟩
  · intro x s h a keep
    exact ⟨(exact_menu.menu _ _ h a).mpr keep.1,exact_menu.next _ _ h a⟩

/-- Selection alone admits a one-state policy, with no progress guarantee. -/
def reviseOnly : Control.Policy Intake Unit Unit Action :=
  ⟨fun _ => (),fun _ _ => .revise,fun _ _ => ()⟩

def safe (p : Program) := Control.Safe (fun x z => step p x z.2)
  start reviseOnly (fun z => fixed z.2)

theorem revising : safe typedProgram := by
  intro x s visit e
  have inv : ∃ t, rel x t ∧ missing.offers t .revise := by
    induction visit with
    | start h =>
      rename_i u x
      exact ⟨_,exact_menu.entry u x h,by cases u <;> simp [missing,table,offers]⟩
    | step _ move ih =>
      obtain ⟨t,h,keep⟩ := ih
      exact ⟨_,(retained.2 _ _ h _ keep).2 _ move,
        by cases t <;> simp [missing,table,advance,offers]⟩
  obtain ⟨t,h,keep⟩ := inv
  exact ⟨(retained.2 _ _ h _ keep).1,fun _ => rfl⟩

/-- Pass from the checked source to the same concrete menu by equality
    of dispatch routes. The closed reply is a read of the issued row. -/
theorem result :
    inputLines.map (String.intercalate "\n") = [Invoice.sourceText] ∧
    Parser.DerivedFiles inputLines parsed ∧
    ∃ p, Source.exampleProgram parsed = .ok p ∧ Correct p ∧
      Branch.Match (step p) start table rel fixed ∧
      targets p (bare "Ready") .approve = [bare "ManagerOnly", bare "FinanceOnly"] ∧
      (¬ ∃ r, Branch.Match (step p) start missing r fixed) ∧ safe p := by
  obtain ⟨text,derived,p,source,ok,_⟩ := Invoice.result
  have routes : (Source.exampleProgram parsed).toOption.map Program.routes =
      some typedProgram.routes := by decide +kernel
  rw [source] at routes
  have eq := Option.some.inj routes
  have same : targets p = targets typedProgram := by
    funext x a
    cases a <;> simp only [targets,commit,decideStep,Program.route,eq]
  have steps : step p = step typedProgram := by unfold step; rw [same]
  refine ⟨text,derived,p,source,ok,?_⟩
  unfold safe
  rw [steps,same]
  exact ⟨exact_menu,fork,incomplete,revising⟩

#print axioms exact_menu
#print axioms lost
#print axioms retained
#print axioms result
end Menu
