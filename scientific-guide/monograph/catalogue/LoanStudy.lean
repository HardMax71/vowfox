import Study_Loans

/- The mathematical ledger counts all completed loans, with no bound.
   The Vowfox record stores only what the threshold at two requires. -/
namespace LoanStudy
open Fox Generated
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

inductive Ledger
  | fresh
  | available (n : Nat)
  | out (n : Nat)

inductive Request | register | borrow | giveBack
open Ledger Request

def row : Ledger → Record
  | fresh => ⟨"fresh", []⟩
  | available n => ⟨"Available", [("n", .num (Int.ofNat (min n 2)))]⟩
  | out n => ⟨"Out", [("n", .num (Int.ofNat (min n 2)))]⟩

def port : Request → Record
  | register => ⟨"Desk.Register", []⟩
  | borrow => ⟨"Desk.Borrow", []⟩
  | giveBack => ⟨"Desk.Return", []⟩

def turn : Ledger → Request → Option (String × Ledger)
  | fresh, register => some ("Listed", available 0)
  | available n, borrow => some ("Lent", out n)
  | out n, giveBack => some ("Received", available (n + 1))
  | _, _ => none

def answer (s : Ledger) (e : Request) : Answer :=
  match turn s e with
  | none => .reject "Unavailable"
  | some (name, t) => .commit (row t) [⟨"Work." ++ name, []⟩]

def next (s : Ledger) (e : Request) :=
  match turn s e with
  | none => s
  | some (_, t) => t

theorem single (s : Ledger) (e : Request) :
    decideStep typedProgram (row s) (port e) = .ok (answer s e) := by
  cases s with
  | fresh => cases e <;> rfl
  | available n | out n =>
    rcases n with _ | _ | n
    · cases e <;> rfl
    · cases e <;> rfl
    · have h : min (n + 2) 2 = 2 := by omega
      have j : min (n + 2 + 1) 2 = 2 := by omega
      cases e <;> simp only [answer, turn, row, h, j] <;> rfl

def run (p : Program) (q : Record) : List Request → Check (List Answer × Record)
  | [] => .ok ([], q)
  | e :: es => do
    let a ← decideStep p q (port e)
    let rest ← run p (a.after q) es
    return (a :: rest.1, rest.2)

def log (s : Ledger) : List Request → List Answer
  | [] => []
  | e :: es => answer s e :: log (next s e) es

def finalState (s : Ledger) : List Request → Ledger
  | [] => s
  | e :: es => finalState (next s e) es

theorem words (p : Program) (routes : p.routes = typedProgram.routes)
    (s : Ledger) (es : List Request) :
    run p (row s) es = .ok (log s es, row (finalState s es)) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    have eq : decideStep p (row s) (port e) = .ok (answer s e) := by
      unfold decideStep Program.route
      rw [routes]
      exact single s e
    have post : (answer s e).after (row s) = row (next s e) := by
      unfold answer next
      cases turn s e <;> rfl
    rw [run, eq]
    simp only [Except.bind, Bind.bind, post, ih, log, finalState, Pure.pure, Except.pure]

def sourceText := include_str "loans.fox"

theorem result :
    inputLines.map (String.intercalate "\n") = [sourceText] ∧
    Parser.DerivedFiles inputLines parsed ∧
    ∃ p, Source.exampleProgram parsed = .ok p ∧ Correct p ∧
      ∀ s es, run p (row s) es = .ok (log s es, row (finalState s es)) := by
  refine ⟨by decide +kernel,sourceDerived,?_⟩
  have facts : (Source.exampleProgram parsed).toOption.map
      (fun p => (p.routes,generateVCs p)) = some (typedProgram.routes,generateVCs typedProgram) := by
    decide +kernel
  cases compile : Source.exampleProgram parsed with
  | error msg => simp [compile,Except.toOption] at facts
  | ok p =>
    simp only [compile,Except.toOption,Option.map,Option.some.injEq,Prod.mk.injEq] at facts
    refine ⟨p,rfl,verification_sound _ ?_,words p facts.1⟩
    rw [facts.2]
    exact (AllSatisfied.append.mp evidence).1

#print axioms single
#print axioms result
end LoanStudy
