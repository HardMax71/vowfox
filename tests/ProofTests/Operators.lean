import Fox.Application
import Fox.Decision.Scalar

open Fox Fox.Core

example (c : Comparison) : Comparison.read c.symbol = .ok c := by cases c <;> rfl
example (c : Comparison) : c.requiresOrder = false ↔ c = .eq ∨ c = .ne := by
  cases c <;> decide
#guard ["=", "≠", "≤", "≥", "==="].all fun s => (Comparison.read s).toOption.isNone

-- A bad binding must not hide an earlier nominal error.
private def inputs (x y : String) (op : String) :=
  predicate { types := [("Cost",.number 0 42), ("Count",.number 0 42), ("Job",.key)] }
    [("x",.truth true,x), ("y",.var "y",y)]
    (Scalar.binary (Scalar.atom 7 "x") op (Scalar.atom 7 "y")) >>= Guard.read

#guard match inputs "Cost" "Count" "==" with
  | .error "line 7: type mismatch Cost and Count" => true
  | _ => false
#guard match inputs "Job" "Job" "<" with
  | .error "line 7: ordered key" => true
  | _ => false

-- The generated range proof must see the arithmetic behind round_down.
-- Separate contracts check the two sides of the conditional independently.
private def billing := "module Billing.Branch
key Job
type Count = Int[0..100]
source S = Begin(n: Count) | Next(k: Count)

process Billing by Job {
  state Active(n: Count) | Done(n: Count)
  start S.Begin(n) -> Active(n)
  in Active(n) {
    on S.Next(k) {
      when k <= n -> Done(n = (if k == n then round_down(n * 2 / 3) else n - k))
      else -> reject Over
    }
  }
  otherwise reject Bad
}

contracts complete otherwise reject Bad
contract Created {
  in fresh on S.Begin
  must commit Active(n = event.n) requests exactly []
}
contract Match {
  in Active on S.Next when event.k == state.n
  must commit Done(n = round_down(state.n * 2 / 3)) requests exactly []
}
contract Left {
  in Active on S.Next when event.k < state.n
  must commit Done(n = state.n - event.k) requests exactly []
}
contract Refusal {
  in Active on S.Next when event.k > state.n must reject Over
}"

def main : IO Unit := IO.FS.withTempDir fun dir => do
  discard <| Application.write dir billing
