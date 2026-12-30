import Fox.Inquiry.Questions

-- Export every 4-candidate, 3-question binary panel for an independent
-- check against tree feasibility by iterative deepening.
def main : IO Unit := do
  for i in [:4096] do
    let hs := List.range 4
    let columns := (Array.range 3).map fun j =>
      (Array.range 4).map fun h => (i / 2^(4*j+h)) % 2
    let result := (Fox.Inquiry.plan columns hs)[hs]!
    IO.println s!"{i} {result.depth} {result.question.getD 3}"
