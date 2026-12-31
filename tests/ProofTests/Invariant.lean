import Fox.Migration.Review

open Fox Fox.Equivalence

private def load (name : String) : IO Program := do
  let src ← IO.FS.readFile s!"scientific-guide/uncertainty/quotes/{name}.fox"
  IO.ofExcept (Parser.parse src >>= compile)

private def active (q r c : Int) : Record :=
  ⟨"Active",[("quoted",.num q),("revised",.num r),("ceiling",.num c)]⟩

private def event (name : String) : Nat × Ordinary.Event := (0,.event {tag := name})

def main : IO Unit := do
  let a ← load "quote"
  let b ← load "revision"
  unless !Symbolic.check a b && (Invariant.prove a b Ordinary.start).isSome do
    throw <| IO.userError "the equalities hold from fresh, not on all records"
  let guessed := [Invariant.Pair.mk "Active" "quoted" "revised"]
  if Invariant.check (Invariant.claims guessed) a then
    throw <| IO.userError "UseLimit breaks the proposed invariant"
  if (Invariant.prove a b ⟨active 1 1 1,[active 1 1 2]⟩).isSome then
    throw <| IO.userError "unestablished equality on the stack"
  let finish := event "Desk.Finish"
  let change := event "Desk.UseLimit"
  for q in [1,2,10000] do
    for r in [1,2,10000] do
      for c in [1,2,10000] do
        let s : Ordinary.State := ⟨active q r c,[]⟩
        let evaluate := fun p => run (Ordinary.call (Prepared.machine p)) s
        let same := fun xs => decide (evaluate a xs = evaluate b xs) && (evaluate a xs).isSome
        let accepted := (Invariant.prove a b s).isSome
        unless accepted == (q == r && r == c) && accepted == (same [finish] && same [change,finish]) do
          throw <| IO.userError s!"unexpected comparison at {q}, {r}, {c}"
