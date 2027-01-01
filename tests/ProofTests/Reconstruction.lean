import TestSupport.Proof

open Fox TestSupport

-- Keep every successful query from the original, but change the normalized
-- handler independently. The proof of Local must fail on the actual model.
private def disagree : IO Unit := do
  let original ← read "refund"
  let r ← analyze original
  let edited := original.replace "when amount < limit"
    "when amount < limit or amount == 37001"
  let bad ← IO.ofExcept (Parser.parse edited >>= compile)
  let source := Proof.generate r.snapshot bad r.findings
  IO.FS.withTempDir fun dir => do
    let path := dir / "WrongModel.lean"
    IO.FS.writeFile path source
    fails "omega could not prove" (kernelCheck path)
  IO.println "Lean rejected the altered handler despite intact solver evidence"

-- Losing the annotation can silently disable undo while every local VC
-- stays true. Exercise the concrete program reconstructed in the proof.
private def undoProofCheck := "
namespace Generated
open Fox
example : typedProgram.runtime.canUndo = true := by rfl
example : (let draft := fun n => Record.mk \"Draft\" [(\"limit\",.num 50),(\"used\",.num n)]
           let base : Conformance.Book := {frame := ⟨{tag := \"fresh\"},[]⟩}
           let cmds : List (Runtime.Command Record) := [
             ⟨\"1\",0,.event ⟨\"Owner.Open\",[(\"limit\",.num 50)]⟩⟩,
             ⟨\"2\",1,.event ⟨\"Owner.Reserve\",[(\"units\",.num 20)]⟩⟩,
             ⟨\"3\",2,.undo⟩]
           match Conformance.execute typedProgram.runtime base cmds with
           | .error _ => false
           | .ok (batches,b) =>
             batches == [[.commit (draft 0) []],[.commit (draft 20) []],[.commit (draft 0) []]] &&
             b.frame.current == draft 0 && b.frame.stack.isEmpty && b.outbox.isEmpty &&
             b.processed.length == 3) = true := by decide +kernel
end Generated"

def main : IO Unit := do
  disagree
  let r ← analyze (← read "budget")
  IO.FS.withTempDir fun dir => do
    let path := dir / "Budget.lean"
    IO.FS.writeFile path (r.certificate ++ undoProofCheck)
    kernelCheck path
