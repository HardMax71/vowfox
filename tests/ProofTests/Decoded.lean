import Fox.CLI.LiveFrames.Proof

open Fox Fox.Migration Fox.Equivalence

#print axioms CLI.LiveReview.batch_decoded
#print axioms CLI.LiveLayout.read_valid
#print axioms Decoded.represented
#print axioms Decoded.Method.sound
#print axioms CLI.LiveLayout.converted
#print axioms CLI.LiveLayout.Converted.origin
#print axioms CLI.LiveLayout.replacement_exact

-- Count and revision alone cannot distinguish the two proposals.
private def a : String × Reissue.Snapshot := ("A",⟨5,.str "first"⟩)
private def b : String × Reissue.Snapshot := ("B",⟨5,.str "second"⟩)
private def correct (raw : Lean.Json) :=
  match CLI.LiveLayout.replacement raw with
  | .ok (2,[("A",⟨5,.str "first"⟩),("B",⟨5,.str "second"⟩)]) => true
  | _ => false

#guard correct (CLI.LiveReview.replacementRows 2 [a,b])
#guard !correct (CLI.LiveReview.replacementRows 2 [b,a])
#guard !correct (CLI.LiveReview.replacementRows 2 [a])
#guard !correct (CLI.LiveReview.replacementRows 2 [a,a])
#guard !correct (CLI.LiveReview.replacementRows 2 [("A",b.2),("B",a.2)])
#guard !correct (CLI.LiveReview.replacementRows 3 [a,b])

private def fields : Fields := [("used","Units"),("limit","Units")]
private def budget : Program :=
  { name := "Budget", types := [("Units",.number 0 4)]
    states := [("fresh",[]),("Draft",fields)]
    invs := [("Draft",[("Cap",.op (.cmp .le) (.var "state_used") (.var "state_limit"))])] }

private def draft (n : Int) (limit := 4) : Record :=
  ⟨"Draft",[("used",.num n),("limit",.num limit)]⟩

private def history (last : Record) : Ordinary.State := ⟨draft 3,[draft 1,last]⟩
private def valid (r : Record) := Decoded.accepts budget (history r)

#guard valid (draft 0)
#guard valid ⟨"fresh",[]⟩
#guard !valid (draft 2 1)
#guard !valid (draft 1 5)
#guard !valid ⟨"Unknown",[]⟩
#guard !valid ⟨"Draft",[("limit",.num 4)]⟩
#guard !valid ⟨"Draft",[("limit",.num 4),("used",.num 0)]⟩
#guard !valid ⟨"Draft",[("used",.num 0),("used",.num 0)]⟩
#guard !valid ⟨"Draft",[("used",.var "absent"),("limit",.num 4)]⟩

private def copy := Coordinates.source "Draft" fields
private def zero : Expr := .op (.cmp .eq) (.var "state_used") (.num 0)
private def positive : Expr := .op (.cmp .gt) (.var "state_used") (.num 0)
private def rule (g : Expr) (out := copy) : Conversion.Rule := ⟨"Draft",g,out⟩
private def rows : Representation.Rows := [("fresh",⟨"fresh",[]⟩),("Draft",copy)]

-- The identity map is reversible, even when it contradicts the supplied
-- conversion. Only the deepest record distinguishes these four plans.
private def matchesHistory (rs : Guarded.Rules) (s : Ordinary.State) : Bool :=
  if ok : Representation.exact budget budget rows then
    (Decoded.Method.template (m := budget) (n := budget) (rs := rs) rows ok).acceptsRoot s
  else false

#guard matchesHistory [rule positive,rule zero] (history (draft 0))
#guard matchesHistory [rule positive] (history (draft 1))
#guard !matchesHistory [rule positive] (history (draft 0))
#guard !matchesHistory [rule .yes,rule zero] (history (draft 0))
#guard !matchesHistory [rule positive,rule zero (draft 1)] (history (draft 0))

-- Empty tables fall back to identity on misses. The theorem still needs
-- membership of each stacked value in the verified finite domain.
private def finite (s : Ordinary.State) : Bool :=
  (Decoded.Method.finite (m := budget) (n := budget) (rs := [])
    [draft 3,draft 1] [] (by decide)).acceptsRoot s

#guard finite (history (draft 1))
#guard !finite (history (draft 0))

def main : IO Unit := do
  IO.println "Checked representation, selection and domain membership through the last undo."
