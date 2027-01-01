import Fox.Migration.Accelerate

/- Two consecutive irreversible translations followed by an observable
   difference. The second body starts at the symbolic end of the first.
   Validate both intervals against the same assignment before replay. -/
namespace Fox.Migration.RunPair
open Fox.History Expr Iteration Accelerate

def second := var "loop_next_count"

structure Job where
  a : Span
  b : Span
  trial : Paths.Trial

-- Replace the later slot first so the first replacement cannot change
-- the position of the second payload.
def expandBoth (w : Distinguish.Word) (slot k h : Nat) :=
  (expand w (slot+1) h).bind fun u => expand u slot k

theorem expanded_length {w slot k h xs} (ok : expandBoth w slot k h = some xs) :
    xs.length + 2 = w.length + k + h ∧ xs.length ≤ maxCalls := by
  obtain ⟨u,later,earlier⟩ := Option.bind_eq_some_iff.mp ok
  have ⟨a,_⟩ := Accelerate.expanded_length later
  have ⟨b,lim⟩ := Accelerate.expanded_length earlier
  have pos : slot+1 < w.length := by
    unfold expand at later
    cases e : w[slot+1]? with
    | none => simp [e] at later
    | some _ => exact (List.getElem?_eq_some_iff.mp e).1
  omega

def Job.checked (j : Job) (ρ : Assignment) (k h : Nat) : Bool :=
  j.b.slot == j.a.slot+1 && 2 ≤ k && k ≤ j.a.limit && 2 ≤ h && h ≤ j.b.limit &&
    k+h ≤ maxCalls && (firstBad j.a.body ρ k).isNone && (firstBad j.b.body ρ h).isNone

theorem intervals {j : Job} {ρ k h} (ok : j.checked ρ k h = true) :
    (∀ i < k, valid j.a.body ρ i = true) ∧ (∀ i < h, valid j.b.body ρ i = true) := by
  simp only [Job.checked, Bool.and_eq_true, Option.isNone_iff_eq_none] at ok
  exact ⟨(checked_iff ..).mp ok.1.2, (checked_iff ..).mp ok.2⟩

def jobs (m n : Program) (c : Preimage.Change) (first : Span) (p : Paths.Node)
    (steps limit : Nat) : Array Job := Id.run do
  let mut out := #[]
  if limit == 0 || first.motion.isNone || p.events.length+2 > steps then return out
  for (b,q) in seeds m n c p steps 8 second do
    if b.motion.isNone || b.motion == first.motion then continue
    -- A terminal wake can expose different work even when both rules
    -- commit. Reserve room for it before the ordinary guard cross-product.
    let trials := Paths.expand m n c q 32
    let (wake,others) := trials.toList.partition fun t =>
      t.events.getLast?.any (·.2 == "after")
    for t in wake ++ others.filter (·.direct) do
      if t.next.isSome then continue
      -- Both translations keep the same clock, including the gap at
      -- the rate change. The first limit bounds the combined count.
      let cap := min first.limit (maxCalls+2-t.events.length)
      let formula := conj t.formula (op (.cmp .le) (op .add count second) (num cap))
      if nodes formula > expressionLimit then continue
      out := out.push ⟨first,b,{t with formula}⟩
      if out.size ≥ limit then return out
  return out

end Fox.Migration.RunPair
