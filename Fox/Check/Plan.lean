import Fox.History.Paths
import Fox.Extension.Journal
import Fox.Decision.Resolve

namespace Fox

structure Plan where
  duties : List Duty
  journal : Option Journal.Spec
  exchanges : List Exchange
  extra : Array Query

def plan (m : Program) : Check Plan := do
  let duties ← Duty.collect m
  let journal ← Journal.resolve m duties
  let xs ← (m.annotations.filter (·.kind == "exchange")).mapM (exchange m)
  let extra := exchangeChecks m xs ++ Duty.obligations m duties ++
    ((journal.map (Journal.obligations m)).getD #[])
  return ⟨duties,journal,xs,extra⟩

def Plan.traces (p : Plan) (m : Program) : Check (Nat × Nat) := do
  let examples := m.annotations.filter (·.kind == "example")
  for n in examples do replay m n
  let histories := m.annotations.filter (·.kind == "history")
  if let some j := p.journal then
    for h in histories do discard <| Journal.replay m j h
  return (examples.length,histories.length)

namespace Plan

def Correct (m : Program) (p : Plan) : Prop :=
  (∀ x ∈ p.exchanges, Extension.Ensures m x.Satisfied) ∧
  (∀ d ∈ p.duties, Extension.Ensures m (Duty.Satisfied m d)) ∧
  (∀ j ∈ p.journal, Journal.Safe m j)

-- Successful planning pins the checks to precisely the declarations in p.
theorem correct_iff {m p} (built : plan m = .ok p) :
    AllSatisfied p.extra.toList ↔ Correct m p := by
  unfold plan at built
  cases duties : Duty.collect m with
  | error => simp [duties,Bind.bind,Except.bind] at built
  | ok ds =>
    cases journal : Journal.resolve m ds with
    | error => simp [duties,journal,Bind.bind,Except.bind] at built
    | ok j =>
      cases exchanges : (m.annotations.filter (·.kind == "exchange")).mapM (exchange m) with
      | error => simp [duties,journal,exchanges,Bind.bind,Except.bind] at built
      | ok xs =>
        simp only [duties,journal,exchanges,Bind.bind,Except.bind,Pure.pure,Except.pure,
          Except.ok.injEq] at built
        subst p
        cases j <;> simp [Correct,AllSatisfied.append,exchange_iff,Duty.obligations_iff,
          Journal.obligations_iff]

-- Combine the core uniqueness theorem with the plan for executable decisions.
theorem Correct.execution {m p} (valid : Correct m p) (ok : Fox.Correct m)
    {s e : Record} {a : Answer} (returned : decideStep m s e = .ok a) :
    ∃ r, m.route s.tag e.tag = .ok r ∧
      (∀ x ∈ p.exchanges, x.Satisfied r (s.assignment "state" ++ e.assignment "event") a) ∧
      (∀ d ∈ p.duties, d.Satisfied m r (s.assignment "state" ++ e.assignment "event") a) := by
  obtain ⟨r,found,dom,answer⟩ := (decideStep_correct m ok s e a).mp returned
  exact ⟨r, found, fun x mem => valid.1 x mem r (route_mem found) _ dom a answer,
    fun d mem => valid.2.1 d mem r (route_mem found) _ dom a answer⟩

end Plan
end Fox
