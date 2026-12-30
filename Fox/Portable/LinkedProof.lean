import Fox.Portable.Attach

/- A permitted representative controls admission. The actual elapsed time,
   keys and fields go to the concrete batch. Only a genuine saved checkpoint
   may inherit reachability from the previous call. -/
namespace Fox.Portable.LinkedProof
open Flow Recorded Linked
open Lean (Json)

private theorem replayed {p : Linked.Policy} {size rows pop}
    (ok : Linked.replay p size rows = .ok pop) : Reached p.model size pop := by
  refine restore_preserves (P := Reached p.model size) ?_ .start ok
  intro s row t prior step
  obtain ⟨x,_,accepted⟩ := bind_ok step
  unfold accept at accepted
  split at accepted <;> try contradiction
  rename_i h
  cases accepted
  exact .step prior (admitted h).2.2.1 (admitted h).2.2.2

def Honest (m : Flow.Model) (n : Nat) (prior : Prior Scope) (pop : Population) : Prop :=
  match prior with
  | .history .. => True
  | .checkpoint .. => Reached m n pop

def Result (p : Linked.Policy) (raw reply : Json) : Prop :=
  ∃ size prior row pop x result o base,
    readAs raw "cases" = .ok size ∧ 0 < size ∧ size ∈ p.sizes ∧
    priorOf raw (scopeOf size) = .ok prior ∧
    currentRow raw ["case","afterMs","event"] = .ok row ∧
    priorPopulation p size prior = .ok pop ∧ decode p size row = .ok x ∧
    x.index < pop.size ∧ ((Host.lock p.model pop).isSome → x.delay = 0) ∧
    Host.Permitted p.model pop (representative p.model pop x) ∧
    batch p.model pop x.index (Host.advance p.model pop[x.index]! x.delay) x.event = .ok result ∧
    Linked.observe p.model pop x result = .ok o ∧ o.committed = result.isSome ∧
    (result = none → next pop result = pop ∧ o.requests = []) ∧
    (Honest p.model size prior pop → Reached p.model size (next pop result)) ∧
    Linked.render p size x o = .ok base ∧
    prior.Delivered row base o.committed (load p) (next pop result) reply

private theorem requested {m pop x result o} (ok : Linked.observe m pop x result = .ok o) :
    o.requests = work result := by
  simp only [Linked.observe,Bind.bind,Except.bind,Pure.pure,Except.pure] at ok
  repeat' first | split at ok | contradiction | cases ok
  all_goals rfl

theorem decide_sound {p raw reply} (ok : (Policy.flow p).decide raw = .ok reply) :
    Result p raw reply := by
  change Linked.call p raw = .ok reply at ok
  obtain ⟨_,_,h⟩ := bind_ok ok
  obtain ⟨n,read,h⟩ := bind_ok h
  dsimp only at h
  split at h <;> try contradiction
  rename_i valid
  obtain ⟨pos,size⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨prior,identified,h⟩ := bind_ok h
  obtain ⟨row,input,h⟩ := bind_ok h
  obtain ⟨t,step,attached⟩ := bind_ok h
  obtain ⟨pop,loaded,h⟩ := bind_ok step
  obtain ⟨x,decoded,h⟩ := bind_ok h
  dsimp only [Linked.attempt] at h
  split at h <;> try contradiction
  rename_i result submitted
  split at h <;> try contradiction
  rename_i o seen
  obtain ⟨_,eq,h⟩ := bind_ok h
  cases Except.ok.inj eq
  obtain ⟨base,rendered,done⟩ := bind_ok h
  cases Except.ok.inj done
  obtain ⟨bound,locked,permitted,actual⟩ := admitted submitted
  have commit := observes_commit seen
  refine ⟨n,prior,row,pop,x,result,o,base,read,of_decide_eq_true pos,List.contains_iff_mem.mp size,
    identified,input,loaded,decoded,bound,locked,permitted,actual,seen,commit,?_,?_,rendered,?_⟩
  · intro empty
    subst result
    exact ⟨rfl,requested seen⟩
  · intro honest
    have reachable : Reached p.model n pop := by
      cases prior with
      | history => exact replayed loaded
      | checkpoint => exact honest
    cases result with
    | none => exact reachable
    | some b => exact .step reachable permitted actual
  · refine Prior.delivered attached (fun _ _ h => load_save h) ?_
    intro owner value eq blocked
    subst prior
    cases result <;> simp_all only [Option.isSome_some, Bool.true_eq_false]
    exact loaded

end Fox.Portable.LinkedProof
