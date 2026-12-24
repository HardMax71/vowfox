import Fox.Certificate.Source
import Fox.Extension.JournalProof

namespace Fox.Plan

/-- The extension semantics of the program reconstructed from a certificate's
    parse trees. Every declaration in its resolved plan is covered. -/
def Verified (ts : List Node) : Prop :=
  ∃ unit libs resolved m p, ts = unit :: libs ∧ resolveTrees unit libs = .ok resolved ∧
    compile resolved.1 = .ok m ∧ plan m = .ok p ∧ Correct m p

theorem bound_sound {ts c h qs} (bound : (Source.bindTrees ts).toOption = some (c,h,qs))
    (claims : AllSatisfied qs) : Verified ts := by
  cases ts with
  | nil => cases bound
  | cons unit libs =>
    simp only [Source.bindTrees,Bind.bind,Except.bind,Pure.pure,Except.pure] at bound
    cases resolved : resolveTrees unit libs with
    | error => simp [resolved,Except.toOption] at bound
    | ok decls =>
      cases compiled : compile decls.1 with
      | error => simp [resolved,compiled,Except.toOption] at bound
      | ok m =>
        cases built : plan m with
        | error => simp [resolved,compiled,built,Except.toOption] at bound
        | ok p =>
          cases history : historyPolicy m p.exchanges with
          | error => simp [resolved,compiled,built,history,Except.toOption] at bound
          | ok policy =>
            simp [resolved,compiled,built,history,Except.toOption] at bound
            refine ⟨unit,libs,decls,m,p,rfl,resolved,compiled,built,(correct_iff built).mp ?_⟩
            rw [bound.2.2]
            exact claims

private theorem Correct.same_core {m n p} (valid : Correct m p)
    (same : Source.core m = Source.core n) : Correct n p := by
  cases m
  cases n
  simp only [Source.core,Prod.mk.injEq] at same
  rcases same with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact valid

/-- Recover the checked plan alongside the annotated source program, then use
    the same obligations on the certificate model with annotations erased. -/
theorem Verified.on_model {ts m h qs} (verified : Verified ts)
    (bound : (Source.bindTrees ts).toOption = some (Source.core m,h,qs)) :
    ∃ src p, Source.core src = Source.core m ∧ plan src = .ok p ∧
      p.extra.toList = qs ∧ Correct m p := by
  rcases verified with ⟨unit,libs,decls,src,p,rfl,resolved,compiled,built,valid⟩
  cases history : historyPolicy src p.exchanges with
  | error =>
    simp [Source.bindTrees,Bind.bind,Except.bind,resolved,compiled,built,history,Except.toOption] at bound
  | ok policy =>
    simp [Source.bindTrees,Bind.bind,Except.bind,Pure.pure,Except.pure,
      resolved,compiled,built,history,Except.toOption] at bound
    exact ⟨src,p,bound.1,built,bound.2.2,valid.same_core bound.1⟩

end Fox.Plan
