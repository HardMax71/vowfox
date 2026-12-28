import Fox.Application.Delivery
import Fox.Certificate.Source
import Fox.Extension.JournalProof
import Lean.Elab.Command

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

namespace Fox

/-- Compare the typed library with the rules actually consumed by decideStep. -/
def routeData (m : Program) (s e : String) : Option (Expr × List Rule × Bool) :=
  (m.route s e).toOption.map (fun r => (r.domain,r.rules,r.reversible))

def routeView (m : Program) (s e : Record) : Prop × List (Arm Answer) × Bool :=
  let env := s.assignment "state" ++ e.assignment "event"
  match routeData m s.tag e.tag with
  | none => (False,[],false)
  | some (dom,bs,rev) => (dom.Holds env,bs.map (Rule.denote env),rev)

def encodeArm (f : A → Answer) (b : Arm A) : Arm Answer := ⟨b.enabled,f b.answer⟩

theorem encoded_execution {m : Program} {s e : Record} {admitted : Prop}
    {bs : List (Arm A)} {f : A → Answer} {rev : Bool}
    (correct : Correct m)
    (view : routeView m s e = (admitted,bs.map (encodeArm f),rev)) (a : Answer) :
    decideStep m s e = .ok a ↔ admitted ∧ ∃ d, Selected bs d ∧ f d = a := by
  rw [decideStep_correct m correct]
  have h : m.Answers s e a ↔ (routeView m s e).1 ∧ Selected (routeView m s e).2.1 a := by
    cases found : m.route s.tag e.tag <;>
      simp [Program.Answers,routeView,routeData,found,Except.toOption,Route.rules,
        Core.compilation_preserves_semantics]
  rw [h,view]
  simp only [Selected,List.mem_map]
  constructor
  · rintro ⟨adm,b,⟨c,mem,rfl⟩,en,eq⟩
    exact ⟨adm,c.answer,⟨c,mem,en,rfl⟩,eq⟩
  · rintro ⟨adm,d,⟨b,mem,en,rfl⟩,eq⟩
    exact ⟨adm,encodeArm f b,⟨b,mem,rfl⟩,en,eq⟩

end Fox

-- A certificate is self-contained with respect to the input files. Rechecking
-- it elaborates the quoted source again, independently of the emitted rules.
open Lean Elab Command in
elab "fox_source " raw:str libs:str* " using " bits:str : command => do
  let snapshot : Fox.Snapshot := ⟨raw.getString, libs.toList.map (·.getString)⟩
  let result := do
    let cmds ← Fox.Source.declarations snapshot
    return (← Fox.Source.inputDeclarations (snapshot.source :: snapshot.libraries)) ++ cmds ++ (← Fox.Source.evidenceInputs snapshot bits.getString)
  let cmds ← match result with
    | .error msg => throwError "{msg}"
    | .ok cmds => pure cmds
  for cmd in cmds do
    match Lean.Parser.runParserCategory (← getEnv) `command cmd with
    | .error msg => throwError "{msg}"
    | .ok cmd => elabCommand cmd
