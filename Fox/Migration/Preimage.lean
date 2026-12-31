import Fox.Migration.Guarded

/- Solve for a common input to two paths. Slot i names the payload at
   step i on both sides. A difference concerns the actual forward map,
   even when several new destinations have the same inverse. -/
namespace Fox.Migration.Preimage
open Fox.History Expr

inductive Change where
  | guarded (rules : Guarded.Rules)
  | templates (rows : Coordinates.Templates)

def Change.move : Change → Record → Record
  | .guarded rs => Guarded.forward rs
  | .templates f => Coordinates.apply f

def Change.images : Change → Record → Guarded.Choices
  | .guarded rs => Guarded.choices rs
  | .templates f => fun t => [(.yes, Coordinates.convert f t)]

def matchesRecord (c : Change) (s t : Record) :=
  someOf ((c.images s).map fun (g,u) => conj g (not' (changed u t)))

-- On the legal conversion domain there is one image. Preserve the
-- exact requested work, including order and duplicates.
def agrees (c : Change) : Answer → Answer → Expr
  | .commit s ws, .commit t vs => conj (matchesRecord c s t) (sameWork ws vs)
  | .reject a, .reject b => truth (a == b)
  | _, _ => no

def Unique (c : Change) (ρ : Assignment) : Answer → Prop
  | .reject _ => True
  | .commit s _ => Guarded.results (c.images s) ρ = [c.move (s.evaluate ρ)]

theorem guarded_unique {m n rs s ρ ws} (ok : Guarded.check m n rs)
    (legal : Guarded.Admitted m (s.evaluate ρ)) :
    Unique (.guarded rs) ρ (.commit s ws) := by
  exact (Guarded.from_source rs s ρ).trans (Guarded.sound ok legal).1

theorem templates_unique (f ρ a) : Unique (.templates f) ρ a := by
  cases a with
  | reject => trivial
  | commit s ws =>
    simp [Unique,Change.images,Guarded.results,Change.move,Coordinates.convert_val,
      yes,holds,val]

theorem agrees_iff {c : Change} {ρ : Assignment} {a b : Answer} (one : Unique c ρ a) :
    (agrees c a b).Holds ρ ↔ Simulation.answer c.move (evaluateAnswer ρ a) = evaluateAnswer ρ b := by
  cases a with
  | reject => cases b <;> simp [agrees,Simulation.answer,evaluateAnswer,no]
  | commit s ws =>
    cases b with
    | reject => simp [agrees,Simulation.answer,evaluateAnswer,no]
    | commit t vs =>
      have image : (matchesRecord c s t).Holds ρ ↔ t.evaluate ρ ∈ Guarded.results (c.images s) ρ := by
        rw [matchesRecord,someOf_holds,Guarded.results,List.mem_map]
        constructor
        · rintro ⟨_,mem,ok⟩
          obtain ⟨⟨g,u⟩,h,rfl⟩ := List.mem_map.mp mem
          obtain ⟨en,eq⟩ := (conj_holds ..).mp ok
          rw [not_holds,changed_iff] at eq
          exact ⟨(g,u),List.mem_filter.mpr ⟨h,beq_iff_eq.mpr en⟩,Classical.byContradiction eq⟩
        · rintro ⟨⟨g,u⟩,mem,eq⟩
          obtain ⟨h,en⟩ := List.mem_filter.mp mem
          refine ⟨_,List.mem_map_of_mem h,(conj_holds ..).mpr ⟨beq_iff_eq.mp en,?_⟩⟩
          exact (not_holds ..).mpr (fun ne => (changed_iff ..).mp ne eq)
      change Guarded.results _ _ = _ at one
      simp [agrees,conj_holds,work_iff,image,one,Simulation.answer,evaluateAnswer,eq_comm]

structure Arm where
  guard : Expr
  answer : Answer

def specialise (m : Program) (p : History.Path) (event : String) (domain : Expr) (b : Rule) : Arm :=
  let env := bindings m p event
  let out := match b.result with
    | .commit t ws => Result.commit (substitute env t) (ws.map (substitute env))
    | .reject reason => Result.reject reason
  ⟨test ((conj domain b.enabled).subst env),out⟩

theorem specialise_correct (m : Program) (p : History.Path) (e : String) (d : Expr)
    (b : Rule) (ρ : Assignment) :
    let env := input m ρ (p.read ρ) e
    let a := specialise m p e d b
    (a.guard.Holds ρ ↔ d.Holds env ∧ b.enabled.Holds env) ∧
    evaluateAnswer ρ a.answer = evaluateAnswer env b.result := by
  simp only [specialise,test_holds,binding_correct,conj_holds,true_and]
  cases b.result <;> simp [evaluateAnswer,List.map_map,Function.comp_def,record_correct]

-- The prefix and both specialised domains must hold under one assignment.
def joint (prior : Expr) (a b : Arm) := conj prior (conj a.guard b.guard)

def conflict (c : Change) (prior : Expr) (a b : Arm) :=
  conj (joint prior a b) (not' (agrees c a.answer b.answer))

theorem conflict_iff {c ρ prior a b} (one : Unique c ρ a.answer) :
    (conflict c prior a b).Holds ρ ↔
      (prior.Holds ρ ∧ a.guard.Holds ρ ∧ b.guard.Holds ρ) ∧
      Simulation.answer c.move (evaluateAnswer ρ a.answer) ≠ evaluateAnswer ρ b.answer := by
  simp only [conflict,joint,conj_holds,not_holds,agrees_iff one,ne_eq]

end Fox.Migration.Preimage
