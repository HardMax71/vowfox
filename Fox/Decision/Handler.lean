import Fox.Decision.Environment

/- Nominal information survives the translation to executable templates.
   The relation is positional, so a hidden or reordered field is observable. -/
namespace Fox.Nominal
open Core

def Output (m : SchemaSet) (Γ : Fields) (schema : Schema) (t : Template) : Prop :=
  ∃ fs, schema.lookup t.tag = some fs ∧ List.Forall₂
    (fun f v => f.1 = v.1 ∧ Form m Γ (.data f.2) v.2.compile) fs t.fields

def ActionTyped (m : SchemaSet) (Γ : Fields) : Action → Prop
  | .reject _ => True
  | .commit t ws => Output m Γ m.states t ∧ ∀ w ∈ ws, Output m Γ m.sinks w

variable {m : Program} {Γ : Fields} {env fixed : Env} {tags : Table String}
  {n : Node} {g : Guard} {d : Decision}

private theorem output {M : SchemaSet} {schema : Schema} {r : Record} {t : Template}
    (safe : Storage M) (inputs : Typed M Γ env) (base : Typed M Γ fixed)
    (bound : construct M schema env fixed n tags = .ok r)
    (read : Template.read r = .ok t) : Output M Γ schema t := by
  obtain ⟨fs,args,decl,typed,fields⟩ := Typed.construct bound safe.reserved inputs base
  unfold Template.read at read
  obtain ⟨xs,terms,read⟩ := Check.bind_ok read
  cases read
  refine ⟨fs,decl,?_⟩
  have a := List.mapM_eq_ok_iff_forall₂.mp fields
  have b := List.mapM_eq_ok_iff_forall₂.mp terms
  apply List.forall₂_of_length_eq_of_get (a.length_eq.trans b.length_eq)
  intro i hi hj
  have h : i < r.fields.length := a.length_eq ▸ hi
  have field := a.get hi h
  have term := b.get h hj
  obtain ⟨⟨x,ty⟩,found,field⟩ := Check.bind_ok field
  obtain ⟨_,check,field⟩ := Check.bind_ok field
  have form := typed.lookup found
  have ok := Check.ensured check
  simp only [Bool.and_eq_true,bne_iff_ne] at ok
  rw [kind,ite_eq_right ok.1] at form
  obtain ⟨u,parse,compiled⟩ := form.readable
  have pair := Except.ok.inj field
  rw [← pair] at term
  change (do return (_,← Term.read x)) = _ at term
  rw [parse] at term
  have eq := Except.ok.inj term
  rw [← eq]
  exact ⟨rfl, .specialise ok.2 (compiled.symm ▸ form)⟩

theorem Storage.move {a} (safe : Storage m.toSchemaSet)
    (ht : Typed m.toSchemaSet Γ env) (hf : Typed m.toSchemaSet Γ fixed)
    (ok : m.bindMove env fixed tags n = .ok a) : ActionTyped m.toSchemaSet Γ a := by
  unfold Program.bindMove at ok
  obtain ⟨r,bound,ok⟩ := Check.bind_ok ok
  obtain ⟨rs,work,ok⟩ := Check.bind_ok ok
  obtain ⟨t,read,ok⟩ := Check.bind_ok ok
  obtain ⟨ws,terms,ok⟩ := Check.bind_ok ok
  cases ok
  refine ⟨output safe ht hf bound read,?_⟩
  intro w hw
  obtain ⟨row,mem,parse⟩ := ((Check.traversed terms).2 w).mp hw
  obtain ⟨_,_,make⟩ := ((Check.traversed work).2 _).mp mem
  exact output safe ht (by simp [Typed]) make parse

-- A matching gate compares fields with one common nominal type. A
-- require gate instead uses a predicate supplied by the author.
inductive Matches (M : SchemaSet) (Γ : Fields) : Guard → Prop where
  | empty : Matches M Γ (.truth true)
  | equal {t x y} : Form M Γ (.data t) x.compile → Form M Γ (.data t) y.compile →
      Matches M Γ (.compare .eq x y)
  | both {x y} : Matches M Γ x → Matches M Γ y → Matches M Γ (.both x y)

private theorem dataTerm {M x t v} (h : Form M Γ (kind t) x)
    (ok : Term.read x = .ok v) : Form M Γ (.data t) v.compile := by
  unfold kind at h
  split at h
  · cases h <;> contradiction
  obtain ⟨_,read,eq⟩ := h.readable
  rw [ok] at read
  cases read
  rwa [eq]

theorem Typed.matching {M b names} (ht : Typed M Γ env)
    (ok : matchingGuard b env names = .ok g) : Matches M Γ g := by
  unfold matchingGuard at ok
  obtain ⟨_,loop,last⟩ := Check.bind_ok ok
  suffices ∀ v, _ = Except.ok v → Matches M Γ v from this g last
  apply Check.loop (fun c : Check Guard => ∀ v, c = .ok v → Matches M Γ v) _ loop
  · intro name prior result inv step
    obtain ⟨⟨x,tx⟩,left,step⟩ := Check.bind_ok step
    obtain ⟨⟨y,ty⟩,right,step⟩ := Check.bind_ok step
    obtain ⟨_,agree,step⟩ := Check.bind_ok step
    cases step
    obtain rfl := beq_iff_eq.mp (Check.ensured agree)
    intro v read
    change Guard.matchField prior x y = .ok v at read
    unfold Guard.matchField at read
    obtain ⟨u,prev,read⟩ := Check.bind_ok read
    have old := inv u prev
    have pair : ∀ w, (do return Guard.compare .eq (← Term.read x) (← Term.read y) : Check Guard) =
        .ok w → Matches M Γ w := by
      intro w hw
      obtain ⟨_,hx,hw⟩ := Check.bind_ok hw
      obtain ⟨_,hy,hw⟩ := Check.bind_ok hw
      cases hw
      exact .equal (dataTerm (ht.lookup left) hx) (dataTerm (ht.lookup right) hy)
    dsimp only at read
    split at read
    · exact pair _ read
    obtain ⟨_,next,read⟩ := Check.bind_ok read
    cases read
    exact .both old (pair _ next)
  · intro v h; cases h; exact .empty

def Branches (M : SchemaSet) (Γ : Fields) (bs : List Branch)
    (fallback : Option (Nat × Action)) : Prop :=
  (∀ b ∈ bs, Form M Γ .test b.test.compile ∧ ActionTyped M Γ b.action) ∧
  ∀ a ∈ fallback, ActionTyped M Γ a.2

def Handler (M : SchemaSet) (Γ : Fields) : Decision → Prop
  | .gate _ test _ rest =>
      (Form M Γ .test test.compile ∨ Matches M Γ test) ∧ Handler M Γ rest
  | .choose bs fallback => Branches M Γ bs fallback

private theorem choices {guards answers} (safe : Storage m.toSchemaSet)
    (ht : Typed m.toSchemaSet Γ env) (hf : Typed m.toSchemaSet Γ fixed)
    (tests : ∀ x ∈ guards, Form m.toSchemaSet Γ .test (Guard.compile x))
    (ok : m.choices env fixed tags guards answers = .ok d) : Handler m.toSchemaSet Γ d := by
  unfold Program.choices at ok
  obtain ⟨⟨bs,fb⟩,loop,ok⟩ := Check.bind_ok ok
  cases ok
  have good : Branches m.toSchemaSet Γ bs fb := by
    apply Check.loop (fun v => Branches m.toSchemaSet Γ v.1 v.2) (by simp [Branches]) loop
    rintro ⟨node,i⟩ prior result h step
    dsimp only at step
    split at step
    all_goals
      obtain ⟨a,action,step⟩ := Check.bind_ok step
      have valid : ActionTyped m.toSchemaSet Γ a := by
        first | exact safe.move ht hf action | cases action; trivial
      split at step
      · rename_i guard selected
        cases step
        have typed := tests _ (List.mem_of_getElem? selected)
        simpa [Branches,typed,valid,ForInStep.value] using h
      · cases step
        exact ⟨h.1,by simpa using valid⟩
  simpa [Handler,Branches] using good

theorem Storage.handler {s e fs pat src} (safe : Storage m.toSchemaSet)
    (state : m.states.lookup s = some fs)
    (ok : m.bindHandler s e pat src = .ok d) :
    Handler m.toSchemaSet (fs.resolved "state" ++ ((m.events.lookup e).getD []).resolved "event") d := by
  let ctx := fs.resolved "state" ++ ((m.events.lookup e).getD []).resolved "event"
  unfold Program.bindHandler at ok
  obtain ⟨⟨locals,carried⟩,bound,ok⟩ := Check.bind_ok ok
  obtain ⟨ht,hf⟩ := safe.handlerEnv state bound
  dsimp only at ok
  split at ok
  · obtain ⟨_,_,ok⟩ := Check.bind_ok ok
    obtain ⟨a,action,ok⟩ := Check.bind_ok ok
    cases ok
    refine ⟨?_,by simp⟩
    simp only [List.mem_singleton,forall_eq]
    exact ⟨.truth true,safe.move ht hf action⟩
  obtain ⟨_,_,ok⟩ := Check.bind_ok ok
  obtain ⟨gate,matched,ok⟩ := Check.bind_ok ok
  have matching : ∀ t ∈ gate, Matches m.toSchemaSet ctx t.2.1 := by
    split at matched
    · cases matched; simp
    obtain ⟨_,_,matched⟩ := Check.bind_ok matched
    obtain ⟨_,test,matched⟩ := Check.bind_ok matched
    cases matched
    simpa using ht.matching test
  obtain ⟨guards,tests,ok⟩ := Check.bind_ok ok
  have typed : ∀ g ∈ guards, Form m.toSchemaSet ctx .test g.compile := by
    intro g hg
    obtain ⟨_,_,item⟩ := ((Check.traversed tests).2 g).mp hg
    obtain ⟨x,parsed,read⟩ := Check.bind_ok item
    have form := predicate_typed safe.reserved ht parsed
    obtain ⟨v,hv,eq⟩ := form.readable
    rw [read] at hv
    cases hv
    rwa [eq]
  have select : ∀ gs : List Guard, gs ⊆ guards → ∀ {answers tags result},
      m.choices locals carried tags (if gs.isEmpty then [.truth true] else gs) answers = .ok result →
      Handler m.toSchemaSet ctx result := by
    intro gs sub _ _ _ chosen
    apply choices safe ht hf _ chosen
    split
    · simp only [List.mem_singleton,forall_eq]
      exact .truth true
    exact fun x mem => typed x (sub mem)
  obtain ⟨body,run,ok⟩ := Check.bind_ok ok
  have checked : Handler m.toSchemaSet ctx body := by
    split at run
    · split at run
      · obtain ⟨_,chosen,run⟩ := Check.bind_ok run
        cases run
        exact ⟨.inl (typed _ List.mem_cons_self),select _ (List.subset_cons_self _ _) chosen⟩
      contradiction
    exact select guards (List.Subset.refl _) run
  split at ok
  · cases ok
    exact ⟨.inr (matching _ rfl),checked⟩
  cases ok
  exact checked

end Fox.Nominal
