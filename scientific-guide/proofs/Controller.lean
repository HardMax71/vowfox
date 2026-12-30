import Branch

/- The decision belongs to the controller. After it selects a reply, the
   environment may take *any* transition with that reply. A write constraint
   applies to the controller's memory, not to the hidden world. -/
namespace Control
open Branch

structure Policy (H S E O : Type) where
  enter : H → S
  answer : S → E → O
  update : S → E → S

variable {X H S E O : Type} (p : Step X (E × O)) (i : H → X → Prop)
  (c : Policy H S E O) (ro : E × O → Prop)

inductive Visits : X → S → Prop where
  | start {h x} : i h x → Visits x (c.enter h)
  | step {x y s e} : Visits x s → p x (e,c.answer s e) y → Visits y (c.update s e)

def Safe := ∀ x s, Visits p i c x s → ∀ e,
  enabled p x (e,c.answer s e) ∧ (ro (e,c.answer s e) → c.update s e = s)

def Contains (b d : X → Prop) := ∀ x, d x → b x

def Cell (b d : X → Prop) (e : E) (o : O) :=
  ∀ x, b x → enabled p x (e,o) ∧ ∀ y, p x (e,o) y → d y

/-- A cover of the initial fibres with a closed response for each block.
    No partition is required. Hidden states behind unchosen responses are
    irrelevant unless reached on some other run. -/
def Cover (S : Type) :=
  ∃ b : S → X → Prop,
    (∀ h, ∃ s, Contains (b s) (i h)) ∧
    ∀ s e, ∃ o t, Cell p (b s) (b t) e o ∧ (ro (e,o) → t = s)

theorem cover_iff (S : Type)
    [Nonempty O] :
    (∃ c : Policy H S E O, Safe p i c ro) ↔ Cover p i ro S := by
  classical
  constructor
  · rintro ⟨c,safe⟩
    refine ⟨fun s x => Visits p i c x s,
      fun h => ⟨c.enter h,fun _ init => .start init⟩,?_⟩
    intro s e
    by_cases active : ∃ x, Visits p i c x s
    · obtain ⟨x,h⟩ := active
      exact ⟨c.answer s e,c.update s e,
        fun _ v => ⟨(safe _ _ v e).1,fun _ step => .step v step⟩, (safe _ _ h e).2⟩
    · exact ⟨Classical.choice (inferInstance : Nonempty O),s,fun x v => (active ⟨x,v⟩).elim,fun _ => rfl⟩
  · rintro ⟨b,initial,cells⟩
    let enter := fun h => Classical.choose (initial h)
    let reply := fun s e => Classical.choose (cells s e)
    let next := fun s e => Classical.choose (Classical.choose_spec (cells s e))
    let c : Policy H S E O := ⟨enter,reply,next⟩
    have row : ∀ s e, Cell p (b s) (b (next s e)) e (reply s e) ∧
        (ro (e,reply s e) → next s e = s) :=
      fun s e => Classical.choose_spec (Classical.choose_spec (cells s e))
    have inv : ∀ {x s}, Visits p i c x s → b s x := by
      intro x s visit
      induction visit with
      | start init => exact Classical.choose_spec (initial _) _ init
      | step _ move ih => exact ((row _ _).1 _ ih).2 _ move
    exact ⟨c,fun x s v e => ⟨((row s e).1 x (inv v)).1,(row s e).2⟩⟩

abbrev Region (X : Type) := (X → Prop) → Prop

def Closed (w : Region X) :=
  ∀ b, w b → ∀ e, ∃ o d, w d ∧ Cell p b d e o ∧ (ro (e,o) → d = b)

def Wins (b : X → Prop) := ∃ w, Closed p ro w ∧ w b

theorem maximal : Closed p ro (Wins p ro) := by
  rintro b ⟨w,ok,h⟩ e
  obtain ⟨o,d,mem,step,fixed⟩ := ok b h e
  exact ⟨o,d,⟨w,ok,mem⟩,step,fixed⟩

/-- A message class must fit *inside* a winning block. With fixed memory
    on some replies a subset need not itself be a closed candidate. -/
theorem signals :
    (∃ S : Type, Cover p i ro S) ↔
    ∀ h, ∃ b, Wins p ro b ∧ Contains b (i h) := by
  constructor
  · rintro ⟨S,b,initial,choices⟩ h
    obtain ⟨s,inc⟩ := initial h
    refine ⟨b s,⟨fun d => ∃ j, b j = d,?_,s,rfl⟩,inc⟩
    rintro _ ⟨j,rfl⟩ e
    obtain ⟨o,t,cell,read⟩ := choices j e
    exact ⟨o,b t,⟨_,rfl⟩,cell,fun h => congrArg b (read h)⟩
  · intro initial
    refine ⟨{b // Wins p ro b},Subtype.val,?_,?_⟩
    · intro h
      obtain ⟨b,hb,inc⟩ := initial h
      exact ⟨⟨_,hb⟩,inc⟩
    · intro b e
      obtain ⟨o,d,win,cell,fixed⟩ := maximal p ro b.val b.property e
      exact ⟨o,⟨d,win⟩,cell,fun h => Subtype.ext (fixed h)⟩

#print axioms cover_iff
#print axioms signals
end Control
