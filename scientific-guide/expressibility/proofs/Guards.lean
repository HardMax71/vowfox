import Observation

/- A fixed guard partition, typed entry and readout functions, and a
   catalogue of permitted action/update terms. A body can use registers.
   Syntax and data domains are parameters of the certificate. -/
namespace Guards
open Observation
variable {X S H E O D G B : Type}

structure Profile (S H E O D G B : Type) where
  enter : H → S
  mode : S → D
  cell : S → E → G
  legal : G → B → Prop
  eval : B → S → E → O × S

variable (p : Spec X H E O D) (q : Profile S H E O D G B)

def compile (code : G → B) : Table S H E O D :=
  ⟨q.enter, q.mode, fun s e => (q.eval (code (q.cell s e)) s e).1,
   fun s e => (q.eval (code (q.cell s e)) s e).2⟩

def realizable := ∃ code, (∀ g, q.legal g (code g)) ∧ ∃ r, Match p (compile q code) r

def works (r : S → X → Prop) (g : G) (b : B) :=
  q.legal g b ∧ ∀ s e x o y, q.cell s e = g → r s x → p.step x e o y →
    (q.eval b s e).1 = o ∧
    (p.writes o → r (q.eval b s e).2 y) ∧ (¬p.writes o → r s y)

def certificate := ∃ r : S → X → Prop,
  (∀ h x, p.start h x → r (q.enter h) x) ∧
  (∀ s x, r s x → q.mode s = p.mode x) ∧
  (∀ s x y, r s x → p.silent x y → r s y) ∧
  ∀ g, ∃ b, works p q r g b

theorem criterion : realizable p q ↔ certificate p q := by
  constructor
  · rintro ⟨code,legal,r,ok⟩
    refine ⟨r,ok.entry,ok.mode,ok.silent,fun g => ⟨code g,legal g,?_⟩⟩
    rintro s e x o y rfl rel step
    exact ok.step _ _ _ _ _ rel step
  · rintro ⟨r,entry,mode,silent,cells⟩
    let code := fun g => Classical.choose (cells g)
    have accepts (g) : works p q r g (code g) := Classical.choose_spec (cells g)
    exact ⟨code,fun g => (accepts g).1,r,entry,mode,silent,
      fun s x e o y rel t => (accepts _).2 s e x o y rfl rel t⟩

/-- Two fresh opaque identifiers with no structure beyond equality.
    The answer "is the left ID smaller?" distinguishes a swap. -/
def symmetric (f : Nat × Nat → Bool) := ∀ a b, a ≠ b → f (a,b) = f (b,a)

theorem order_gap (f : Nat × Nat → Bool) (respect : symmetric f) :
    ¬ ∀ a b, a ≠ b → f (a,b) = decide (a < b) := by
  intro implements
  have bad := respect 0 1 (by decide)
  rw [implements 0 1 (by decide),implements 1 0 (by decide)] at bad
  contradiction

#print axioms criterion
#print axioms order_gap
end Guards
