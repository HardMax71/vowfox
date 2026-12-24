import Fox.Flow.CTL

namespace Fox.Flow

inductive Observation where
  | deadlock
  | finished (index : Option Nat)
  | state (index : Nat) (role tag : String)
  deriving DecidableEq, Repr, Inhabited

inductive Assertion where
  | atom (a : Observation)
  | neg (p : Assertion)
  | meet (p q : Assertion)
  | join (p q : Assertion)
  | implies (p q : Assertion)
  | next (all : Bool) (p : Assertion)
  | untilOp (all : Bool) (p q : Assertion)
  | eventually (all : Bool) (p : Assertion)
  | always (all : Bool) (p : Assertion)
  deriving DecidableEq, Repr, Inhabited

namespace Assertion
open CTL

abbrev Observe := Observation → Nat → Bool

-- The reference meaning quantifies over infinite walks. The global and
-- eventual modalities have their own semantics, independent of lowering.
def Over (g : Graph) (all : Bool) (i : Nat) (p : (Nat → Nat) → Prop) : Prop :=
  if all then ∀ x, Walk g i x → p x else ∃ x, Walk g i x ∧ p x

def Holds (g : Graph) (read : Observe) : Assertion → Nat → Prop
  | .atom a, i => i < g.length ∧ read a i
  | .neg p, i => ¬ Holds g read p i
  | .meet p q, i => Holds g read p i ∧ Holds g read q i
  | .join p q, i => Holds g read p i ∨ Holds g read q i
  | .implies p q, i => Holds g read p i → Holds g read q i
  | .next b p, i => Next g b (Holds g read p) i
  | .untilOp b p q, i => OnPaths g (Holds g read p) (Holds g read q) b i
  | .eventually b p, i => Over g b i fun x => ∃ k, Holds g read p (x k)
  | .always b p, i => Over g b i fun x => ∀ k, Holds g read p (x k)

def lower (g : Graph) (read : Observe) : Assertion → Formula
  | .atom a => .atom ((List.range g.length).filter (read a))
  | .neg p => .neg (lower g read p)
  | .meet p q => .meet (lower g read p) (lower g read q)
  | .join p q => (lower g read p).union (lower g read q)
  | .implies p q => (Formula.neg (lower g read p)).union (lower g read q)
  | .next b p => .next b (lower g read p)
  | .untilOp b p q => .untilOp b (lower g read p) (lower g read q)
  | .eventually b p => .untilOp b (.neg (.atom [])) (lower g read p)
  | .always b p => .neg (.untilOp (!b) (.neg (.atom [])) (.neg (lower g read p)))

theorem lower_correct (g : Graph) (read : Observe) (p : Assertion) :
    CTL.Holds g (lower g read p) = Holds g read p := by
  induction p with
  | atom a => funext i; simp [lower,CTL.Holds,Holds]
  | neg p ih => funext i; simp [lower,CTL.Holds,Holds,ih]
  | meet p q ih il => funext i; simp [lower,CTL.Holds,Holds,ih,il]
  | join p q ih il =>
    funext i
    simp [lower,Formula.union,CTL.Holds,Holds,ih,il,Classical.or_iff_not_imp_left]
  | implies p q ih il =>
    funext i
    simp [lower,Formula.union,CTL.Holds,Holds,ih,il]
  | next b p ih => funext i; simp [lower,CTL.Holds,Holds,ih]
  | untilOp b p q ih il => funext i; simp [lower,CTL.Holds,Holds,ih,il]
  | eventually b p ih =>
    funext i
    cases b <;> simp [lower,CTL.Holds,Holds,ih,OnPaths,Visits,Over]
  | always b p ih =>
    funext i
    cases b <;> simp [lower,CTL.Holds,Holds,ih,OnPaths,Visits,Over,Classical.not_forall]

end Assertion

end Fox.Flow
