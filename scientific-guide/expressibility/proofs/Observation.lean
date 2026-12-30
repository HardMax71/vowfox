import Std

/- One local projection of a relational process. Each active transition
   carries a local request and an independently required reply. Other
   components may see the same transition differently. -/
namespace Observation
structure Spec (X H E O D : Type) where
  start : H → X → Prop
  mode : X → D
  silent : X → X → Prop
  step : X → E → O → X → Prop
  writes : O → Prop

structure Table (S H E O D : Type) where
  enter : H → S
  mode : S → D
  emit : S → E → O
  update : S → E → S

variable {X H E O D S : Type} (p : Spec X H E O D)
  (m : Table S H E O D)

def skip (x y : X) := p.silent x y ∨ ∃ e o, p.step x e o y ∧ ¬ p.writes o
def keep (x : X) (e : E) (y : X) := ∃ o, p.step x e o y ∧ p.writes o

/-- Lists in reverse order. A stuttering refusal still has a reply to check. -/
inductive Hist (h : H) : List E → X → Prop
  | start {x} : p.start h x → Hist h [] x
  | skip {x y w} : Hist h w x → skip p x y → Hist h w y
  | keep {x y w e} : Hist h w x → keep p x e y → Hist h (e :: w) y

inductive Pair : X → X → Prop
  | start {h x y} : p.start h x → p.start h y → Pair x y
  | left {x y z} : Pair x y → skip p x z → Pair z y
  | right {x y z} : Pair x y → skip p y z → Pair x z
  | sync {x y z t e} : Pair x y → keep p x e z → keep p y e t → Pair z t

def agree (x y : X) := p.mode x = p.mode y ∧
  ∀ e o r u v, p.step x e o u → p.step y e r v → o = r

def uniform := ∀ x y, Pair p x y → agree p x y

structure Match (r : S → X → Prop) : Prop where
  entry : ∀ h x, p.start h x → r (m.enter h) x
  mode : ∀ s x, r s x → m.mode s = p.mode x
  silent : ∀ s x y, r s x → p.silent x y → r s y
  step : ∀ s x e o y, r s x → p.step x e o y →
    m.emit s e = o ∧ (p.writes o → r (m.update s e) y) ∧ (¬p.writes o → r s y)

def fits (S : Type) := ∃ (m : Table S H E O D) (r : S → X → Prop), Match p m r

variable {p m} {x y : X} {r : S → X → Prop}

theorem Pair.shared (pair : Pair p x y) : ∃ h w, Hist p h w x ∧ Hist p h w y := by
  induction pair with
  | start a b => exact ⟨_,[],.start a,.start b⟩
  | left _ a ih =>
    obtain ⟨h,w,f,g⟩ := ih
    exact ⟨h,w,.skip f a,g⟩
  | right _ b ih =>
    obtain ⟨h,w,f,g⟩ := ih
    exact ⟨h,w,f,.skip g b⟩
  | sync _ a b ih =>
    obtain ⟨h,w,f,g⟩ := ih
    exact ⟨h,_,.keep f a,.keep g b⟩

private theorem first {h} (i : p.start h x) {w} (g : Hist p h w y) :
    w = [] → Pair p x y := by
  induction g with
  | start b => exact fun _ => .start i b
  | skip _ b ih => exact fun eq => .right (ih eq) b
  | keep => simp

private theorem last {h w e z} (g : Hist p h w y) (a : keep p x e z)
    {v} (ih : ∀ t, Hist p h v t → Pair p x t) : w = e :: v → Pair p z y := by
  induction g with
  | start => simp
  | skip _ b prev => exact fun eq => .right (prev eq) b
  | keep old b =>
    intro eq
    cases eq
    exact .sync (ih _ old) a b

theorem Hist.paired {h w} (f : Hist p h w x) (g : Hist p h w y) : Pair p x y := by
  induction f generalizing y with
  | start a => exact first a g rfl
  | skip _ a ih => exact .left (ih g) a
  | keep _ a ih => exact last g a (fun _ z => ih z) rfl

theorem Match.skips (ok : Match p m r) {s} (rel : r s x) (move : skip p x y) : r s y := by
  rcases move with a|⟨_,_,a,b⟩
  · exact ok.silent _ _ _ rel a
  · exact (ok.step _ _ _ _ _ rel a).2.2 b

theorem Match.pair (ok : Match p m r) (pair : Pair p x y) : ∃ s, r s x ∧ r s y := by
  induction pair with
  | start a b => exact ⟨_,ok.entry _ _ a,ok.entry _ _ b⟩
  | left _ a ih =>
    obtain ⟨s,f,g⟩ := ih
    exact ⟨s,ok.skips f a,g⟩
  | right _ b ih =>
    obtain ⟨s,f,g⟩ := ih
    exact ⟨s,f,ok.skips g b⟩
  | sync _ a b ih =>
    obtain ⟨s,f,g⟩ := ih
    obtain ⟨_,u,v⟩ := a
    obtain ⟨_,t,w⟩ := b
    exact ⟨_,(ok.step _ _ _ _ _ f u).2.1 v,(ok.step _ _ _ _ _ g t).2.1 w⟩

theorem Match.necessary (ok : Match p m r) : uniform p := by
  intro x y xy
  obtain ⟨s,a,b⟩ := ok.pair xy
  exact ⟨(ok.mode _ _ a).symm.trans (ok.mode _ _ b),
    fun _ _ _ _ _ t u => (ok.step _ _ _ _ _ a t).1.symm.trans (ok.step _ _ _ _ _ b u).1⟩

variable (p)
inductive closure (p : Spec X H E O D) (b : X → Prop) : X → Prop where
  | base {x : X} : b x → closure p b x
  | follow {x y : X} : closure p b x → skip p x y → closure p b y

def init (h : H) := closure p (p.start h)
def advance (b : X → Prop) (e : E) :=
  closure p (fun y => ∃ x, b x ∧ keep p x e y)
def reachable (b : X → Prop) := ∃ h w, b = Hist p h w

theorem init_eq (h : H) : init p h = Hist p h [] := by
  funext x
  apply propext
  constructor
  · intro s
    induction s with
    | base a => exact .start a
    | follow _ a ih => exact .skip ih a
  · suffices ∀ w y, Hist p h w y → w = [] → init p h y from fun g => this _ _ g rfl
    intro w y g
    induction g with
    | start a => exact fun _ => .base a
    | skip _ a ih => exact fun eq => .follow (ih eq) a
    | keep => simp

theorem next_eq (h : H) (w : List E) (e : E) :
    advance p (Hist p h w) e = Hist p h (e :: w) := by
  funext x
  apply propext
  constructor
  · intro s
    induction s with
    | base a =>
      obtain ⟨_,b,c⟩ := a
      exact .keep b c
    | follow _ a ih => exact .skip ih a
  · suffices ∀ v y, Hist p h v y → v = e :: w → advance p (Hist p h w) e y from
      fun g => this _ _ g rfl
    intro v y g
    induction g with
    | start => simp
    | skip _ a ih => exact fun eq => .follow (ih eq) a
    | keep b c =>
      intro eq
      cases eq
      exact .base ⟨_,b,c⟩

theorem synthesis [Nonempty O] [Nonempty D] :
    fits p (X → Prop) ↔ uniform p := by
  classical
  constructor
  · rintro ⟨_,_,ok⟩
    exact ok.necessary
  intro unif
  have md (b : X → Prop) : ∃ d, reachable p b → ∀ x, b x → d = p.mode x := by
    by_cases active : reachable p b ∧ ∃ x, b x
    · obtain ⟨⟨h,w,rfl⟩,x,hx⟩ := active
      exact ⟨p.mode x,fun _ y hy => (unif _ _ (hx.paired hy)).1⟩
    · exact ⟨Classical.choice inferInstance,fun a x hx => (active ⟨a,x,hx⟩).elim⟩
  have out (b : X → Prop) (e : E) :
      ∃ o, reachable p b → ∀ x r y, b x → p.step x e r y → o = r := by
    by_cases active : reachable p b ∧ ∃ x o y, b x ∧ p.step x e o y
    · obtain ⟨⟨h,w,rfl⟩,x,o,z,hx,t⟩ := active
      exact ⟨o,fun _ y _ _ hy u => (unif _ _ (hx.paired hy)).2 _ _ _ _ _ t u⟩
    · exact ⟨Classical.choice inferInstance,fun a x o y hx t => (active ⟨a,x,o,y,hx,t⟩).elim⟩
  let m : Table (X → Prop) H E O D :=
    ⟨init p,fun b => Classical.choose (md b),fun b e => Classical.choose (out b e),advance p⟩
  refine ⟨m,fun b x => reachable p b ∧ b x,?_⟩
  constructor
  · intro h x a
    change reachable p (init p h) ∧ init p h x
    rw [init_eq]
    exact ⟨⟨h,[],rfl⟩,.start a⟩
  · rintro b x ⟨a,c⟩
    exact Classical.choose_spec (md b) a x c
  · rintro b x y ⟨⟨h,w,rfl⟩,c⟩ t
    exact ⟨⟨h,w,rfl⟩,.skip c (.inl t)⟩
  · rintro b x e o y ⟨a,c⟩ t
    refine ⟨Classical.choose_spec (out b e) a x o y c t,?_,?_⟩
    · intro yes
      obtain ⟨h,w,rfl⟩ := a
      change reachable p (advance p (Hist p h w) e) ∧ advance p (Hist p h w) e y
      rw [next_eq]
      exact ⟨⟨h,e::w,rfl⟩,.keep c ⟨_,t,yes⟩⟩
    · intro no
      obtain ⟨h,w,rfl⟩ := a
      exact ⟨⟨h,w,rfl⟩,.skip c (.inr ⟨_,_,t,no⟩)⟩

#print axioms synthesis
end Observation
