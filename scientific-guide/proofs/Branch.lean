import Std

/- Labels are public (event, reply) pairs. The incoming handoff is an
   observation in H; several actual worlds can share that observation. -/
namespace Branch

abbrev Step (X A : Type) := X → A → X → Prop
abbrev Lang (A : Type) := List A → Prop
variable {X H A S : Type} (p : Step X A) (i : H → X → Prop)

def enabled (x : X) (a : A) := ∃ y, p x a y

def future (x : X) : Lang A
  | [] => True
  | a :: w => ∃ y, p x a y ∧ future y w

def deriv (f : Lang A) (a : A) : Lang A := fun w => f (a :: w)

inductive Pair : X → X → Prop where
  | start {h x y} : i h x → i h y → Pair x y
  | step {x y u v a} : Pair x y → p x a u → p y a v → Pair u v

def Live (x : X) := Pair p i x x
def Uniform := ∀ x y, Pair p i x y → ∀ a, enabled p x a ↔ enabled p y a
def Stable (ro : A → Prop) :=
  ∀ x, Live p i x → ∀ a y, p x a y → ro a → future p x = future p y
def Budget (k : Nat) :=
  ∃ fs : List (Lang A), fs.length ≤ k ∧ ∀ x, Live p i x → future p x ∈ fs

structure Machine (H S A : Type) where
  enter : H → S
  offers : S → A → Prop
  advance : S → A → S

structure Match (t : Machine H S A) (r : X → S → Prop) (ro : A → Prop) : Prop where
  entry : ∀ h x, i h x → r x (t.enter h)
  menu : ∀ x s, r x s → ∀ a, enabled p x a ↔ t.offers s a
  next : ∀ x s, r x s → ∀ a y, p x a y → r y (t.advance s a)
  fixed : ∀ s a, t.offers s a → ro a → t.advance s a = s

def Fits (ro : A → Prop) (k : Nat) :=
  ∃ (S : Type) (rows : List S) (t : Machine H S A) (r : X → S → Prop),
    rows.length ≤ k ∧ (∀ s, s ∈ rows) ∧ Match p i t r ro

variable {p i} {x y u v : X} {a : A} {ro : A → Prop}
    {t : Machine H S A} {r : X → S → Prop}

theorem Pair.same (pair : Pair p i x y) (ok : Uniform p i) :
    future p x = future p y := by
  funext w
  apply propext
  induction w generalizing x y with
  | nil => simp [future]
  | cons a w ih =>
    simp only [future]
    constructor
    · rintro ⟨u,pu,fu⟩
      obtain ⟨v,pv⟩ := (ok _ _ pair a).mp ⟨_,pu⟩
      exact ⟨_,pv,(ih (pair.step pu pv)).mp fu⟩
    · rintro ⟨v,pv,fv⟩
      obtain ⟨u,pu⟩ := (ok _ _ pair a).mpr ⟨_,pv⟩
      exact ⟨_,pu,(ih (pair.step pu pv)).mpr fv⟩

theorem derivative (ok : Uniform p i) (live : Live p i x) (move : p x a y) :
    deriv (future p x) a = future p y := by
  funext w
  apply propext
  change (∃ u, p x a u ∧ future p u w) ↔ _
  constructor
  · rintro ⟨u,pu,fu⟩
    rw [← (Pair.step live pu move).same ok]
    exact fu
  · exact fun fy => ⟨_,move,fy⟩

def Machine.language (t : Machine H S A) (s : S) : Lang A
  | [] => True
  | a :: w => t.offers s a ∧ t.language (t.advance s a) w

theorem Match.language (m : Match p i t r ro) {s} (rel : r x s) :
    future p x = t.language s := by
  funext w
  apply propext
  induction w generalizing x s with
  | nil => simp [future,Machine.language]
  | cons a w ih =>
    simp only [future,Machine.language]
    constructor
    · rintro ⟨y,h,f⟩
      exact ⟨(m.menu _ _ rel a).mp ⟨_,h⟩, (ih (m.next _ _ rel _ _ h)).mp f⟩
    · rintro ⟨en,f⟩
      obtain ⟨y,h⟩ := (m.menu _ _ rel _).mpr en
      exact ⟨_,h,(ih (m.next _ _ rel _ _ h)).mpr f⟩

theorem Match.joint (m : Match p i t r ro) (pair : Pair p i x y) :
    ∃ s, r x s ∧ r y s := by
  induction pair with
  | start a b => exact ⟨_,m.entry _ _ a,m.entry _ _ b⟩
  | step _ a b ih =>
    obtain ⟨s,u,v⟩ := ih
    exact ⟨_,m.next _ _ u _ _ a,m.next _ _ v _ _ b⟩

theorem necessary {k} (fits : Fits p i ro k) :
    Uniform p i ∧ Stable p i ro ∧ Budget p i k := by
  obtain ⟨S,rows,t,r,le,all,m⟩ := fits
  refine ⟨?_,?_,rows.map t.language,by simpa using le,?_⟩
  · intro x y pair a
    obtain ⟨s,u,v⟩ := m.joint pair
    exact (m.menu _ _ u a).trans (m.menu _ _ v a).symm
  · intro x live a y pxy read
    obtain ⟨s,u,_⟩ := m.joint live
    rw [m.language u, m.language (m.next _ _ u _ _ pxy),
      m.fixed _ a ((m.menu x s u a).mp ⟨_,pxy⟩) read]
  · intro x live
    obtain ⟨s,u,_⟩ := m.joint live
    exact List.mem_map.mpr ⟨s,all s,(m.language u).symm⟩

theorem representation (inh : ∀ h, ∃ x, i h x) (ro : A → Prop) (k : Nat) :
    Fits p i ro k ↔ Uniform p i ∧ Stable p i ro ∧ Budget p i k := by
  classical
  refine ⟨necessary,?_⟩
  rintro ⟨ok,stable,fs,le,cover⟩
  let S := {f // f ∈ fs}
  let first (h : H) := Classical.choose (inh h)
  have init (h : H) : i h (first h) := Classical.choose_spec (inh h)
  let t : Machine H S A := {
    enter := fun h => ⟨_,cover _ (.start (init h) (init h))⟩
    offers := fun s a => s.val [a]
    advance := fun s a =>
      if ro a then s else
        if d : deriv s.val a ∈ fs then ⟨_,d⟩ else s }
  refine ⟨S,fs.attach,t,fun x s => Live p i x ∧ future p x = s.val,
    by rw [List.length_attach]; exact le, List.mem_attach _, ?_⟩
  constructor
  · intro h x hix
    exact ⟨.start hix hix,(Pair.start hix (init h)).same ok⟩
  · intro x s rel a
    change enabled p x a ↔ s.val [a]
    rw [← rel.2]
    simp [enabled,future]
  · intro x s rel a y move
    have live : Live p i y := Pair.step rel.1 move move
    have d : deriv s.val a = future p y := by rw [← rel.2, derivative ok rel.1 move]
    refine ⟨live,?_⟩
    by_cases read : ro a
    · simpa [t,read] using (stable x rel.1 a y move read).symm.trans rel.2
    · have mem : deriv s.val a ∈ fs := d.symm ▸ cover y live
      simp [t,read,mem,d.symm]
  · intro s a _ read
    simp [t,read]

#print axioms representation
end Branch
