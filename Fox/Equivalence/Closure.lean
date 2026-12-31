import Std

/- A search may propose any finite set of saved states. Only the closed
   set checker is trusted. The state includes everything exposed on the
   decision boundary, so this is a diagonal relation on two machines. -/
namespace Fox.Equivalence
variable {S I X O : Type}

structure Graph (S I : Type) where
  start : S
  valid : S → Bool
  moves : S → List I
  next : S → I → Option S

def Graph.rooted (g : Graph S I) (s : S) : Graph S I := {g with start := s}

def Graph.check [DecidableEq S] (g : Graph S I) (states : List S) : Bool :=
  decide (g.start ∈ states) && states.all fun s =>
    g.valid s && (g.moves s).all fun i => (g.next s i).any fun t => decide (t ∈ states)

theorem Graph.closed [DecidableEq S] {g : Graph S I} {states} (ok : g.check states) :
    g.start ∈ states ∧ ∀ s ∈ states, g.valid s ∧
      ∀ i ∈ g.moves s, ∃ t ∈ states, g.next s i = some t := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  refine ⟨ok.1,fun s hs => ⟨(ok.2 s hs).1,fun i hi => ?_⟩⟩
  have h := (ok.2 s hs).2 i hi
  cases e : g.next s i <;> simp [e] at h
  exact ⟨_,h,rfl⟩

abbrev Step (S X O : Type) := S → X → Option (O × S)

def run (f : Step S X O) (s : S) : List X → Option (List O × S)
  | [] => some ([],s)
  | x :: xs => do
    let (o,t) ← f s x
    let (os,u) ← run f t xs
    return (o :: os,u)

theorem run_map {Y : Type} (f : Step S X O) (g : Y → X) (s : S) (ys : List Y) :
    run (fun t y => f t (g y)) s ys = run f s (ys.map g) := by
  induction ys generalizing s with
  | nil => rfl
  | cons y ys ih => simp only [List.map_cons, run, ih]

/-- Both versions must supply exactly the same observation and saved
    state. Two failures cannot establish agreement on a public input. -/
def agree [DecidableEq S] [DecidableEq O] (a b : Option (O × S)) : Option S :=
  match a with
  | none => none
  | some (o,t) => if b = some (o,t) then some t else none

theorem agreed [DecidableEq S] [DecidableEq O] {a b : Option (O × S)} {t}
    (ok : agree a b = some t) : ∃ o, a = some (o,t) ∧ b = some (o,t) := by
  cases a with
  | none => contradiction
  | some v =>
    obtain ⟨o,s⟩ := v
    simp [agree] at ok
    exact ⟨o,by simp [ok.2],by rw [ok.1,ok.2]⟩

/-- This proof has no bound on word length. The concrete instance must
    justify every input (including times absent from the finite graph). -/
theorem continuationOn {a b : Step S X O} {P : S → Prop}
    (step : ∀ s, P s → ∀ x, a s x = b s x ∧
      ∀ o t, a s x = some (o,t) → P t)
    {s} (hs : P s) (xs : List X) : run a s xs = run b s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [run,run,← (step s hs x).1]
    cases h : a s x with
    | none => rfl
    | some v =>
      obtain ⟨o,t⟩ := v
      simp only [Bind.bind,Option.bind]
      rw [ih ((step s hs x).2 o t h)]

theorem continuation {a b : Step S X O} {states : List S}
    (step : ∀ s ∈ states, ∀ x, a s x = b s x ∧
      ∀ o t, a s x = some (o,t) → t ∈ states)
    {s} (hs : s ∈ states) (xs : List X) : run a s xs = run b s xs :=
  continuationOn (P := fun t => t ∈ states) step hs xs

end Fox.Equivalence
