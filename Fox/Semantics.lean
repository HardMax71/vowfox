import Std

/- A normalized Fox decision. The front end has expanded defaults and early
   exits into guarded arms. Guards are unordered. Duplicate occurrences matter. -/
namespace Fox

variable {S E W A : Type}

inductive Result (S W : Type) where
  | reject (reason : String)
  | commit (next : S) (requests : List W)

def Result.after (s : S) : Result S W → S
  | .reject _ => s
  | .commit t _ => t

def Result.work : Result S W → List W
  | .reject _ => []
  | .commit _ ws => ws

structure Arm (A : Type) where
  enabled : Prop
  answer : A

def Selected (rs : List (Arm A)) (a : A) :=
  ∃ r ∈ rs, r.enabled ∧ r.answer = a

def Missing (rs : List (Arm A)) : Prop := ∀ r ∈ rs, ¬ r.enabled

def Conflict : List (Arm A) → Prop
  | [] => False
  | r :: rs => (r.enabled ∧ ¬ Missing rs) ∨ Conflict rs

def Bad (rs : List (Arm A)) (post : A → Prop) : Prop :=
  ∃ r ∈ rs, r.enabled ∧ ¬ post r.answer

def Checks (rs : List (Arm A)) (post : A → Prop) :=
  ¬ Missing rs ∧ ¬ Conflict rs ∧ ¬ Bad rs post

-- Most routes have just one arm. Reduce these before unfolding the
-- postcondition so that it is only ever applied to a concrete answer.
theorem checks_singleton (r : Arm A) (post : A → Prop) :
    Checks [r] post ↔ r.enabled ∧ post r.answer := by
  by_cases h : r.enabled <;> simp [Checks, Missing, Conflict, Bad, h]

-- One enabled occurrence, even if a duplicate would produce the same result.
inductive Single : List (Arm A) → A → Prop where
  | head {r : Arm A} {rs} : r.enabled → Missing rs → Single (r :: rs) r.answer
  | tail {r : Arm A} {rs a} : ¬r.enabled → Single rs a → Single (r :: rs) a

theorem single_iff (rs : List (Arm A)) (post : A → Prop) :
    Checks rs post ↔ ∃ a, Single rs a ∧ post a := by
  induction rs with
  | nil =>
    constructor
    · intro h
      exact False.elim (h.1 (by simp [Missing]))
    · rintro ⟨_, h, _⟩
      cases h
  | cons r rs ih =>
    by_cases h : r.enabled
    · constructor
      · intro ok
        have none : Missing rs := Classical.byContradiction fun hm => ok.2.1 (.inl ⟨h, hm⟩)
        exact ⟨r.answer, .head h none, Classical.byContradiction fun hn =>
          ok.2.2 ⟨r, by simp, h, hn⟩⟩
      · rintro ⟨a, ha, hp⟩
        cases ha with
        | tail no _ => contradiction
        | head _ none =>
          have disjoint : ∀ xs : List (Arm A), Missing xs → ¬ Conflict xs := by
            intro xs
            induction xs with
            | nil => simp [Conflict]
            | cons x xs rec =>
              simp only [Conflict, Missing, List.forall_mem_cons] at *
              exact fun m => fun c => c.elim (fun t => m.1 t.1) (rec m.2)
          refine ⟨fun m => m r (by simp) h, ?_, ?_⟩
          · rw [Conflict]
            exact fun c => c.elim (fun t => t.2 none) (disjoint rs none)
          · rintro ⟨x, hx, en, bad⟩
            rcases List.mem_cons.mp hx with eq | tail
            · subst x
              exact bad hp
            · exact none x tail en
    · have eq : Checks (r :: rs) post ↔ Checks rs post := by
        simp [Checks, Conflict, Bad, Missing, h]
      rw [eq, ih]
      constructor
      · rintro ⟨a, ha, hp⟩
        exact ⟨a, .tail h ha, hp⟩
      · rintro ⟨a, ha, hp⟩
        cases ha with
        | head en _ => contradiction
        | tail _ rest => exact ⟨a, rest, hp⟩

theorem Single.only {rs : List (Arm A)} {a : A} (h : Single rs a) (b : A) :
    Selected rs b ↔ a = b := by
  induction h with
  | @head r rs en none =>
    constructor
    · rintro ⟨x, hx, h, eq⟩
      rcases List.mem_cons.mp hx with same | tail
      · exact same ▸ eq
      · exact False.elim (none x tail h)
    · exact fun eq => ⟨r, by simp, en, eq⟩
  | tail no _ ih =>
    simp [Selected, no] at ih ⊢
    exact ih

structure Model (S E W : Type) where
  initial : S
  inv : S → Prop
  admits : S → E → Prop
  rules : S → E → List (Arm (Result S W))
  required : S → E → Result S W → Prop
  reversible : S → E → Bool

def Post (m : Model S E W) (s : S) (e : E) (d : Result S W) :=
  m.required s e d ∧ (m.inv s → m.inv (d.after s)) ∧
  (m.reversible s e = true → d.work = [])

def Local (m : Model S E W) :=
  m.inv m.initial ∧ ∀ s e, m.admits s e → Checks (m.rules s e) (Post m s e)

theorem decision {m : Model S E W} (ok : Local m) (s : S) (e : E) (adm : m.admits s e) :
    ∃ a, Post m s e a ∧ ∀ b, Selected (m.rules s e) b ↔ a = b := by
  obtain ⟨a, ha, hp⟩ := (single_iff ..).mp (ok.2 s e adm)
  exact ⟨a, hp, ha.only⟩

structure Frame (S : Type) where
  current : S
  stack : List S

def applyResult (f : Frame S) (rev : Bool) : Result S W → Frame S
  | .reject _ => f
  | .commit t _ => ⟨t, if rev then f.current :: f.stack else []⟩

def undo (f : Frame S) : Frame S :=
  match f.stack with
  | [] => f
  | t :: ts => ⟨t, ts⟩

-- Empty undo is a refusal. Only the business record and undo stack are projected.
inductive Reachable (m : Model S E W) : Frame S → Prop where
  | initial : Reachable m ⟨m.initial, []⟩
  | forward {f e d} : Reachable m f → m.admits f.current e →
      Selected (m.rules f.current e) d →
      Reachable m (applyResult f (m.reversible f.current e) d)
  | back {f} : Reachable m f → Reachable m (undo f)

def Valid (m : Model S E W) (f : Frame S) :=
  m.inv f.current ∧ ∀ s ∈ f.stack, m.inv s

theorem history {m : Model S E W} (ok : Local m) {f : Frame S}
    (h : Reachable m f) : Valid m f := by
  induction h with
  | initial => exact ⟨ok.1, by simp⟩
  | @forward f e d _ adm sel ih =>
    obtain ⟨a, post, only⟩ := decision ok _ _ adm
    have eq := (only d).mp sel
    subst a
    have keep := post.2.1 ih.1
    cases d with
    | reject => exact ih
    | commit t ws =>
      refine ⟨keep, ?_⟩
      cases m.reversible f.current e <;> simp [applyResult, ih.1]
      exact ih.2
  | @back f _ ih =>
    rcases f with ⟨s, stack⟩
    cases stack with
    | nil => exact ih
    | cons t ts =>
      simp only [Valid, List.forall_mem_cons] at ih
      exact ih.2

-- A suffix can include rejected inputs, but no irreversible commit or earlier undo.
inductive Edits (m : Model S E W) (base : Frame S) : Frame S → Nat → Prop where
  | start : Edits m base base 0
  | push {f n e t ws} : Edits m base f n → m.admits f.current e →
      m.reversible f.current e = true → Selected (m.rules f.current e) (.commit t ws) →
      Edits m base (applyResult f true (.commit t ws)) (n+1)
  | refuse {f n e r} : Edits m base f n → m.admits f.current e →
      Selected (m.rules f.current e) (.reject r) →
      Edits m base (applyResult f (m.reversible f.current e) (.reject r)) n

def undoN : Nat → Frame S → Frame S
  | 0, f => f
  | n+1, f => undoN n (undo f)

theorem restore {m : Model S E W} {base final : Frame S} {n}
    (edits : Edits m base final n) : undoN n final = base := by
  induction edits with
  | start => rfl
  | push _ _ _ _ ih => exact ih
  | refuse _ _ _ ih => exact ih

end Fox

namespace Fox

/-- The surface semantics retain the order of the preliminary tests. A failed
    test stops the decision. Alternatives inside a choice have equal priority. -/
inductive Handler (A : Type) where
  | gate (test : Prop) (failure : A) (rest : Handler A)
  | choose (cases : List (Arm A)) (fallback : Option A)

namespace Handler
variable {A : Type}

def Answers : Handler A → A → Prop
  | .gate p refusal rest, a => (¬p ∧ refusal = a) ∨ (p ∧ rest.Answers a)
  | .choose cases fallback, a => Selected cases a ∨ (Missing cases ∧ fallback = some a)

def expand (p : Prop) : Handler A → List (Arm A)
  | .gate test failure rest => ⟨p ∧ ¬test, failure⟩ :: rest.expand (p ∧ test)
  | .choose cases fallback =>
      cases.map (fun r => ⟨p ∧ r.enabled, r.answer⟩) ++
      fallback.toList.map (fun a => ⟨p ∧ Missing cases, a⟩)

theorem correct (h : Handler A) (p : Prop) (a : A) :
    Selected (h.expand p) a ↔ p ∧ h.Answers a := by
  induction h generalizing p with
  | gate test failure rest ih =>
    have step {x : Arm A} {xs : List (Arm A)} :
        Selected (x :: xs) a ↔ (x.enabled ∧ x.answer = a) ∨ Selected xs a := by
      simp [Selected]
    rw [expand, step, ih, Answers]
    simp [and_assoc, and_or_left]
  | choose cases fallback =>
    have mapped : Selected (cases.map fun r => Arm.mk (p ∧ r.enabled) r.answer) a ↔
        p ∧ Selected cases a := by
      constructor
      · rintro ⟨r, hr, h, ha⟩
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
        exact ⟨h.1, b, hb, h.2, ha⟩
      · rintro ⟨hp, b, hb, en, ha⟩
        exact ⟨_, List.mem_map.mpr ⟨b,hb,rfl⟩, ⟨hp,en⟩, ha⟩
    have app {xs ys : List (Arm A)} :
        Selected (xs ++ ys) a ↔ Selected xs a ∨ Selected ys a := by
      simp only [Selected, List.mem_append]
      constructor
      · rintro ⟨x, h | h, en, ha⟩
        · exact .inl ⟨x,h,en,ha⟩
        · exact .inr ⟨x,h,en,ha⟩
      · rintro (⟨x,h,en,ha⟩ | ⟨x,h,en,ha⟩)
        · exact ⟨x,.inl h,en,ha⟩
        · exact ⟨x,.inr h,en,ha⟩
    rw [expand, app, mapped, Answers]
    cases fallback <;> simp [Selected, and_assoc, and_or_left]
end Handler
end Fox
