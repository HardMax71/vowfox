import Controller

/- One filing request per period. Reporting can stay local to the
   customer's region or switch to a common service. Enrollment obliges the
   next n periods to use interim reports. No permanent external memory. -/
namespace Filing
open Branch Control

inductive World where
  | region (east : Bool)
  | shared (remaining : Nat)
inductive Reply where
  | localForm (east : Bool)
  | enroll
  | interim
  | managed

inductive Rule (n : Nat) : Step World (Unit × Reply) where
  | stay (b) : Rule n (.region b) ((),.localForm b) (.region b)
  | enroll (b) : Rule n (.region b) ((),.enroll) (.shared n)
  | wait (j) : Rule n (.shared (j+1)) ((),.interim) (.shared j)
  | run : Rule n (.shared 0) ((),.managed) (.shared 0)

instance : Nonempty Reply := ⟨.enroll⟩
def anyWrite (_ : Unit × Reply) := False
def ticket (b : Bool) (x : World) := x = .region b
def hidden (_ : Unit) (x : World) := ∃ b, ticket b x

theorem two (n : Nat) :
    ∃ c : Policy Bool Bool Unit Reply, Safe (Rule n) ticket c anyWrite := by
  apply (cover_iff _ _ _ _).mpr
  refine ⟨ticket,fun b => ⟨b,fun _ h => h⟩,?_⟩
  rintro b ⟨⟩
  refine ⟨.localForm b,b,?_,fun _ => rfl⟩
  intro x hx
  subst_vars
  exact ⟨⟨_,.stay b⟩,fun _ h => by cases h; rfl⟩

theorem countdown (n : Nat) :
    ∃ c : Policy Unit (Fin (n+2)) Unit Reply, Safe (Rule n) hidden c anyWrite := by
  apply (cover_iff _ _ _ _).mpr
  let b := fun (s : Fin (n+2)) (x : World) =>
    if s.val = n+1 then hidden () x else x = .shared s.val
  refine ⟨b,fun _ => ⟨⟨n+1,by omega⟩,fun x h => by simpa [b] using h⟩,?_⟩
  rintro s ⟨⟩
  by_cases start : s.val = n+1
  · refine ⟨.enroll,⟨n,by omega⟩,?_,fun h => False.elim h⟩
    intro x h
    obtain ⟨r,rfl⟩ : ∃ r, x = World.region r := by simpa [b,start,hidden,ticket] using h
    refine ⟨⟨_,.enroll r⟩,?_⟩
    intro y step
    cases step
    simp [b]
  · have eq : ∀ x, b s x ↔ x = .shared s.val := by simp [b,start]
    cases j : s.val with
    | zero =>
      refine ⟨.managed,s,?_,fun _ => rfl⟩
      intro x hx
      obtain rfl : x = World.shared 0 := by simpa [eq,j] using hx
      exact ⟨⟨_,.run⟩,fun _ h => by cases h; simp [eq,j]⟩
    | succ k =>
      refine ⟨.interim,⟨k,by omega⟩,?_,fun h => False.elim h⟩
      intro x hx
      obtain rfl : x = World.shared (k+1) := by simpa [eq,j] using hx
      exact ⟨⟨_,.wait _⟩,fun _ h => by cases h; simp [b,show k ≠ n+1 by omega]⟩

variable {H S : Type} {n : Nat} {i : H → World → Prop}
    {c : Policy H S Unit Reply} {s : S}

theorem different (ok : Safe (Rule n) i c anyWrite) {j k : Nat}
    (a : Visits (Rule n) i c (.shared j) s)
    (b : Visits (Rule n) i c (.shared k) s) : j = k := by
  induction j generalizing k s with
  | zero =>
    obtain ⟨_,u⟩ := (ok _ _ a ()).1
    obtain ⟨_,v⟩ := (ok _ _ b ()).1
    generalize c.answer s () = reply at u v
    cases u
    cases v
    rfl
  | succ j ih =>
    obtain ⟨y,u⟩ := (ok _ _ a ()).1
    obtain ⟨z,v⟩ := (ok _ _ b ()).1
    have d := Visits.step a u
    have f := Visits.step b v
    generalize c.answer s () = reply at u v
    cases u
    cases v
    exact congrArg Nat.succ (ih d f)

theorem originDistinct (ok : Safe (Rule n) i c anyWrite) {b j}
    (a : Visits (Rule n) i c (.region b) s)
    (d : Visits (Rule n) i c (.shared j) s) : False := by
  obtain ⟨_,u⟩ := (ok _ _ a ()).1
  obtain ⟨_,v⟩ := (ok _ _ d ()).1
  generalize c.answer s () = reply at u v
  cases u <;> cases v

def AtLeast (k : Nat) (S : Type) := ∃ f : Fin k → S, ∀ a b, f a = f b → a = b

theorem one_signal {c : Policy Unit S Unit Reply} (ok : Safe (Rule n) hidden c anyWrite) :
    AtLeast (n+2) S := by
  have a : ∀ b, Visits (Rule n) hidden c (.region b) (c.enter ()) :=
    fun b => .start ⟨b,rfl⟩
  have first : Visits (Rule n) hidden c (.shared n) (c.update (c.enter ()) ()) := by
    obtain ⟨_,u⟩ := (ok _ _ (a true) ()).1
    obtain ⟨_,v⟩ := (ok _ _ (a false) ()).1
    have d := Visits.step (a true) u
    generalize c.answer (c.enter ()) () = reply at u v
    cases u <;> cases v
    exact d
  have back (j : Nat) (k : Nat) (hk : k = n - j) (le : j ≤ n) :
      ∃ t, Visits (Rule n) hidden c (.shared j) t := by
    induction k generalizing j with
    | zero =>
      have : j = n := by omega
      rw [this]
      exact ⟨_,first⟩
    | succ k ih =>
      obtain ⟨t,run⟩ := ih (j+1) (by omega) (by omega)
      obtain ⟨_,u⟩ := (ok _ _ run ()).1
      have d := Visits.step run u
      generalize c.answer t () = reply at u
      cases u
      exact ⟨_,d⟩
  have all := fun j => back j (n-j) rfl
  let f (z : Fin (n+2)) := if h : z.val ≤ n then Classical.choose (all _ h) else c.enter ()
  have atRow (z : Fin (n+2)) (h : z.val ≤ n) :
      Visits (Rule n) hidden c (.shared z.val) (f z) := by
    simpa [f,h] using Classical.choose_spec (all _ h)
  refine ⟨f,?_⟩
  intro x y he
  apply Fin.ext
  by_cases hx : x.val ≤ n <;> by_cases hy : y.val ≤ n
  · exact different ok (he ▸ atRow x hx : Visits (Rule n) hidden c (.shared x.val) (f y)) (atRow y hy)
  · have eq : f x = c.enter () := by simpa [f,hy] using he
    exact (originDistinct ok (a true) (eq ▸ atRow x hx)).elim
  · have eq : f y = c.enter () := by simpa [f,hx] using he.symm
    exact (originDistinct ok (a true) (eq ▸ atRow y hy)).elim
  · omega

theorem any_signal {c : Policy Bool S Unit Reply} (ok : Safe (Rule n) ticket c anyWrite) :
    ∃ s t : S, s ≠ t := by
  by_cases h : c.enter true = c.enter false
  · have a : Visits (Rule n) ticket c (.region true) (c.enter true) := .start rfl
    have b : Visits (Rule n) ticket c (.region false) (c.enter true) := h.symm ▸
      (Visits.start (h := false) rfl : Visits (Rule n) ticket c (.region false) (c.enter false))
    obtain ⟨_,u⟩ := (ok _ _ a ()).1
    obtain ⟨_,v⟩ := (ok _ _ b ()).1
    have d := Visits.step a u
    generalize c.answer (c.enter true) () = reply at u v
    cases u <;> cases v
    exact ⟨c.update (c.enter true) (),c.enter true,fun e => originDistinct ok a (e ▸ d)⟩
  · exact ⟨_,_,h⟩

#print axioms two
#print axioms countdown
#print axioms one_signal
#print axioms any_signal
end Filing
