import Minimum

/- A test stated solely on the declared histories. In particular, bounded
   implementation does not occur in the right hand side of budget_iff. -/
namespace Minimum
open Fox Tables Realize Boundary Residual

variable {es : Word} {f : Demand} {h k : Word}

def Opens (es : Word) (f : Demand) :=
  ∃ e ∈ es, ∃ ws, f [] e = .issued ws

def Stable (es : Word) (f : Demand) :=
  ∀ h, Good es h → ∀ e ∈ es, ∀ reason proof,
    f h e = .denied reason proof → EqualFuture es f h (h ++ [e])

private theorem projected (hh : Good es h) : project es h = h :=
  List.filter_eq_self.mpr fun x mem => decide_eq_true (hh x mem)

private theorem cat (es h k : Word) : project es (h ++ k) = project es h ++ project es k :=
  List.filter_append h k

private theorem eqView {a b : View} (eq : a.observe = b.observe) : a = b := by
  cases a <;> cases b <;> simp_all [View.observe]

private theorem atEnd {f : Demand} (h k z : Word) (e : String)
    (eq : expected f h (z ++ [e]) = expected f k (z ++ [e])) :
    f (h ++ z) e = f (k ++ z) e := by
  induction z generalizing h k with
  | nil => apply eqView; simpa [expected] using eq
  | cons a xs ih =>
    rw [List.cons_append,expected,expected,List.cons.injEq] at eq
    simpa using ih _ _ eq.2

theorem lift (same : EqualFuture es f (project es h) (project es k)) :
    Same (mask es f) h k := by
  intro z e
  unfold mask
  rw [cat,cat]
  by_cases he : e ∈ es
  · have one : Good es [e] := by simpa [Good] using he
    rw [ite_eq_left he,ite_eq_left he]
    exact atEnd _ _ _ _ (same _ (join (legal es z) one))
  · simp [he]

private theorem whole {z : Word} (hz : Good es z) (hh : Good es h) (hk : Good es k)
    (same : Same (mask es f) h k) : expected f h z = expected f k z := by
  induction z generalizing h k with
  | nil => rfl
  | cons e z ih =>
    have he := hz e (by simp)
    have one : Good es [e] := by simpa [Good] using he
    have head : f h e = f k e := by
      simpa [mask,he,projected hh,projected hk] using same [] e
    rw [expected,expected,head]
    congr 1
    apply ih (fun x mx => hz x (by simp [mx])) (join hh one) (join hk one)
    intro xs x
    simpa using same (e::xs) x

theorem stability : Stable es f ↔ RefusalStable (mask es f) := by
  constructor
  · intro stable h e why written denied
    apply lift
    rw [cat]
    by_cases he : e ∈ es
    · rw [mask,ite_eq_left he] at denied
      have one : Good es [e] := by simpa [Good] using he
      rw [projected one]
      exact stable _ (legal es h) e he why written denied
    · simp [project,he,EqualFuture]
  · intro stable h hh e he why written denied z hz
    have one : Good es [e] := by simpa [Good] using he
    apply whole hz hh (join hh one)
    exact stable h e why written (by simp [mask,he,projected hh,denied])

/-- Until any commit has occurred the only possible future is the initial one. -/
theorem unopened (stable : Stable es f) (hh : Good es h) (none : ¬ Opened es f h) :
    EqualFuture es f h [] := by
  suffices all : ∀ xs : Word, Good es xs.reverse → ¬ Opened es f xs.reverse →
      EqualFuture es f xs.reverse [] by simpa using all h.reverse (by simpa) (by simpa)
  clear none hh
  intro xs
  induction xs with
  | nil => intro _ _ _ _; rfl
  | cons e xs ih =>
    rw [List.reverse_cons]
    intro hx no
    have good : Good es xs.reverse := fun x mx => hx x (List.mem_append_left _ mx)
    have last : e ∈ es := hx e (by simp)
    have before : ¬ Opened es f xs.reverse := by
      rintro ⟨_,w,m⟩
      apply no
      refine ⟨hx,w,?_⟩
      rw [expected_cat]
      exact List.mem_append_left _ m
    cases how : f xs.reverse e with
    | issued w =>
      exfalso
      apply no
      exact ⟨hx,w,by simp [expected_cat,expected,how,View.observe]⟩
    | denied why written =>
      intro z hz
      exact (stable _ good e last why written how z hz).symm.trans (ih good before z hz)

/-- Only the length matters for this internal encoding of a finite index. -/
private def label (i : Nat) := String.ofList (List.replicate i 'u')

private theorem injective : Function.Injective label := by
  intro m n eq
  simpa [label] using congrArg (fun s : String => s.toList.length) eq

private theorem equal_index {xs : List Word} {a b : Word} (ma : a ∈ xs) (mb : b ∈ xs)
    (eq : xs.idxOf a = xs.idxOf b) : a = b := by
  have ha := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ma)
  have hb := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr mb)
  have same := congrArg (fun i : Nat => xs[i]?) eq
  simp only [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr ma),
    List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr mb),ha,hb] at same
  exact Option.some.inj same

theorem finite {r : List Word} (stable : Stable es f) (basis : Basis es f r) :
    Cover (mask es f) := by
  classical
  let all := [] :: r
  have pick : ∀ h, ∃ k ∈ all, EqualFuture es f (project es h) k := by
    intro h
    by_cases yes : Opened es f (project es h)
    · obtain ⟨k,mem,eq⟩ := basis.total _ yes
      exact ⟨k,List.mem_cons_of_mem _ mem,eq⟩
    · exact ⟨[],List.mem_cons_self,unopened stable (legal _ _) yes⟩
  let rep := fun h => Classical.choose (pick h)
  have repOK (h : Word) : rep h ∈ all ∧ EqualFuture es f (project es h) (rep h) :=
    Classical.choose_spec (pick h)
  refine ⟨(List.range all.length).map label,fun h => label (all.idxOf (rep h)),?_,?_⟩
  · intro h
    exact List.mem_map.mpr ⟨_,List.mem_range.mpr
      (List.idxOf_lt_length_iff.mpr (repOK h).1),rfl⟩
  · intro u v same
    have keys := equal_index (repOK u).1 (repOK v).1 (injective same)
    apply lift
    intro z hz
    rw [(repOK u).2 z hz,(repOK v).2 z hz,keys]

theorem realize_iff : Boundary.Fits es f ↔
    es.Nodup ∧ Opens es f ∧ Stable es f ∧ ∃ r, Basis es f r := by
  constructor
  · intro fits
    obtain ⟨nd,op,_,stable⟩ := (exact_boundary es f).mp fits
    exact ⟨nd,op,stability.mpr stable,representatives fits⟩
  · rintro ⟨nd,op,stable,r,basis⟩
    exact (exact_boundary es f).mpr ⟨nd,op,finite stable basis,stability.mp stable⟩

theorem budget_iff (k : Nat) :
    (∃ n, n ≤ k ∧ Uses es f n) ↔ es.Nodup ∧ Opens es f ∧ Stable es f ∧
      ∀ r, Separate es f r → r.length < k := by
  constructor
  · rintro ⟨n,lim,ok⟩
    have fits : Boundary.Fits es f := by
      obtain ⟨ss,ws,g,impl,_⟩ := ok
      exact ⟨ss,ws,g,impl⟩
    obtain ⟨nd,op,stable,_⟩ := realize_iff.mp fits
    exact ⟨nd,op,stable,fun _ sep => Nat.le_trans (lower sep ok) lim⟩
  · rintro ⟨nd,op,stable,bound⟩
    obtain ⟨r,basis⟩ := bounded_basis bound
    have fits := realize_iff.mpr ⟨nd,op,stable,r,basis⟩
    exact ⟨_,bound _ basis.toSeparate,upper fits basis⟩

#print axioms unopened
#print axioms realize_iff
#print axioms budget_iff
end Minimum
