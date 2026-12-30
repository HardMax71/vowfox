import Std

/- A logical release, indexed by a fixed key universe. There is only
   one edition on each side and a different record type is allowed. -/
namespace Fox.Migration.Cohort

structure Edition where
  process : String
  number : Nat
  snapshot : String
  deriving DecidableEq

structure Roster (K : Type) where
  keys : List K
  distinct : keys.Nodup
  complete : ∀ k, k ∈ keys

structure Live (K A : Type) where
  edition : Edition
  records : K → A

inductive Release (K A B : Type)
  | retained (before : Live K A)
  | activated (after : Live K B)

inductive Verdict | pass | fail | unknown deriving DecidableEq

variable {K A B : Type}

structure Proposal (K A B : Type) where
  expected : Edition
  target : Edition
  convert : K → A → Option B
  localCheck : K → A → B → Verdict
  globalCheck : (K → A) → (K → B) → Verdict

def Valid (old : Live K A) (p : Proposal K A B) (next : K → B) :=
  old.edition = p.expected ∧
  p.target.process = old.edition.process ∧
  old.edition.number < p.target.number ∧
  (∀ k, p.convert k (old.records k) = some (next k)) ∧
  (∀ k, p.localCheck k (old.records k) (next k) = .pass) ∧
  p.globalCheck old.records next = .pass

/-- Absence, refusal and incomplete evidence all keep the original snapshot.
    The roster is used only to discharge finite universal checks. -/
def publish (roster : Roster K) (old : Live K A) (p : Proposal K A B) :
    Release K A B :=
  if old.edition = p.expected ∧ p.target.process = old.edition.process ∧
      old.edition.number < p.target.number then
    let row := fun k => p.convert k (old.records k)
    if all : ∀ k ∈ roster.keys, (row k).isSome then
      let next := fun k => (row k).get (all k (roster.complete k))
      if (∀ k ∈ roster.keys, p.localCheck k (old.records k) (next k) = .pass) ∧
          p.globalCheck old.records next = .pass then
        .activated ⟨p.target,next⟩
      else .retained old
    else .retained old
  else .retained old

theorem activated_iff (roster : Roster K) (old : Live K A) (p : Proposal K A B) (out : Live K B) :
    publish roster old p = .activated out ↔ out.edition = p.target ∧ Valid old p out.records := by
  constructor
  · intro eq
    unfold publish at eq
    split at eq
    · rename_i h
      dsimp only at eq
      split at eq
      · split at eq
        · rename_i checks
          cases eq
          exact ⟨rfl,h.1,h.2.1,h.2.2,fun _ => Option.eq_some_of_isSome _,
            fun k => checks.1 k (roster.complete k),checks.2⟩
        · contradiction
      · contradiction
    · contradiction
  · rcases out with ⟨ed,next⟩
    rintro ⟨rfl,version,process,later,existsRow,checks,global⟩
    have present : ∀ k ∈ roster.keys, (p.convert k (old.records k)).isSome := by
      intro k _
      simpa using congrArg Option.isSome (existsRow k)
    have retrieve : (fun k => (p.convert k (old.records k)).get
        (present k (roster.complete k))) = next :=
      funext fun k => Option.get_of_eq_some _ (existsRow k)
    unfold publish
    rw [ite_eq_left ⟨version,process,later⟩]
    dsimp only
    rw [dite_eq_left present]
    split
    · rw [retrieve]
    · rename_i blocked
      exfalso
      apply blocked
      constructor
      · intro k _
        rw [show (p.convert k (old.records k)).get (present k (roster.complete k)) = next k
          from congrFun retrieve k]
        exact checks k
      · rw [retrieve]
        exact global

theorem retained_iff (roster : Roster K) (old : Live K A) (p : Proposal K A B) :
    publish roster old p = .retained old ↔ ¬ ∃ next, Valid old p next := by
  constructor
  · rintro same ⟨next,ok⟩
    have activated := (activated_iff roster old p ⟨p.target,next⟩).mpr ⟨rfl,ok⟩
    rw [same] at activated
    contradiction
  · intro impossible
    cases h : publish roster old p with
    | activated out => exact False.elim (impossible ⟨_,((activated_iff _ _ _ _).mp h).2⟩)
    | retained before =>
      unfold publish at h
      split at h
      · dsimp only at h
        split at h
        · split at h <;> cases h
          rfl
        · cases h; rfl
      · cases h; rfl

theorem one_gap (roster : Roster K) (old : Live K A) (p : Proposal K A B)
    (k : K) (gap : p.convert k (old.records k) = none) :
    publish roster old p = .retained old := by
  apply (retained_iff ..).mpr
  rintro ⟨next,_,_,_,rows,_⟩
  have some := rows k
  rw [gap] at some
  contradiction

/- The same edition may have advanced since review. Compare the complete
   source value when accepting a previously inspected proposal. A host must
   supply a coherent current snapshot and protect its actual publication. -/
def install [DecidableEq A] (roster : Roster K) (reviewed current : Live K A)
    (p : Proposal K A B) : Release K A B :=
  if reviewed.edition = current.edition ∧
      ∀ k ∈ roster.keys, reviewed.records k = current.records k then
    publish roster current p
  else .retained current

theorem install_iff [DecidableEq A] (roster : Roster K) (reviewed current : Live K A)
    (p : Proposal K A B) (out : Live K B) :
    install roster reviewed current p = .activated out ↔
      reviewed = current ∧ out.edition = p.target ∧ Valid current p out.records := by
  unfold install
  split
  · rename_i same
    have rows := funext (fun k => same.2 k (roster.complete k))
    have eq : reviewed = current := by
      cases reviewed
      cases current
      simp only [Live.mk.injEq]
      exact ⟨same.1,rows⟩
    rw [activated_iff]
    exact ⟨fun h => ⟨eq,h⟩,fun h => h.2⟩
  · rename_i changed
    refine ⟨fun h => (nomatch h),?_⟩
    rintro ⟨rfl,_⟩
    exact False.elim (changed ⟨rfl,fun _ _ => rfl⟩)

theorem changed_row [DecidableEq A] (roster : Roster K) (reviewed current : Live K A)
    (p : Proposal K A B) (k : K) (changed : reviewed.records k ≠ current.records k) :
    install roster reviewed current p = .retained current := by
  exact ite_eq_right (fun h => changed (h.2 k (roster.complete k)))

end Fox.Migration.Cohort
