import Fox.Migration.Cohort

/- A host may supply lists, whereas the cohort theorem assumes a total
   function. The trusted population is an independent input to this gate. -/
namespace Fox.Migration.Rows
open Cohort

/-- A trusted finite list of identifiers can be used as the key universe. -/
def roster (ids : List String) (distinct : ids.Nodup) : Roster {k // k ∈ ids} :=
  ⟨ids.attach,by
    have d : (ids.attach.map Subtype.val).Nodup := by simpa using distinct
    exact (List.pairwise_map.mp d).imp (fun ne eq => ne (congrArg Subtype.val eq)),
    by simp⟩

structure Batch (A : Type) where
  edition : Edition
  rows : List (String × A)

inductive Outcome (K A B : Type)
  | unchanged (current : Batch A)
  | installed (target : Live K B)

variable {K A B : Type} (r : Roster K) (name : K → String)

def read (b : Batch A) : Option (Live K A) :=
  if exactKeys : (r.keys.map name).Nodup ∧ (b.rows.map Prod.fst).Perm (r.keys.map name) then
    have present (k : K) : (b.rows.lookup (name k)).isSome := by
      have mem := exactKeys.2.symm.subset (List.mem_map_of_mem (f := name) (r.complete k))
      obtain ⟨pair,belongs,eq⟩ := List.mem_map.mp mem
      exact List.lookup_isSome_iff.mpr ⟨pair,belongs,by simp [eq]⟩
    some ⟨b.edition,fun k => (b.rows.lookup (name k)).get (present k)⟩
  else none

def Matches (b : Batch A) (s : Live K A) : Prop :=
  (r.keys.map name).Nodup ∧ (b.rows.map Prod.fst).Perm (r.keys.map name) ∧
  b.edition = s.edition ∧ ∀ k, b.rows.lookup (name k) = some (s.records k)

theorem read_iff (b : Batch A) (s : Live K A) :
    read r name b = some s ↔ Matches r name b s := by
  unfold read Matches
  split
  · rename_i h
    constructor
    · rintro eq
      cases eq
      exact ⟨h.1,h.2,rfl,fun _ => Option.eq_some_of_isSome _⟩
    · rintro ⟨_,_,ed,rows⟩
      cases s
      simp only [Option.some.injEq,Live.mk.injEq]
      refine ⟨ed,funext fun k => ?_⟩
      exact Option.some.inj ((Option.eq_some_of_isSome _).symm.trans (rows k))
  · rename_i bad
    exact ⟨fun h => (nomatch h), fun h => False.elim (bad ⟨h.1,h.2.1⟩)⟩

variable [DecidableEq A]

def install (reviewed current : Batch A) (p : Proposal K A B) : Outcome K A B :=
  match read r name reviewed, read r name current with
  | some a, some b =>
    match Cohort.install r a b p with
    | .activated out => .installed out
    | .retained _ => .unchanged current
  | _, _ => .unchanged current

theorem installed_iff (reviewed current : Batch A) (p : Proposal K A B) (out : Live K B) :
    install r name reviewed current p = .installed out ↔
      ∃ s, Matches r name reviewed s ∧ Matches r name current s ∧
        out.edition = p.target ∧ Valid s p out.records := by
  simp only [← read_iff]
  constructor
  · unfold install
    cases a : read r name reviewed with
    | none => simp
    | some ra =>
      cases b : read r name current with
      | none => simp
      | some rb =>
        cases h : Cohort.install r ra rb p with
        | retained => simp [h]
        | activated target =>
          simp [h]
          rintro rfl
          obtain ⟨same,ed,valid⟩ := (Cohort.install_iff ..).mp h
          exact ⟨same.symm,ed,same.symm ▸ valid⟩
  · rintro ⟨s,a,b,ed,valid⟩
    have go := (Cohort.install_iff r s s p out).mpr ⟨rfl,ed,valid⟩
    simp [install,a,b,go]

theorem unchanged_of_gap (reviewed current : Batch A) (p : Proposal K A B)
    (gap : read r name reviewed = none ∨ read r name current = none) :
    install r name reviewed current p = .unchanged current := by
  rcases gap with gap | gap
  · simp [install,gap]
  · cases h : read r name reviewed <;> simp [install,gap,h]

end Fox.Migration.Rows
