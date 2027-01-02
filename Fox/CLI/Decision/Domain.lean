import Fox.CLI.Decision.Scalars
import Fox.Decision.Routes

namespace Fox.CLI.Reply
open Recorded

structure Layout (m : Program) (types : Table Node) : Prop where
  number : m.types.lookup "" ≠ some .key
  millis : m.types.lookup "ms" ≠ some .key
  internal : m.events.lookup "after" = none
  undo : m.runtime.canUndo ∨ ∀ r ∈ m.routes, r.reversible = false
  formats : ∀ x ∈ m.types, formatAgrees types x.1 x.2
  sinks : ∀ x ∈ m.sinks, (x.2.map Prod.fst).Nodup
  states : ∀ x ∈ m.states, (x.2.map Prod.fst).Nodup ∧
    ∀ k ∈ (m.inv x.1).names, ((x.2.resolved "state").lookup k).isSome

theorem layout_ok {m types} (ok : layout m types) : Layout m types := by
  simp only [layout,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,
    Option.isNone_iff_eq_none,Bool.not_eq_true',and_assoc] at ok
  obtain ⟨num,ms,after,undo,formats,sinks,states⟩ := ok
  exact ⟨num,ms,after,undo,formats,sinks,states⟩

theorem ordinary_ok {p q : DecisionPolicy} (ok : p.ordinary = .ok q) :
    p = q ∧ Layout p.program p.types := by
  unfold DecisionPolicy.ordinary at ok
  split at ok
  · exact ⟨Except.ok.inj ok,layout_ok (by assumption)⟩
  · contradiction

-- The policy evidence is independent of every request, age and history.
structure Checked (p : DecisionPolicy) : Prop where
  machine : p.machine = p.program.runtime
  correct : Correct p.program
  routing : Nominal.Routing p.program
  layout : Layout p.program p.types

variable {p : DecisionPolicy} {keys : Keys} {fs : Fields} {vs : Values}

private theorem scalar {tag name ty n d} (ok : Checked p) (prior : Codec.Faithful keys)
    (state : p.program.states.lookup tag = some fs) (field : fs.lookup name = some ty)
    (dom : p.program.types.lookup ty = some d) (valid : d.Contains n)
    (key : d = .key → Spelled keys n) : Scalar p keys tag name ty n := by
  by_cases isKey : d = .key
  · subst d
    obtain ⟨path,text,q,accepted,rfl,mem⟩ := key rfl
    refine Scalar.key (text := text) dom ?_ (prior.lookup mem)
    unfold quotedKey at *
    split at accepted
    · split
      · exact accepted
      · contradiction
    · contradiction
  have pos : 0 ≤ n := by cases d <;> simp [Domain.Contains] at * <;> omega
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le pos
  have fmt : formatAgrees p.types ty d :=
    ok.layout.formats _ (Table.mem_of_lookup dom)
  unfold formatAgrees at fmt
  split at fmt
  · rename_i flag
    subst ty
    simp only [Bool.and_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none] at fmt
    obtain ⟨rfl,plain⟩ := fmt
    simp only [Domain.Contains] at valid
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact Scalar.boolean false dom plain
    · exact Scalar.boolean true dom plain
  rename_i notBool
  split at fmt
  · exact Scalar.whole dom valid (by assumption) isKey notBool
  rename_i node known
  split at fmt
  · rename_i labels
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.isEmpty_eq_false_iff] at fmt
    obtain ⟨⟨unique,nonempty⟩,rfl⟩ := fmt
    apply Scalar.choice dom valid isKey notBool state field known labels unique
    have := List.length_pos_iff.mpr nonempty
    simp only [Domain.Contains] at valid
    omega
  rename_i numeric
  split at fmt
  · rename_i lo hi low high
    simp only [Bool.and_eq_true,decide_eq_true_eq] at fmt
    exact Scalar.decimal dom valid isKey notBool state field known (Bool.eq_false_iff.mpr numeric)
      low fmt.1.1
  · contradiction

theorem aligned {tag decl} (ok : Checked p) (prior : Codec.Faithful keys)
    (state : p.program.states.lookup tag = some decl) (row : Row p.program keys fs vs)
    (sub : fs ⊆ decl) : Aligned p keys tag decl fs vs := by
  have unique := (ok.layout.states _ (Table.mem_of_lookup state)).1
  induction row with
  | nil => exact .nil
  | @cons f v fs vs cell _ ih =>
    obtain ⟨n,d,rfl,dom,valid,key⟩ := cell
    have field := Table.lookup_of_mem (sub List.mem_cons_self) unique
    exact .cons field (scalar ok prior state field dom valid key) (ih (List.Subset.trans (List.subset_cons_self ..) sub))

theorem writable {schema r} (decl : schema.lookup r.tag = some fs)
    (unique : (fs.map Prod.fst).Nodup) (row : Row p.program keys fs r.fields) :
    Writable p keys schema r := by
  refine ⟨fs,decl,?_⟩
  suffices ∀ xs vs, Row p.program keys xs vs → xs ⊆ fs →
      ∀ x ∈ vs, ∃ ty, fs.lookup x.1 = some ty ∧
        (p.program.types.lookup ty = some .key → (keys.lookup (x.2.val [])).isSome) from
    this _ _ row (List.Subset.refl _)
  intro xs vs rows
  induction rows with
  | nil => simp
  | cons cell _ ih =>
    intro sub x mem
    rcases List.mem_cons.mp mem with rfl | tail
    · obtain ⟨n,d,rfl,dom,_,spell⟩ := cell
      refine ⟨_,Table.lookup_of_mem (sub List.mem_cons_self) unique,fun key => ?_⟩
      obtain ⟨_,_,q,_,_,found⟩ := spell (Option.some.inj (dom.symm.trans key))
      exact List.lookup_isSome_iff.mpr ⟨_,found,by simp [Expr.val]⟩
    · exact ih (List.Subset.trans (List.subset_cons_self ..) sub) x tail

end Fox.CLI.Reply
