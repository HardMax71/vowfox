import Fox.CLI.Decision.Domain
import Fox.History.Tape

namespace Fox.CLI.Reply
open Recorded Nominal Core

variable {p : DecisionPolicy} {keys : Keys} {fs Γ : Fields} {ρ : Assignment}
  {m : Program} {s : Record}

-- Both sides of the lookup have the same names, including any shadowed
-- entries. Concatenation therefore works without a disjointness premise.
def Bindings (m : Program) (keys : Keys) :=
  List.Forall₂ (fun (f : String × String) (v : String × Int) =>
    f.1 = v.1 ∧ (m.types.lookup f.2 = some .key → Spelled keys v.2))

theorem bindings (prefixName : String) (h : Row m keys fs s.fields) :
    Bindings m keys (fs.resolved prefixName) (s.assignment prefixName) := by
  apply List.forall₂_map_left_iff.mpr
  apply List.forall₂_map_right_iff.mpr
  refine h.imp ?_
  rintro f v ⟨n,d,rfl,dom,_,spell⟩
  exact ⟨rfl,fun key => spell (Option.some.inj (dom.symm.trans key))⟩

private theorem value {k t} (h : Bindings m keys Γ ρ) (member : Γ.lookup k = some t) :
    ∃ n, ρ.lookup k = some n ∧ (m.types.lookup t = some .key → Spelled keys n) := by
  induction h with
  | nil => contradiction
  | @cons f v _ _ cell _ ih =>
    rw [List.lookup_cons] at member
    rw [List.lookup_cons,← cell.1]
    split at member
    · cases member
      exact ⟨_,rfl,cell.2⟩
    · exact ih member

private theorem key_type {a b} (ok : compatible m.toSchemaSet a b)
    (key : m.types.lookup b = some .key) : a = b := by
  simp [compatible,key,show (Domain.key == Domain.instant) = false by decide] at ok
  exact ok

private def Key (m : Program) : Kind → Prop
  | .test => False
  | .data ty => m.types.lookup ty = some .key

-- A key can only be read from a field or selected from two typed arms.
-- In particular, literal numbers and milliseconds cannot manufacture keys.
private theorem spelled {k x} (ok : Checked p) (env : Bindings p.program keys Γ ρ)
    (typed : Form p.program.toSchemaSet Γ k x) (key : Key p.program k) :
    Spelled keys (x.val ρ) := by
  induction typed with
  | field member =>
    obtain ⟨_,hit,found⟩ := value env member
    rw [Expr.val,hit,Option.getD_some]
    exact found key
  | num => exact (ok.layout.number key).elim
  | millis => exact (ok.layout.millis key).elim
  | specialise compat _ ih =>
    cases key_type compat key
    exact ih key
  | add compat _ _ _ _ | sub compat _ _ _ _ | scale _ compat _ _ | round _ _ compat _ _ =>
    cases key_type compat key
    exact (ok.layout.number key).elim
  | select _ _ _ _ left right =>
    rw [Expr.val]
    split
    · exact left key
    · exact right key
  | truth | neg | both | either | compare => contradiction

theorem produced {schema t} (ok : Checked p) (env : Bindings p.program keys Γ ρ)
    (typed : Output p.program.toSchemaSet Γ schema t)
    (fits : p.program.Fits schema (t.denote ρ))
    (unique : ∀ x ∈ schema, (x.2.map Prod.fst).Nodup) :
    ∃ fs, schema.lookup t.tag = some fs ∧ Row p.program keys fs (t.denote ρ).fields := by
  obtain ⟨fs,decl,terms⟩ := typed
  obtain ⟨xs,decl',names,valid⟩ := fits
  cases Option.some.inj (decl.symm.trans decl')
  have distinct := unique _ (Table.mem_of_lookup decl)
  rw [names] at distinct
  refine ⟨fs,decl,List.forall₂_map_right_iff.mpr ?_⟩
  apply List.forall₂_of_length_eq_of_get terms.length_eq
  intro i hi hj
  obtain ⟨same,form⟩ := terms.get hi hj
  obtain ⟨d,n,dom,field,inside⟩ := valid _ (List.get_mem fs ⟨i,hi⟩)
  have lookup := Table.lookup_of_mem
    (List.mem_map_of_mem (f := fun x : String × Term => (x.1,Expr.num (x.2.denote ρ)))
      (List.get_mem t.fields ⟨i,hj⟩)) distinct
  rw [same] at field
  cases Expr.num.inj (Option.some.inj (field.symm.trans lookup))
  refine ⟨_,d,by rw [same],dom,inside,fun key => ?_⟩
  rw [← Term.correct]
  exact spelled ok env form (dom.trans (congrArg some key))

-- The VC checks the invariant in a larger environment. Its value must
-- still hold after discarding all the preceding fields and the event.
theorem invariant {tail} (ok : Checked p) (decl : p.program.states.lookup s.tag = some fs)
    (row : Row p.program keys fs s.fields) :
    (p.program.inv s.tag).Holds (s.assignment "state" ++ tail) ↔
      (p.program.inv s.tag).holds (s.assignment "state") := by
  rw [Expr.holds_iff]
  unfold Expr.Holds
  apply iff_of_eq
  apply congrArg (· = (1 : Int))
  apply History.val_eq
  intro k hk
  have bound := (ok.layout.states _ (Table.mem_of_lookup decl)).2 k hk
  obtain ⟨_,found⟩ := Option.isSome_iff_exists.mp bound
  obtain ⟨_,hit,_⟩ := value (bindings "state" row) found
  rw [List.lookup_append,hit]
  rfl

end Fox.CLI.Reply
