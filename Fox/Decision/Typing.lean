import Fox.Decision.Denotation
import Fox.Decision.Traversal

/- A proposition on the existing expression tree. The context contains
   resolved field names. A blank name is an uncommitted number literal.
   The judgement covers canonical terms after nominal resolution. -/
namespace Fox

-- Source lookup uses state.n, but substitution and evaluation use state_n.
def Fields.resolved (fs : Fields) (p : String) : Fields :=
  fs.map fun (f,t) => (p ++ "_" ++ f,t)

namespace Nominal
open Core

inductive Kind where
  | data (name : String)
  | test

inductive Form (m : SchemaSet) (Γ : Fields) : Kind → Expr → Prop where
  | field {x t} : Γ.lookup x = some t → Form m Γ (.data t) (.var x)
  | num (i : Int) : Form m Γ (.data "") (.num i)
  | millis (i : Int) : Form m Γ (.data "ms") (.num i)
  | specialise {s t x} : compatible m s t → Form m Γ (.data s) x → Form m Γ (.data t) x
  | add {t x y} : compatible m "" t → Form m Γ (.data t) x → Form m Γ (.data t) y →
      Form m Γ (.data t) (.op .add x y)
  | sub {t x y} : compatible m "" t → Form m Γ (.data t) x → Form m Γ (.data t) y →
      Form m Γ (.data t) (.op .sub x y)
  | scale {t x} (n : Nat) : compatible m "" t → Form m Γ (.data t) x →
      Form m Γ (.data t) (.op .mul x (.num (.ofNat n)))
  | round {t x} (mode : Rounding) (n : Nat) : compatible m "" t → Form m Γ (.data t) x →
      Form m Γ (.data t) (.op (.round mode) x (.num (.ofNat (n+1))))
  | select {t p x y} : Form m Γ .test p → Form m Γ (.data t) x → Form m Γ (.data t) y →
      Form m Γ (.data t) (.choose p x y)
  | truth (b) : Form m Γ .test (.truth b)
  | neg {p} : Form m Γ .test p → Form m Γ .test p.not'
  | both {p q} : Form m Γ .test p → Form m Γ .test q → Form m Γ .test (.op .both p q)
  | either {p q} : Form m Γ .test p → Form m Γ .test q → Form m Γ .test (.op .either p q)
  | compare {t x y} (op : Comparison) : t ≠ "ms" →
      (m.types.lookup t = some .key → op.requiresOrder = false) →
      Form m Γ (.data t) x → Form m Γ (.data t) y → Form m Γ .test (.op (.cmp op) x y)

-- Substitution is simultaneous. A missing entry leaves the old name in
-- scope. With duplicate keys only the first entry participates.
def Fits (m : SchemaSet) (Γ Δ : Fields) (σ : Values) : Prop :=
  ∀ x t, Γ.lookup x = some t → Form m Δ (.data t) ((σ.lookup x).getD (.var x))

variable {m : SchemaSet} {Γ Δ : Fields} {σ : Values} {k : Kind} {e : Expr}

theorem Form.subst (h : Form m Γ k e) (hs : Fits m Γ Δ σ) : Form m Δ k (e.subst σ) := by
  induction h with
  | field h => exact hs _ _ h
  | num i => exact .num i
  | millis i => exact .millis i
  | specialise h _ ih => exact .specialise h ih
  | add h _ _ a b => exact .add h a b
  | sub h _ _ a b => exact .sub h a b
  | scale n h _ a => exact .scale n h a
  | round mode n h _ a => exact .round mode n h a
  | select _ _ _ p a b => exact .select p a b
  | truth b => exact .truth b
  | neg _ a => exact .neg a
  | both _ _ a b => exact .both a b
  | either _ _ a b => exact .either a b
  | compare op t h _ _ a b => exact .compare op t h a b

-- Boolean fields have already been lowered to numeric storage. The
-- reader reserves "Bool" for tests, including the test under a conditional.
def kind (t : String) : Kind := if t = "Bool" then .test else .data t

def Typed (m : SchemaSet) (Γ : Fields) (args : Env) : Prop :=
  ∀ f x t, args.lookup f = some (x,t) → Form m Γ (kind t) x

-- The external name state.n and the expression variable state_n are
-- generated together. Both lookups must pick the same occurrence.
theorem typed_scope (m : SchemaSet) (p : String) (fs : Fields)
    (stored : ∀ f, (f,"Bool") ∉ fs) :
    Typed m (fs.resolved p) (scope p fs) := by
  intro key x t h
  obtain ⟨_,_,parts,_⟩ := List.lookup_eq_some_iff.mp h
  have mem : (key,x,t) ∈ scope p fs := by rw [parts]; simp
  obtain ⟨⟨f,_⟩,member,eq⟩ := List.mem_map.mp mem
  cases eq
  have nt : t ≠ "Bool" := by rintro rfl; exact stored f member
  rw [kind,ite_eq_right nt]
  apply Form.field
  suffices (fs.resolved p).lookup (p ++ "_" ++ f) =
      ((scope p fs).lookup (p ++ "." ++ f)).map Prod.snd by rw [this,h]; rfl
  unfold scope Fields.resolved
  rw [List.lookup_eq_findSome?,List.findSome?_map,List.lookup_eq_findSome?,
      List.findSome?_map,List.map_findSome?]
  congr 1
  funext pair
  simp [Function.comp_def,apply_ite (Option.map Prod.snd),String.append_right_inj]

def Readable : Kind → Expr → Prop
  | .test, e => ∃ g, Guard.read e = .ok g ∧ g.compile = e
  | .data _, e => ∃ t, Term.read e = .ok t ∧ t.compile = e

theorem Form.readable (h : Form m Γ k e) : Readable k e := by
  induction h with
  | field _ => exact ⟨.field _, rfl, rfl⟩
  | num i | millis i => exact ⟨.literal i, rfl, rfl⟩
  | specialise _ _ ih => exact ih
  | truth b => exact ⟨.truth b, rfl, rfl⟩
  | add _ _ _ a b | sub _ _ _ a b | select _ _ _ _ a b =>
    obtain ⟨x,hx,rfl⟩ := a
    obtain ⟨y,hy,rfl⟩ := b
    simp [Readable, bind, Except.bind, pure, Except.pure, Term.read, hx, hy, Term.compile]
  | scale n _ _ a =>
    obtain ⟨x,hx,rfl⟩ := a
    exact ⟨.scale x n, by rw [Term.read,hx]; rfl, rfl⟩
  | round mode n _ _ a =>
    obtain ⟨x,hx,rfl⟩ := a
    exact ⟨.round mode x (n+1), by rw [Term.read,hx]; rfl, rfl⟩
  | neg _ a =>
    obtain ⟨x,hx,rfl⟩ := a
    exact ⟨.neg x, by rw [Expr.not',Guard.read,hx]; rfl, rfl⟩
  | both _ _ a b | either _ _ a b =>
    obtain ⟨x,hx,rfl⟩ := a
    obtain ⟨y,hy,rfl⟩ := b
    simp [Readable, bind, Except.bind, pure, Except.pure, Guard.read, hx, hy, Guard.compile]
  | compare op _ _ _ _ a b =>
    obtain ⟨x,hx,rfl⟩ := a
    obtain ⟨y,hy,rfl⟩ := b
    exact ⟨.compare op x y, by rw [Guard.read,hx,hy]; rfl, rfl⟩

end Nominal

-- Each replacement comes from the first matching argument with its
-- original nominal type. A variable outside the schema is unchanged.
theorem Fields.bound_substitution {fs : Fields} {m n tag args vs}
    (ok : Fields.bind fs m n tag args = .ok vs) (p k : String) :
    match (fs.resolved p).lookup k with
    | none => replaceFields p vs (.var k) = .var k
    | some t => ∃ f ty, k = p ++ "_" ++ f ∧
        args.lookup f = some (replaceFields p vs (.var k),ty) ∧ ty ≠ "Bool" ∧ compatible m ty t := by
  unfold Fields.bind at ok
  induction fs generalizing vs with
  | nil => cases ok; rfl
  | cons ft fs ih =>
    obtain ⟨f,t⟩ := ft
    rw [List.mapM_cons] at ok
    obtain ⟨v,h,rest⟩ := Check.bind_ok ok
    obtain ⟨tail,ht,end'⟩ := Check.bind_ok rest
    cases end'
    cases ha : args.lookup f with
    | none => simp [lookup,ha,Bind.bind,Except.bind] at h
    | some a =>
      obtain ⟨x,ty⟩ := a
      simp [lookup,ha,Bind.bind,Except.bind,Pure.pure,Except.pure] at h
      obtain ⟨_,check,h⟩ := Check.bind_ok h
      cases h
      have valid := Check.ensured check
      simp only [Bool.and_eq_true,bne_iff_ne] at valid
      by_cases eq : k = p ++ "_" ++ f
      · subst k
        simp only [Fields.resolved,List.map_cons,List.lookup_cons_self]
        exact ⟨f,ty,rfl,by simpa [replaceFields,Expr.subst] using ha,valid⟩
      · simp only [Fields.resolved,replaceFields,Expr.subst,List.map_cons,List.lookup_cons,beq_eq_false_iff_ne.mpr eq]
        exact ih ht

namespace Nominal

-- Output fields shadow the caller's names. A typed argument is evaluated
-- in the caller's scope, even when it mentions another field being replaced.
theorem Form.replaceFields {m : SchemaSet} {fs Δ : Fields} {p : String}
    {n tag args vs k e} (bound : Fields.bind fs m n tag args = .ok vs)
    (typed : Typed m Δ args)
    (h : Form m (fs.resolved p ++ Δ) k e) :
    Form m Δ k (Fox.replaceFields p vs e) := by
  apply h.subst
  intro name ty ht
  change Form m Δ _ (Fox.replaceFields p vs (.var name))
  rw [List.lookup_append] at ht
  have found := Fields.bound_substitution bound p name
  cases hf : (fs.resolved p).lookup name with
  | none =>
    rw [hf] at ht found
    dsimp only at found
    rw [found]
    exact .field ht
  | some t =>
    rw [hf] at ht found
    cases Option.some.inj ht
    obtain ⟨f,s,_,origin,data,fit⟩ := found
    exact .specialise fit (by simpa [kind,data] using typed f _ s origin)

end Nominal
end Fox
