import Fox.CLI.Decision.Proof

namespace Fox.CLI.Reply
open Lean (Json toJson)
open Recorded

variable {p : DecisionPolicy} {keys : Keys} {schema : Schema} {r : Record}

-- Output can fail only at a missing tag, field or key lookup.
def Writable (p : DecisionPolicy) (keys : Keys) (schema : Schema) (r : Record) : Prop :=
  ∃ fs, schema.lookup r.tag = some fs ∧ ∀ x ∈ r.fields, ∃ ty,
    fs.lookup x.1 = some ty ∧ (p.program.types.lookup ty = some .key → (keys.lookup (x.2.val [])).isSome)

theorem map_ok_iff {α β} {xs : List α} {f : α → Check β} :
    (∃ ys, xs.mapM f = .ok ys) ↔ ∀ x ∈ xs, ∃ y, f x = .ok y := by
  constructor
  · rintro ⟨_,ok⟩
    exact (Check.traversed ok).1
  · intro total
    induction xs with
    | nil => exact ⟨[],rfl⟩
    | cons x xs ih =>
      obtain ⟨y,h⟩ := total _ List.mem_cons_self
      obtain ⟨ys,rest⟩ := ih (fun a ha => total _ (List.mem_cons_of_mem _ ha))
      exact ⟨y :: ys,by rw [List.mapM_cons,h,rest]; rfl⟩

private theorem field_ok {fs tag} {x : String × Expr} :
    (∃ y, encodeField p.program p.types schema tag (fun v => keys.lookup v) fs x = .ok y) ↔
      ∃ ty, fs.lookup x.1 = some ty ∧
        (p.program.types.lookup ty = some .key → (keys.lookup (x.2.val [])).isSome) := by
  obtain ⟨name,expr⟩ := x
  cases h : fs.lookup name with
  | none => simp [encodeField,h]
  | some ty =>
    by_cases key : p.program.types.lookup ty = some .key
    · cases k : keys.lookup (expr.val []) <;> simp [encodeField,h,key,k,Pure.pure,Except.pure]
    · simp [encodeField,h,key,Pure.pure,Except.pure]

theorem writable_iff :
    (∃ j, encodeFieldsBy p.program p.types schema (fun v => keys.lookup v) r = .ok j) ↔
      Writable p keys schema r := by
  unfold encodeFieldsBy Writable
  cases h : schema.lookup r.tag with
  | none => simp
  | some fs =>
    simp only [Option.some.injEq,exists_eq_left']
    simp only [← field_ok (p := p) (schema := schema) (tag := r.tag),← map_ok_iff]
    cases r.fields.mapM (encodeField p.program p.types schema r.tag (fun v => keys.lookup v) fs) <;>
      simp [Bind.bind,Except.bind,Pure.pure,Except.pure]

-- A scalar has to survive its own public representation. In particular
-- a typed key can be in bounds without having a printable spelling.
def Scalar (p : DecisionPolicy) (keys : Keys) (tag name ty : String) (n : Int) : Prop :=
  ∃ d, p.program.types.lookup ty = some d ∧ d.Contains n ∧
    if d = .key then ∃ q, keys.lookup n = some q ∧ keyValue q = n ∧
      quotedKey s!"{tag}.{name}" ((q.drop 1).dropEnd 1).toString = .ok q
    else Codec.number name ty d ((codec p.types p.program).format ty) true
      (publicNumber p.types p.program.states tag name ty n) = .ok n

-- Require the declaration order, even when the JSON object sorts differently.
inductive Aligned (p : DecisionPolicy) (keys : Keys) (tag : String) (decl : Fields) :
    Fields → Values → Prop where
  | nil : Aligned p keys tag decl [] []
  | cons {name ty n fs vs} (found : decl.lookup name = some ty)
      (scalar : Scalar p keys tag name ty n) (rest : Aligned p keys tag decl fs vs) :
      Aligned p keys tag decl ((name,ty) :: fs) ((name,.num n) :: vs)

def Restorable (p : DecisionPolicy) (keys : Keys) (r : Record) : Prop :=
  ∃ fs, p.program.states.lookup r.tag = some fs ∧ (fs.map Prod.fst).Nodup ∧
    Aligned p keys r.tag fs fs r.fields ∧ (p.program.inv r.tag).holds (r.assignment "state")

private abbrev entry (p : DecisionPolicy) (keys : Keys) (tag : String) (decl : Fields) :=
  encodeField p.program p.types p.program.states tag (fun v => keys.lookup v) decl

private theorem Scalar.field {tag name ty n decl}
    (h : Scalar p keys tag name ty n) (found : List.lookup name decl = some ty) :
    ∃ j v, entry p keys tag decl (name,.num n) = .ok (name,j) ∧ v.number = n ∧
      ∀ raw : Json, raw.getObjVal? name = .ok j →
        Codec.AtField (codec p.types p.program) tag raw true (name,ty) v := by
  obtain ⟨d,dom,valid,h⟩ := h
  split at h
  · subst d
    obtain ⟨q,lookup,val,quoted⟩ := h
    refine ⟨.str ((q.drop 1).dropEnd 1).toString,⟨n,some q⟩,?_,rfl,fun _ got =>
      ⟨_,_,got,dom,?_,valid⟩⟩
    · simp [entry,encodeField,found,dom,lookup,Expr.val]; rfl
    · simp only [Codec.scalar,↓reduceIte,Json.getStr?,Bind.bind,Except.bind,Pure.pure,Except.pure,quoted,val]
  · rename_i notKey
    refine ⟨publicNumber p.types p.program.states tag name ty n,⟨n,none⟩,?_,rfl,
      fun _ got => ⟨_,_,got,dom,?_,valid⟩⟩
    · simp [entry,encodeField,found,dom,notKey,Expr.val]; rfl
    · simp [Codec.scalar,notKey,h,Bind.bind,Except.bind]; rfl

private theorem Aligned.write {tag decl fs vs} (h : Aligned p keys tag decl fs vs) :
    ∃ xs ws, vs.mapM (entry p keys tag decl) = .ok xs ∧ xs.map Prod.fst = fs.map Prod.fst ∧
      Codec.arguments fs ws = vs ∧ ∀ raw : Json, (∀ x ∈ xs, raw.getObjVal? x.1 = .ok x.2) →
        Codec.Reads (codec p.types p.program) tag raw true fs ws := by
  induction h with
  | nil => exact ⟨[],[],rfl,rfl,rfl,fun _ _ => trivial⟩
  | @cons name ty n fs vs found scalar _ ih =>
    obtain ⟨j,v,ok,val,one⟩ := scalar.field found
    obtain ⟨xs,ws,written,names,args,each⟩ := ih
    refine ⟨(name,j) :: xs,v :: ws,by rw [List.mapM_cons,ok,written]; rfl,
      by simp [names],?_,fun raw all => ⟨one _ (all _ List.mem_cons_self),
        each _ (fun x mem => all _ (List.mem_cons_of_mem _ mem))⟩⟩
    change (name,Expr.num v.number) :: Codec.arguments fs ws = _
    rw [val,args]

theorem Restorable.fields (h : Restorable p keys r) :
    ∃ j, encodeFields p.program p.types p.program.states keys r = .ok j ∧
      ∀ prior path, ∃ now, stateOf p.program p.types prior r.tag j path = .ok (r,now) := by
  obtain ⟨fs,decl,unique,aligned,inv⟩ := h
  obtain ⟨xs,ws,written,names,args,each⟩ := aligned.write
  have distinct : xs.Pairwise (fun a b => ¬ compare a.1 b.1 = .eq) := by
    rw [← names] at unique
    simpa [List.Nodup,List.pairwise_map,Std.compare_eq_iff_eq] using unique
  have read := each (Json.mkObj xs) (by
    rintro ⟨k,v⟩ mem
    rw [Json.mkObj,Json.getObjVal?,Std.TreeMap.Raw.get?_eq_getElem?,
      Std.TreeMap.Raw.getElem?_ofList_of_mem (Std.compare_eq_iff_eq.mpr rfl) distinct mem]
    rfl)
  have size := congrArg List.length names
  simp only [List.length_map] at size
  refine ⟨Json.mkObj xs,?_,fun prior path => ⟨Codec.added ws ++ prior,?_⟩⟩
  · unfold encodeFields encodeFieldsBy
    rw [decl]
    simp only [entry] at written
    simp [written,Bind.bind,Except.bind]; rfl
  · have decoded : decodeFields p.program p.types p.program.states r.tag (Json.mkObj xs)
        prior (path ++ ".fields") = .ok (r,Codec.added ws ++ prior) :=
      (Codec.read_iff (c := codec p.types p.program) (keys := prior) (raw := Json.mkObj xs)
        (path := some (path ++ ".fields")) (out := (r,Codec.added ws ++ prior))).mpr
        ⟨fs,_,ws,decl,rfl,(Std.TreeMap.Raw.size_ofList distinct).trans size,
          read,by rw [args]⟩
    simp [stateOf,decl,decoded,inv,Bind.bind,Except.bind]; rfl

end Fox.CLI.Reply
