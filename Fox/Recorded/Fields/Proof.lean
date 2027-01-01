import Fox.Recorded.Fields
import Fox.Decision.Traversal
import Fox.Equivalence.Alphabet
import Fox.Portable.FlowCheckpoint

namespace Fox.Recorded.Codec
open Lean (Json)
open Fox.Equivalence

-- A positional relation on declarations and typed arguments. JSON
-- members are selected by name, never by their place in an object.
def AtField (c : Codec) (port : String) (raw : Json) (text : Bool)
    (f : String × String) (v : Value) : Prop :=
  ∃ x d, raw.getObjVal? f.1 = .ok x ∧ c.domains.lookup f.2 = some d ∧
    scalar port f.1 f.2 d (c.format f.2) text x = .ok v ∧ d.Contains v.number

def Reads (c : Codec) (port : String) (raw : Json) (text : Bool) :
    Fields → List Value → Prop
  | [],[] => True
  | f :: fs,v :: vs => AtField c port raw text f v ∧ Reads c port raw text fs vs
  | _,_ => False

variable {c : Codec} {port : String} {raw : Json} {path : Option String} {text : Bool}
    {f : String × String} {v : Value} {fs : Fields} {vs : List Value}

private theorem mapError_ok {α} {r : Check α} {x} {g : String → String} :
    r.mapError g = .ok x ↔ r = .ok x := by cases r <;> simp [Except.mapError]

private theorem bounded {d : Domain} {n : Int} :
    (d.bounds (.num n)).holds [] ↔ d.Contains n := by
  exact Iff.trans beq_iff_eq (bounds_iff d (.num n) [])

theorem readField_iff : c.readField port raw path f = .ok v ↔ AtField c port raw path.isSome f v := by
  unfold readField
  rw [mapError_ok]
  obtain ⟨name,ty⟩ := f
  constructor
  · intro ok
    unfold field at ok
    obtain ⟨x,found,ok⟩ := Check.bind_ok ok
    dsimp only at ok
    split at ok
    · rename_i d dom
      obtain ⟨y,sc,ok⟩ := Check.bind_ok ok
      split at ok
      · rename_i inRange
        cases ok
        exact ⟨x,d,found,dom,sc,bounded.mp inRange⟩
      · contradiction
    · contradiction
  · rintro ⟨x,d,h,dom,sc,valid⟩
    simp only at h dom sc
    simp [field,h,dom,sc,bounded.mpr valid,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem fields_iff :
    fs.mapM (c.readField port raw path) = .ok vs ↔ Reads c port raw path.isSome fs vs := by
  induction fs generalizing vs with
  | nil => cases vs <;> simp [Reads,Pure.pure,Except.pure]
  | cons f fs ih =>
    rw [List.mapM_cons]
    constructor
    · intro ok
      obtain ⟨v,h,rest⟩ := Check.bind_ok ok
      obtain ⟨us,h',last⟩ := Check.bind_ok rest
      cases last
      exact ⟨readField_iff.mp h,ih.mp h'⟩
    · intro ok
      cases vs with
      | nil => contradiction
      | cons v vs =>
        obtain ⟨h,h'⟩ := ok
        rw [readField_iff.mpr h,ih.mpr h']
        rfl

theorem read_iff {keys schema out} :
    c.read keys schema port raw path = .ok out ↔
      ∃ fs obj vs, schema.lookup port = some fs ∧ raw.getObj? = .ok obj ∧
        obj.size = fs.length ∧ Reads c port raw path.isSome fs vs ∧
        out = (⟨port,arguments fs vs⟩,added vs ++ keys) := by
  constructor
  · intro ok
    unfold read at ok
    split at ok
    · rename_i fs found
      obtain ⟨obj,got,ok⟩ := Check.bind_ok ok
      dsimp only at ok
      split at ok
      · rename_i count
        obtain ⟨vs,each,ok⟩ := Check.bind_ok ok
        exact ⟨fs,obj,vs,found,mapError_ok.mp got,eq_of_beq count,fields_iff.mp each,
          (Except.ok.inj ok).symm⟩
      · split at ok
        · split at ok <;> contradiction
        · contradiction
    · contradiction
  · rintro ⟨fs,obj,vs,found,got,count,each,rfl⟩
    simp [read,found,got,count,fields_iff.mpr each,Bind.bind,Except.bind,
      Except.mapError,Pure.pure,Except.pure]

theorem Reads.order (h : Reads c port raw text fs vs) :
    (arguments fs vs).map Prod.fst = fs.map Prod.fst := by
  induction fs generalizing vs with
  | nil => simp [arguments]
  | cons f fs ih =>
    cases vs with
    | nil => contradiction
    | cons v vs => exact congrArg (f.1 :: ·) (ih h.2)

theorem Reads.valid {m : Program} {types}
    (h : Reads (codec types m) port raw text fs vs) (fin : finite (Ordinary.schema m fs)) :
    Flow.Payload.valid (fun _ => true) (Ordinary.schema m fs) (vs.map Value.number) := by
  induction fs generalizing vs with
  | nil => cases vs <;> first | rfl | contradiction
  | cons f fs ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨⟨_,d,_,dom,_,inRange⟩,rest⟩ := h
      change m.types.lookup f.2 = some d at dom
      simp only [Ordinary.schema,finite,List.map_cons,List.all_cons,dom,
        Option.get!_some,Bool.and_eq_true] at fin
      cases d
      case key => cases fin.1
      case instant => cases fin.1
      have tail := ih rest fin.2
      simp only [Ordinary.schema,List.map_cons,Flow.Payload.valid,dom,
        Option.get!_some,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨inRange,tail⟩


-- An object can be stored in a differently balanced tree. Equality of
-- its size and its member lookups is sufficient for the same result.
theorem Reads.congr {other : Json} (h : Reads c port raw text fs vs)
    (same : ∀ name, raw.getObjVal? name = other.getObjVal? name) :
    Reads c port other text fs vs := by
  induction fs generalizing vs with
  | nil => cases vs <;> exact h
  | cons f fs ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨⟨x,d,atName,dom,read,valid⟩,rest⟩ := h
      exact ⟨⟨x,d,(same _).symm.trans atName,dom,read,valid⟩,ih rest⟩

theorem reordered {keys schema out other l r}
    (a : raw.getObj? = .ok l) (b : Json.getObj? other = .ok r) (size : l.size = r.size)
    (same : ∀ name, raw.getObjVal? name = other.getObjVal? name)
    (ok : c.read keys schema port raw path = .ok out) :
    c.read keys schema port other path = .ok out := by
  obtain ⟨fs,obj,vs,found,h,count,read,rfl⟩ := read_iff.mp ok
  cases Except.ok.inj (a.symm.trans h)
  exact read_iff.mpr ⟨fs,r,vs,found,b,size.symm.trans count,read.congr same,rfl⟩

-- Signature equality compares literal data without source positions.
theorem lookup_literal (types : Table Node) (name : String) :
    (types.lookup name).map literal = (types.map fun (k,n) => (k,literal n)).lookup name := by
  rw [List.lookup_eq_findSome?,List.lookup_eq_findSome?,List.map_findSome?,List.findSome?_map]
  congr 1
  funext x
  cases x
  simp

-- It is legitimate to repeat a key in many records. All occurrences of
-- its numeric identity must name the same original string.
def Faithful (keys : Keys) : Prop :=
  ∀ p ∈ keys, Portable.Linked.keyName p.1 = some p.2

theorem Faithful.same {keys : Keys} (ok : Faithful keys) {n a b}
    (l : (n,a) ∈ keys) (r : (n,b) ∈ keys) : a = b :=
  Option.some.inj ((ok _ l).symm.trans (ok _ r))

theorem Faithful.lookup {keys : Keys} (ok : Faithful keys) {n q}
    (mem : (n,q) ∈ keys) : keys.lookup n = some q := by
  have found : (keys.lookup n).isSome := List.lookup_isSome_iff.mpr ⟨_,mem,by simp⟩
  generalize h : keys.lookup n = result at found ⊢
  cases result with
  | none => contradiction
  | some text =>
    obtain ⟨_,_,parts,_⟩ := List.lookup_eq_some_iff.mp h
    exact congrArg some (ok.same (by rw [parts]; simp) mem)

theorem key_identity {x y a b q r} (l : quotedKey a x = .ok q) (h : quotedKey b y = .ok r) :
    keyValue q = keyValue r ↔ x = y := by
  have eq : keyValue q = keyValue r → q = r := fun same =>
    Option.some.inj (by rw [← Portable.Linked.keyName_quoted l,same,Portable.Linked.keyName_quoted h])
  unfold quotedKey at l h
  split at l <;> try contradiction
  split at h <;> try contradiction
  cases l
  cases h
  constructor
  · intro same
    simpa using eq same
  · rintro rfl
    rfl

theorem AtField.key (ok : AtField c port raw text f v) (key : c.domains.lookup f.2 = some .key) :
    ∃ x s q, raw.getObjVal? f.1 = .ok x ∧ x.getStr? = .ok s ∧
      quotedKey s!"{port}.{f.1}" s = .ok q ∧ v = ⟨keyValue q,some q⟩ := by
  obtain ⟨x,d,member,dom,read,_⟩ := ok
  rw [key] at dom
  cases dom
  simp only [scalar,↓reduceIte] at read
  obtain ⟨s,str,read⟩ := Check.bind_ok read
  obtain ⟨q,quoted,read⟩ := Check.bind_ok read
  cases read
  exact ⟨x,s,q,member,str,quoted,rfl⟩

private theorem onlyKey {name ty d form x} (ok : scalar port name ty d form text x = .ok v)
    (someKey : v.quoted.isSome) : d = .key := by
  by_cases h : d = .key
  · exact h
  simp only [scalar,h,↓reduceIte] at ok
  obtain ⟨_,_,last⟩ := Check.bind_ok ok
  cases last
  contradiction

theorem Reads.faithful (ok : Reads c port raw text fs vs) : Faithful (added vs) := by
  induction fs generalizing vs with
  | nil => cases vs <;> first | contradiction | simp [Faithful,added]
  | cons f fs ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨one,rest⟩ := ok
      intro p mem
      simp only [added,List.mem_reverse,List.mem_filterMap,List.mem_cons] at mem
      obtain ⟨z,rfl | tail,found⟩ := mem
      · obtain ⟨q,h,rfl⟩ := Option.map_eq_some_iff.mp found
        have key : c.domains.lookup f.2 = some .key := by
          obtain ⟨_,_,_,dom,read,_⟩ := one
          exact dom.trans (congrArg some (onlyKey read (by simp [h])))
        obtain ⟨_,_,_,_,_,valid,rfl⟩ := one.key key
        cases h
        exact Portable.Linked.keyName_quoted valid
      · exact ih rest p (List.mem_reverse.mpr (List.mem_filterMap.mpr ⟨z,tail,found⟩))

theorem faithful {keys schema out} (ok : c.read keys schema port raw path = .ok out)
    (prior : Faithful keys) : Faithful out.2 := by
  obtain ⟨_,_,_,_,_,_,each,rfl⟩ := read_iff.mp ok
  exact fun p h => (List.mem_append.mp h).elim (each.faithful p) (prior p)


-- Look up a declared name, including when another field has the same
-- type. Following the first match needs no uniqueness assumption here.
theorem Reads.lookup {name ty} (h : Reads c port raw text fs vs)
    (member : fs.lookup name = some ty) :
    ∃ v ∈ vs, AtField c port raw text (name,ty) v ∧
      (arguments fs vs).lookup name = some (.num v.number) := by
  induction fs generalizing vs with
  | nil => contradiction
  | cons field fs ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨one,rest⟩ := h
      rw [List.lookup_cons] at member
      simp only [arguments,List.zipWith_cons_cons,List.lookup_cons]
      cases eq : name == field.1 with
      | true =>
        rw [eq] at member
        cases member
        rw [eq_of_beq eq]
        exact ⟨v,.head _,one,rfl⟩
      | false =>
        rw [eq] at member
        obtain ⟨value,mem,proof,got⟩ := ih rest member
        exact ⟨value,.tail _ mem,proof,got⟩

theorem read_key {keys schema out name ty} (ok : c.read keys schema port raw path = .ok out)
    (prior : Faithful keys) (declared : schema.lookup port = some fs)
    (member : fs.lookup name = some ty) (kind : c.domains.lookup ty = some .key) :
    ∃ s q, raw.getObjVal? name = .ok (.str s) ∧ quotedKey s!"{port}.{name}" s = .ok q ∧
      out.1.fields.lookup name = some (.num (keyValue q)) ∧ out.2.lookup (keyValue q) = some q := by
  have good := faithful ok prior
  obtain ⟨fields,_,vs,found,_,_,each,rfl⟩ := read_iff.mp ok
  cases Option.some.inj (declared.symm.trans found)
  obtain ⟨v,mem,h,got⟩ := each.lookup member
  obtain ⟨x,s,q,source,str,valid,rfl⟩ := h.key kind
  have identity : x = Json.str s := by
    cases x <;> simp [Json.getStr?,Pure.pure,Except.pure] at str ⊢
    exact str
  refine ⟨s,q,identity ▸ source,valid,got,good.lookup ?_⟩
  apply List.mem_append_left
  exact List.mem_reverse.mpr (List.mem_filterMap.mpr ⟨_,mem,rfl⟩)

end Fox.Recorded.Codec
