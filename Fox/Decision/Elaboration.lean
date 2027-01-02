import Fox.Decision.Typing

/- The expression reader consumes well-typed bindings. Its result has
   the reported sort, including the nominal name of a data expression.
   Tags only choose a truth value and never enter the binding table. -/
namespace Fox.Nominal

variable {m : SchemaSet} {Γ : Fields} {env : Env} {n : Node} {x y : Expr} {a b t : String}

theorem Typed.lookup (ht : Typed m Γ env) {key} (h : Fox.lookup n env key = .ok (x,t)) :
    Form m Γ (kind t) x := by
  cases eq : env.lookup key <;> simp [Fox.lookup,eq] at h
  cases h
  exact ht _ _ _ eq

theorem Typed.append {more : Env} (ha : Typed m Γ env) (hb : Typed m Γ more) :
    Typed m Γ (env ++ more) := by
  intro f y u h
  rw [List.lookup_append] at h
  cases eq : env.lookup f with
  | none => rw [eq] at h; exact hb _ _ _ h
  | some v => rw [eq] at h; exact ha _ _ _ (eq.trans h)

theorem Typed.insert {more : Env} {name} (ht : Typed m Γ env)
    (ok : Fox.insert n env name (x,t) = .ok more) (value : Form m Γ (kind t) x) :
    Typed m Γ more := by
  rw [Check.inserted ok]
  apply ht.append
  intro f y u h
  simp only [List.lookup_cons,List.lookup_nil] at h
  split at h
  · cases h; exact value
  · contradiction

private theorem common {msg}
    (ok : Expression.commonType m n a b msg = .ok t) :
    compatible m a t ∧ compatible m b t := by
  unfold Expression.commonType at ok
  split at ok
  · cases ok; exact ⟨by assumption,by simp [compatible]⟩
  split at ok
  · cases ok; exact ⟨by simp [compatible],by assumption⟩
  contradiction

-- A data operand can specialise to a named type. The reserved predicate
-- sort never participates in that conversion.
private theorem data_iff (reserved : m.types.lookup "Bool" = none)
    (fit : compatible m a t) : a ≠ "Bool" ↔ t ≠ "Bool" := by
  by_cases ha : a = "Bool"
  · subst a; simp [compatible] at fit; exact fit ▸ Iff.rfl
  by_cases ht : t = "Bool"
  · subst t; simp [compatible,reserved,ha] at fit
  simp [ha,ht]

private theorem Form.asData (h : Form m Γ (kind a) x) (reserved : m.types.lookup "Bool" = none)
    (fit : compatible m a t) (data : t ≠ "Bool") : Form m Γ (.data t) x := by
  rw [kind,ite_eq_right ((data_iff reserved fit).mpr data)] at h
  exact .specialise fit h

private theorem divisor {q d} (h : division n = .ok (q,d)) : 0 < d := by
  unfold division at h
  obtain ⟨_,_,h⟩ := Check.bind_ok h
  split at h
  · obtain ⟨_,pos,h⟩ := Check.bind_ok h
    cases h
    simpa using Check.ensured pos
  contradiction

private def Sound (m : SchemaSet) (Γ : Fields) (read : Node → Check (Expr × String)) :=
  ∀ {n x t}, read n = .ok (x,t) → Form m Γ (kind t) x

private theorem atom {read} (reserved : m.types.lookup "Bool" = none)
    (ht : Typed m Γ env) (ih : Sound m Γ read) : Sound m Γ (Expression.atom m env read) := by
  intro n x t ok
  unfold Expression.atom at ok
  dsimp only at ok
  split at ok
  · exact ih (by simpa using ok)
  split at ok
  · obtain ⟨⟨q,d⟩,div,ok⟩ := Check.bind_ok ok
    obtain ⟨⟨v,u⟩,got,ok⟩ := Check.bind_ok ok
    obtain ⟨_,num,ok⟩ := Check.bind_ok ok
    cases ok
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (divisor div))
    have data := (data_iff reserved (Check.ensured num)).mp (by decide)
    rw [kind,ite_eq_right data]
    have typed := ih got
    rw [kind,ite_eq_right data] at typed
    exact .round _ k (Check.ensured num) typed
  split at ok
  · obtain ⟨⟨p,pt⟩,test,ok⟩ := Check.bind_ok ok
    obtain ⟨⟨l,a⟩,left,ok⟩ := Check.bind_ok ok
    obtain ⟨⟨r,b⟩,right,ok⟩ := Check.bind_ok ok
    obtain ⟨_,check,ok⟩ := Check.bind_ok ok
    obtain ⟨u,unify,ok⟩ := Check.bind_ok ok
    cases ok
    have checks := Check.ensured check
    simp at checks
    obtain ⟨rfl,ne⟩ := checks
    obtain ⟨ft,gt⟩ := common unify
    have data := (data_iff reserved ft).mp ne
    rw [kind,ite_eq_right data]
    exact .select (ih test) ((ih left).asData reserved ft data) ((ih right).asData reserved gt data)
  split at ok
  · cases ok; exact .num _
  repeat' split at ok
  all_goals first
    | (cases ok; exact .millis _)
    | (cases ok; exact .truth _)
    | (obtain ⟨_,_,ok⟩ := Check.bind_ok ok; exact ht.lookup ok)

-- The left operand is the accumulated result of all earlier operators.
private theorem step {read i} (reserved : m.types.lookup "Bool" = none)
    (ih : Sound m Γ read) (left : Form m Γ (kind a) x)
    (ok : Expression.step m read n i (x,a) = .ok (y,t)) : Form m Γ (kind t) y := by
  unfold Expression.step at ok
  obtain ⟨_,_,ok⟩ := Check.bind_ok ok
  dsimp only at ok
  split at ok
  · obtain ⟨_,num,ok⟩ := Check.bind_ok ok
    split at ok
    · cases ok
      have data := (data_iff reserved (Check.ensured num)).mp (by decide)
      rw [kind,ite_eq_right data] at left ⊢
      exact .scale _ (Check.ensured num) left
    contradiction
  obtain ⟨⟨r,b⟩,got,ok⟩ := Check.bind_ok ok
  have right := ih got
  dsimp only at ok
  split at ok
  · obtain ⟨_,both,ok⟩ := Check.bind_ok ok
    have checks := Check.ensured both
    simp at checks
    obtain ⟨rfl,rfl⟩ := checks
    cases ok
    split
    · unfold Expr.disj
      split
      · exact right
      split
      · exact .neg left
      exact .either (.neg left) right
    split
    · exact .both left right
    exact .either left right
  obtain ⟨u,unify,ok⟩ := Check.bind_ok ok
  obtain ⟨_,data,ok⟩ := Check.bind_ok ok
  have ne : u ≠ "Bool" := by simpa using Check.ensured data
  obtain ⟨fit,fit'⟩ := common unify
  have l := left.asData reserved fit ne
  have r := right.asData reserved fit' ne
  split at ok
  · obtain ⟨_,num,ok⟩ := Check.bind_ok ok
    cases ok
    rw [kind,ite_eq_right ne]
    split
    · exact .add (Check.ensured num) l r
    exact .sub (Check.ensured num) l r
  obtain ⟨_,ms,ok⟩ := Check.bind_ok ok
  obtain ⟨op,_,ok⟩ := Check.bind_ok ok
  obtain ⟨_,order,ok⟩ := Check.bind_ok ok
  cases ok
  apply Form.compare op _ _ l r
  · simpa using Check.ensured ms
  · intro key
    simpa [key, show (some Domain.key != some Domain.key) = false from rfl] using Check.ensured order

-- Structural recursion handles nested expressions. The range lemma
-- turns the actual operator loop into a list traversal with the same order.
theorem expression_typed {tags : Table String} (reserved : m.types.lookup "Bool" = none)
    (ht : Typed m Γ env) (ok : expression m env n tags = .ok (x,t)) :
    Form m Γ (kind t) x := by
  unfold expression at ok
  suffices ∀ fuel, Sound m Γ (Expression.read fuel m env tags) from this _ ok
  intro fuel
  clear ok
  induction fuel with
  | zero => intro n x t h; contradiction
  | succ fuel ih =>
    intro n x t ok
    rw [Expression.read] at ok
    dsimp only at ok
    split at ok
    · exact atom reserved ht ih (by simpa using ok)
    split at ok
    · obtain ⟨⟨a,u⟩,got,ok⟩ := Check.bind_ok ok
      obtain ⟨_,check,ok⟩ := Check.bind_ok ok
      have ubool : u = "Bool" := beq_iff_eq.mp (Check.ensured check)
      subst u
      cases ok
      exact .neg (ih got)
    split at ok
    · obtain ⟨_,_,ok⟩ := Check.bind_ok ok
      obtain ⟨_,_,ok⟩ := Check.bind_ok ok
      cases ok; exact .truth _
    obtain ⟨⟨l,u⟩,got,ok⟩ := Check.bind_ok ok
    have left := ih got
    simp only [bind_pure,Std.Legacy.Range.forIn_eq_forIn_range'] at ok
    apply Check.loop (fun v => Form m Γ (kind v.2) v.1) left ok
    intro i v result prior item
    obtain ⟨⟨r,b⟩,op,item⟩ := Check.bind_ok item
    cases item
    exact step reserved ih prior op

theorem predicate_typed {tags : Table String} (reserved : m.types.lookup "Bool" = none)
    (ht : Typed m Γ env) (ok : predicate m env n tags = .ok x) :
    Form m Γ .test x := by
  unfold predicate at ok
  obtain ⟨⟨a,u⟩,got,ok⟩ := Check.bind_ok ok
  obtain ⟨_,check,ok⟩ := Check.bind_ok ok
  have ubool : u = "Bool" := beq_iff_eq.mp (Check.ensured check)
  subst u
  cases ok
  exact expression_typed reserved ht got

-- Each right hand side is checked in the caller's environment. A shorthand
-- argument reads its name there, while a computed argument uses expression.
theorem Typed.construct {m : SchemaSet} {schema : Schema} {env fixed : Env} {n : Node}
    {r : Record} {Δ : Fields}
    {tags : Table String} (ok : Fox.construct m schema env fixed n tags = .ok r)
    (reserved : m.types.lookup "Bool" = none)
    (inputs : Typed m Δ env) (base : Typed m Δ fixed) :
    ∃ fs args, schema.lookup r.tag = some fs ∧ Typed m Δ args ∧
        Fields.bind fs m n r.tag args = .ok r.fields := by
  unfold Fox.construct at ok
  obtain ⟨fs,decl,body⟩ := Check.bind_ok ok
  obtain ⟨args,loop,next⟩ := Check.bind_ok body
  obtain ⟨_,_,last⟩ := Check.bind_ok next
  obtain ⟨vs,bound,finished⟩ := Check.bind_ok last
  cases finished
  refine ⟨fs,args,?_,?_,bound⟩
  · dsimp only
    cases hs : schema.lookup (n.arg 0).text <;> simp [Fox.lookup,hs] at decl
    cases decl; rfl
  · apply Check.loop (Typed m Δ) base loop
    intro a prior result ht item
    dsimp only at item
    split at item
    all_goals
      obtain ⟨⟨x,t⟩,value,item⟩ := Check.bind_ok item
      obtain ⟨more,added,item⟩ := Check.bind_ok item
      cases item
      apply ht.insert added
      first | exact inputs.lookup value | exact expression_typed reserved inputs value

theorem Form.construct {m : SchemaSet} {schema : Schema} {env fixed : Env} {n : Node}
    {r : Record} {Δ : Fields} {p : String} {k e}
    {tags : Table String} (ok : Fox.construct m schema env fixed n tags = .ok r)
    (reserved : m.types.lookup "Bool" = none)
    (inputs : Typed m Δ env) (base : Typed m Δ fixed)
    (h : ∀ fs, schema.lookup r.tag = some fs →
      Form m (fs.resolved p ++ Δ) k e) :
    Form m Δ k (Fox.replaceFields p r.fields e) := by
  obtain ⟨_,_,decl,typed,bound⟩ := Typed.construct ok reserved inputs base
  exact Form.replaceFields bound typed (h _ decl)

end Fox.Nominal
