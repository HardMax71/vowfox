import Fox.Decision.Compile
import Fox.Decision.Elaboration
import Fox.Decision.Storage

/- The handler sees the current row, the event, and names selected by
   its patterns. Every name refers to the same original field after
   binding. Fixed fields also seed the next record. -/
namespace Fox.Nominal

variable {m : Program} {s e : String} {fs es Γ Δ : Fields} {env fixed : Env} {n : Node}

-- Reuse substitution with the identity replacement. In particular, a
-- longer context is safe only if lookup still selects the same type.
private theorem Typed.weaken {M : SchemaSet} (h : Typed M Γ env)
    (keep : ∀ k t, Γ.lookup k = some t → Δ.lookup k = some t) : Typed M Δ env := by
  intro f x t hx
  have ht := (h f x t hx).subst (Δ := Δ) (σ := []) (fun v _ hv => .field (keep v _ hv))
  have nil : ∀ y : Expr, y.subst [] = y := by
    intro y
    induction y <;> simp [Expr.subst, *]
  rwa [nil] at ht

-- State, event and next have different first letters, even when the
-- field names themselves contain underscores.
private theorem separate {p q : String} {k t} (left : Fields)
    (ne : (p ++ "_").toList.head? ≠ (q ++ "_").toList.head?)
    (right : (fs.resolved q).lookup k = some t) : (left.resolved p).lookup k = none := by
  obtain ⟨⟨b,_⟩,_,eq⟩ := List.mem_map.mp (Table.mem_of_lookup right)
  cases eq
  apply List.lookup_eq_none_iff.mpr
  intro pair mem
  obtain ⟨⟨a,_⟩,_,rfl⟩ := List.mem_map.mp mem
  simp only [bne_iff_ne]
  intro eq
  have he := congrArg (fun s : String => s.toList.head?) eq
  exact ne (by simpa [String.toList_append] using he.symm)

theorem Storage.route (safe : Storage m.toSchemaSet) (state : m.states.lookup s = some fs)
    (e : String) :
    Typed m.toSchemaSet (fs.resolved "state" ++ ((m.events.lookup e).getD []).resolved "event")
      (m.env s e) := by
  have event : Stored ((m.events.lookup e).getD []) := by
    cases h : m.events.lookup e with
    | none => simp [Stored]
    | some row => exact safe.events _ _ (Table.mem_of_lookup h)
  simp only [Program.env,state,Option.get!_some]
  apply Typed.append
  · apply (typed_scope _ _ _ (safe.states _ _ (Table.mem_of_lookup state))).weaken
    intro k t hit
    simp [List.lookup_append,hit]
  · apply (typed_scope _ _ _ event).weaken
    intro k t hit
    rw [List.lookup_append,separate (p := "state") fs (by decide) hit]
    exact hit

-- The intersection used for a shared contract can be interpreted in
-- each participating route's own context.
theorem Typed.common {M : SchemaSet} {rows : List Env}
    (ht : Typed M Γ env) (row : env ∈ rows) : Typed M Γ (Table.common rows) := by
  intro f x t hit
  exact ht _ _ _ ((Table.lookup_common.mp hit).2 _ row)

theorem Typed.next {M : SchemaSet} {next : Fields}
    (ht : Typed M (fs.resolved "state" ++ es.resolved "event") env) (stored : Stored next) :
    Typed M (next.resolved "next" ++ (fs.resolved "state" ++ es.resolved "event"))
      (scope "next" next ++ env) := by
  apply Typed.append
  · apply (typed_scope _ _ _ stored).weaken
    intro k t hit
    simp [List.lookup_append,hit]
  · apply ht.weaken
    intro k t hit
    rw [List.lookup_append,hit]
    suffices (next.resolved "next").lookup k = none by rw [this]; rfl
    rw [List.lookup_append] at hit
    cases h : (fs.resolved "state").lookup k with
    | some v => exact separate next (by decide) h
    | none =>
      rw [h] at hit
      exact separate (q := "event") (fs := es) next (by decide) hit

theorem Typed.fixedEnv (ht : Typed m.toSchemaSet Γ env)
    (ok : m.fixedEnv s env n = .ok fixed) : Typed m.toSchemaSet Γ fixed := by
  intro f x t hit
  obtain ⟨⟨k,u⟩,_,item⟩ := ((Check.traversed ok).2 _).mp (Table.mem_of_lookup hit)
  obtain ⟨_,found,item⟩ := Check.bind_ok item
  obtain ⟨_,_,item⟩ := Check.bind_ok item
  cases item
  exact ht.lookup found

private theorem Typed.bindings {p : String} {more : Env} (ht : Typed m.toSchemaSet Γ env)
    (ok : m.bindings n p env = .ok more) : Typed m.toSchemaSet Γ more := by
  unfold Program.bindings at ok
  obtain ⟨_,loop,ok⟩ := Check.bind_ok ok
  cases ok
  apply Check.loop (fun pair => Typed m.toSchemaSet Γ pair.1) ht loop
  intro b prior result h step
  obtain ⟨_,_,step⟩ := Check.bind_ok step
  dsimp only at step
  split at step
  · obtain ⟨_,_,step⟩ := Check.bind_ok step
    obtain ⟨⟨_,_⟩,found,step⟩ := Check.bind_ok step
    obtain ⟨_,added,step⟩ := Check.bind_ok step
    cases step
    exact h.insert added (ht.lookup found)
  contradiction

theorem Storage.handlerEnv {pat src : Node} (safe : Storage m.toSchemaSet)
    (state : m.states.lookup s = some fs) (ok : m.handlerEnv s e pat src = .ok (env,fixed)) :
    let Γ := fs.resolved "state" ++ ((m.events.lookup e).getD []).resolved "event"
    Typed m.toSchemaSet Γ env ∧ Typed m.toSchemaSet Γ fixed := by
  unfold Program.handlerEnv at ok
  obtain ⟨_,selected,ok⟩ := Check.bind_ok ok
  obtain ⟨_,states,ok⟩ := Check.bind_ok ok
  obtain ⟨_,events,ok⟩ := Check.bind_ok ok
  cases ok
  have base := safe.route state e
  have carried := base.fixedEnv selected
  refine ⟨Typed.bindings (Typed.bindings ?_ states) events,carried⟩
  split
  · exact base
  · exact carried.append base

end Fox.Nominal
