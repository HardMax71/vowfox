import Fox.Decision.Handler
import Fox.Decision.Replay
import Fox.Decision.Resolve

/- Route selection supplies the state assumed by the pattern binder.
   Contract attachment and default claims can change a route's obligations
   but leave its typed decision intact. -/
namespace Fox.Nominal

def RouteTyped (m : Program) (s e : String) (d : Core.Decision) : Prop :=
  ∃ fs, m.states.lookup s = some fs ∧
    ((m.events.lookup e).isSome ∨ (e = "after" ∧ (m.timers.lookup s).isSome)) ∧
    Handler m.toSchemaSet (fs.resolved "state" ++ ((m.events.lookup e).getD []).resolved "event") d

structure Routing (m : Program) : Prop where
  storage : Storage m.toSchemaSet
  routes : ∀ r ∈ m.routes, RouteTyped m r.state r.event r.handler

variable {m : Program}

private theorem bindRoutes {p handlers rev rows} (safe : Storage m.toSchemaSet)
    (bound : m.bindRoutes p handlers rev = .ok rows) : Routing {m with routes := rows} := by
  unfold Program.bindRoutes at bound
  obtain ⟨groups,made,bound⟩ := Check.bind_ok bound
  cases bound
  refine ⟨safe,?_⟩
  intro r hr
  obtain ⟨rs,mem,here⟩ := List.mem_flatten.mp hr
  obtain ⟨⟨s,fs⟩,state,events⟩ := ((Check.traversed made).2 rs).mp mem
  obtain ⟨⟨e,es⟩,event,build⟩ := ((Check.traversed events).2 r).mp here
  obtain ⟨fields,found⟩ := Option.isSome_iff_exists.mp
    ((List.lookup_isSome_iff (k := s)).mpr ⟨_,state,by simp⟩)
  have port : (m.events.lookup e).isSome ∨ (e = "after" ∧ (m.timers.lookup s).isSome) := by
    rw [List.lookup_isSome_iff]
    split at event
    · rcases List.mem_append.mp event with h | h
      · exact .inl ⟨_,h,by simp⟩
      cases List.mem_singleton.mp h
      exact .inr ⟨rfl,by assumption⟩
    exact .inl ⟨_,event,by simp⟩
  dsimp only at build
  split at build
  · obtain ⟨_,handler,build⟩ := Check.bind_ok build
    cases build
    exact ⟨_,found,port,safe.handler found handler⟩
  obtain ⟨_,fallback,build⟩ := Check.bind_ok build
  cases fallback
  cases build
  refine ⟨_,found,port,?_,by simp⟩
  simp only [List.mem_singleton,forall_eq]
  exact ⟨.truth true,trivial⟩

private theorem Routing.attach {c reasons out} (typed : Routing m)
    (ok : m.attach c reasons = .ok out) : Routing out := by
  unfold Program.attach at ok
  obtain ⟨_,_,ok⟩ := Check.bind_ok ok
  obtain ⟨_,_,ok⟩ := Check.bind_ok ok
  dsimp only at ok
  split at ok
  · split at ok
    · obtain ⟨_,_,ok⟩ := Check.bind_ok ok
      cases ok
      exact typed
    cases ok
    exact typed
  obtain ⟨rows,changed,ok⟩ := Check.bind_ok ok
  cases ok
  refine ⟨typed.storage,?_⟩
  intro r hr
  obtain ⟨old,mem,update⟩ := ((Check.traversed changed).2 r).mp hr
  rcases ite_eq_iff.mp update with ⟨_,update⟩ | ⟨_,update⟩
  · cases update
    exact typed.routes _ mem
  obtain ⟨_,_,update⟩ := Check.bind_ok update
  obtain ⟨_,_,update⟩ := Check.bind_ok update
  cases update
  exact typed.routes old mem

theorem compiled {unit} (ok : compile unit = .ok m) : Routing m := by
  unfold compile at ok
  obtain ⟨schema,read,ok⟩ := Check.bind_ok ok
  -- Starts, blocks, event coverage and annotations do not modify the schema.
  iterate 4 obtain ⟨_,_,ok⟩ := Check.bind_ok ok
  obtain ⟨rows,bound,ok⟩ := Check.bind_ok ok
  have built := bindRoutes (schemas_storage read) bound
  obtain ⟨_,_,ok⟩ := Check.bind_ok ok
  obtain ⟨attached,loop,ok⟩ := Check.bind_ok ok
  have typed : Routing attached := by
    apply Check.loop Routing built loop
    intro c prior result h step
    obtain ⟨_,changed,step⟩ := Check.bind_ok step
    cases step
    exact h.attach changed
  obtain ⟨_,_,ok⟩ := Check.bind_ok ok
  split at ok
  · obtain ⟨_,_,ok⟩ := Check.bind_ok ok
    cases ok
    refine ⟨typed.storage,?_⟩
    intro r hr
    obtain ⟨old,mem,rfl⟩ := List.mem_map.mp hr
    split <;> exact typed.routes old mem
  cases ok
  exact typed

open Core

private theorem Handler.action {M Γ d pre rule} (typed : Handler M Γ d)
    (member : rule ∈ d.compile pre) :
    ∃ a, ActionTyped M Γ a ∧ compileAction a = rule.result := by
  induction d generalizing pre with
  | gate line test reason rest ih =>
    rcases List.mem_cons.mp member with rfl | mem
    · exact ⟨.reject reason,trivial,rfl⟩
    exact ih typed.2 mem
  | choose bs fallback =>
    rcases List.mem_append.mp member with h | h
    · obtain ⟨b,mem,rfl⟩ := List.mem_map.mp h
      exact ⟨b.action,(typed.1 b mem).2,rfl⟩
    obtain ⟨⟨line,a⟩,mem,rfl⟩ := List.mem_map.mp h
    exact ⟨a,typed.2 _ (by simpa using mem),rfl⟩

-- Follow the actual route lookup and the unique enabled rule. Numerical
-- bounds and invariants use Correct, independently of nominal typing.
theorem Routing.selected {s e answer} (ok : Routing m)
    (run : decideStep m s e = .ok answer) :
    ∃ fs a, m.states.lookup s.tag = some fs ∧
      ((m.events.lookup e.tag).isSome ∨ (e.tag = "after" ∧ (m.timers.lookup s.tag).isSome)) ∧
      ActionTyped m.toSchemaSet
        (fs.resolved "state" ++ ((m.events.lookup e.tag).getD []).resolved "event") a ∧
      denoteAction (s.assignment "state" ++ e.assignment "event") a = answer := by
  unfold decideStep at run
  obtain ⟨r,route,run⟩ := Check.bind_ok run
  dsimp only at run
  split at run
  case isFalse => contradiction
  split at run
  · rename_i b enabled
    cases run
    have mem : b ∈ r.rules := List.mem_of_mem_filter
      (show b ∈ r.rules.filter _ from enabled.symm ▸ List.mem_cons_self)
    have typed := ok.routes r (route_mem route)
    obtain ⟨state,event⟩ := route_labels route
    rw [state,event] at typed
    obtain ⟨fs,decl,port,handler⟩ := typed
    obtain ⟨a,action,eq⟩ := handler.action mem
    exact ⟨fs,a,decl,port,action,by rw [← eq,action_correct]⟩
  contradiction

theorem selected {input : Snapshot} {s e answer} (ok : input.compile = .ok m)
    (run : decideStep m s e = .ok answer) :
    ∃ fs a, m.states.lookup s.tag = some fs ∧
      ((m.events.lookup e.tag).isSome ∨ (e.tag = "after" ∧ (m.timers.lookup s.tag).isSome)) ∧
      ActionTyped m.toSchemaSet
        (fs.resolved "state" ++ ((m.events.lookup e.tag).getD []).resolved "event") a ∧
      denoteAction (s.assignment "state" ++ e.assignment "event") a = answer := by
  obtain ⟨_,_,made⟩ := Check.bind_ok ok
  exact (compiled made).selected run

end Fox.Nominal
