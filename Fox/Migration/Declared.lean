import Fox.Migration.RouteMap
import Fox.Application.Conformance

/- Transfer a total machine simulation to an actual migration layout.
   The latter may be one-way outside its declared input domain. -/
namespace Fox.Migration.Declared
open Fox.Runtime

/-- This checks a state name only. The caller separately admits the fields. -/
def Tag (p : Program) (r : Record) := r.tag ∈ p.states.map Prod.fst

def Gives (p : Program) : Answer → Prop
  | .reject _ => True
  | .commit s _ => Tag p s

instance (p : Program) (a : Answer) : Decidable (Gives p a) := by
  cases a <;> unfold Gives
  · infer_instance
  · unfold Tag; infer_instance

/-- Every syntactic commit target, including an expiry target, is declared. -/
abbrev Closed (p : Program) := ∀ r ∈ p.routes, ∀ a ∈ r.rules, Gives p a.result

abbrev Ready (p : Program) (f : Frame Record) :=
  Tag p f.current ∧ ∀ s ∈ f.stack, Tag p s
abbrev Batch := Turn Record Record
abbrev Valid (p : Program) (t : Batch) :=
  Ready p t.frame ∧ ∀ a ∈ t.answers, Gives p a

variable {m n : Program}

private theorem selected {r : RouteMap.Row} {ρ : Assignment} {d : Answer}
    (ready : ∀ a ∈ r.rules, Gives m a.result)
    (ok : RouteMap.select ρ r = some d) : Gives m d := by
  unfold RouteMap.select at ok
  simp only [Bind.bind,Option.bind,Pure.pure] at ok
  by_cases dom : r.domain.holds ρ
  · rw [ite_eq_left dom] at ok
    cases h : r.rules.filter (·.enabled.holds ρ) with
    | nil => simp [h] at ok
    | cons a rest =>
      have mem : a ∈ r.rules :=
        (List.mem_filter.mp (show a ∈ r.rules.filter (·.enabled.holds ρ) by rw [h]; simp)).1
      cases rest with
      | cons => simp [h] at ok
      | nil =>
        rw [h] at ok
        cases ok
        have result := ready a mem
        cases eq : a.result <;> rw [eq] at result <;> exact result
  · rw [ite_eq_right dom] at ok
    contradiction

private theorem enabled (closed : Closed m) {s e : Record} {d : Answer}
    (ok : m.runtime.run s e = some d) : Gives m d := by
  rw [RouteMap.execute] at ok
  cases found : m.route s.tag e.tag with
  | error => rw [found] at ok; contradiction
  | ok r =>
    rw [found] at ok
    exact selected (r := RouteMap.project r) (ρ := s.assignment "state" ++ e.assignment "event")
      (closed r (route_mem found)) ok

private theorem action (closed : Closed m) {t u : Batch} {now e}
    (prior : Valid m t) (ok : step m.runtime t now e = some u) : Valid m u := by
  simp only [step,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨d,h,eq⟩ := ok
  cases eq
  have good := enabled closed h
  constructor
  · change Ready m (applyResult t.frame _ d)
    cases d with
    | reject => exact prior.1
    | commit s ws =>
      refine ⟨good,?_⟩
      simp only [applyResult]
      split
      · simpa only [List.forall_mem_cons] using prior.1
      · simp
  · exact List.forall_mem_append.mpr ⟨prior.2,by simpa using good⟩

private theorem expiration (closed : Closed m) {b : Conformance.Book} {now} {t : Batch}
    (ready : Ready m b.frame) (ok : expire m.runtime b now = some t) : Valid m t := by
  have start : Valid m ⟨b.frame,b.entered,[]⟩ := ⟨ready,by simp⟩
  unfold expire at ok
  split at ok
  · exact action closed (now:=now) (e:={tag:="after"}) start ok
  · cases ok; exact start

theorem turn_closed (closed : Closed m) {b : Conformance.Book} {now i} {t : Batch}
    (ready : Ready m b.frame) (ok : turn m.runtime b now i = some t) : Valid m t := by
  simp only [turn,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨u,h,last⟩ := ok
  have prior := expiration closed ready h
  cases i with
  | wake => cases last; exact prior
  | event =>
    simp only [Option.bind_eq_some_iff] at last
    obtain ⟨_,_,eq⟩ := last
    exact action closed prior eq
  | undo =>
    simp only [Option.bind_eq_some_iff] at last
    obtain ⟨_,_,eq⟩ := last
    cases eq
    cases stack : u.frame.stack <;>
      simp [Valid,Ready,Fox.undo,stack,Gives] at prior ⊢ <;> grind

theorem post_closed (closed : Closed m) {b : Conformance.Book} {id rev now i ds next}
    (ready : Ready m b.frame) (ok : post m.runtime b id rev now i = .ok (ds,next)) :
    Ready m next.frame ∧ ∀ a ∈ ds, Gives m a := by
  obtain ⟨_,_,_,_,_,_,t,h,rfl,rfl⟩ := atomic ok
  exact turn_closed closed ready h

variable {f g : Record → Record}

theorem store_eq (same : ∀ r, Tag m r → f r = g r) (b : Conformance.Book)
    (ready : Ready m b.frame) : Simulation.store f b = Simulation.store g b := by
  have stack := List.map_congr_left (f := f) (g := g) (l := b.frame.stack)
    (fun s mem => same s (ready.2 s mem))
  simp only [Simulation.store,Simulation.frame,same _ ready.1,stack]

private theorem answers_eq (same : ∀ r, Tag m r → f r = g r) (ds : List Answer)
    (good : ∀ a ∈ ds, Gives m a) :
    ds.map (Simulation.answer f) = ds.map (Simulation.answer g) := by
  apply List.map_congr_left
  intro d mem
  cases d with
  | reject => rfl
  | commit t ws => simp only [Simulation.answer,same t (good _ mem)]

/-- Use the actual layout `f` on inputs and outputs, provided it agrees
    with the total simulation map `g` on all old state tags. -/
theorem command (closed : Closed m) (laws : Simulation.Agrees m.runtime n.runtime g id)
    (same : ∀ r, Tag m r → f r = g r)
    (b : Conformance.Book) (ready : Ready m b.frame) (c : Command Record) :
    post n.runtime (Simulation.store f b) c.id c.revision c.now c.input =
      (post m.runtime b c.id c.revision c.now c.input).map (fun p =>
        (p.1.map (Simulation.answer f),Simulation.store f p.2)) := by
  have fixed : Simulation.input id c.input = c.input := by cases c.input <;> rfl
  have step := Simulation.stored_command laws b c.id c.revision c.now c.input
  rw [fixed] at step
  rw [store_eq same b ready,step]
  cases done : post m.runtime b c.id c.revision c.now c.input with
  | error => rfl
  | ok pair =>
    obtain ⟨ds,t⟩ := pair
    have result := post_closed closed ready done
    simp only [Except.map,store_eq same t result.1,answers_eq same ds result.2]

/-- Preserve each answer in order and the full final store on success.
    For a failing command list, both executions report the same first error. -/
theorem continuation (closed : Closed m) (laws : Simulation.Agrees m.runtime n.runtime g id)
    (same : ∀ r, Tag m r → f r = g r)
    (b : Conformance.Book) (ready : Ready m b.frame) (cs : List (Command Record)) :
    Conformance.execute n.runtime (Simulation.store f b) cs =
      (Conformance.execute m.runtime b cs).map (fun p =>
        (p.1.map (List.map (Simulation.answer f)),Simulation.store f p.2)) := by
  induction cs generalizing b with
  | nil => rfl
  | cons c cs ih =>
    rw [Conformance.execute,Conformance.execute,command closed laws same b ready c]
    cases done : post m.runtime b c.id c.revision c.now c.input with
    | error => rfl
    | ok pair =>
      obtain ⟨ds,t⟩ := pair
      have valid := (post_closed closed ready done).1
      simp only [Except.map,Bind.bind,Except.bind,ih t valid]
      cases Conformance.execute m.runtime t cs with
      | error => rfl
      | ok pair => cases pair; rfl

end Fox.Migration.Declared
