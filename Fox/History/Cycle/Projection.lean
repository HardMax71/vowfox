import Fox.History.Cycle.Edits
import Fox.Extension.Journal

namespace Fox.History.Cycle

private theorem route_labels {m : Program} {s e r} (found : m.route s e = .ok r) :
    r.state = s ∧ r.event = e := by
  unfold Program.route at found
  split at found
  · rename_i x eq
    cases found
    simpa using List.find?_some eq
  · cases found

-- Concrete records use the schema's field order. Assigning the next slot
-- with their literal values supplies exactly the executable handler input.
theorem Transition.decision {m : Program} {l : Log} {e t : Record} {ws edits}
    (correct : Fox.Correct m) (cleanM : cleanProgram m)
    (fields : suitable m e.tag (e.evaluate []).fields)
    (result : decideStep m l.state e = .ok (.commit t ws)) :
    Transition m edits l ⟨t,l.work ++ ws,l.state.tag :: l.tags,l.events ++ [e.tag]⟩ := by
  obtain ⟨r,found,dom,answer⟩ := (decideStep_correct m correct ..).mp result
  obtain ⟨hs,he⟩ := route_labels found
  have cr := Bool.and_eq_true_iff.mp (List.all_eq_true.mp cleanM r (route_mem found))
  let values := e.fields.map fun p => (p.1,p.2.val [])
  let σ := patch l.events.length values []
  have swap : Agree (e.assignment "event" ++ l.state.assignment "state")
      (l.state.assignment "state" ++ e.assignment "event") := by
    simpa [values,Record.assignment,Function.comp_def] using prefix_swap l.state values []
  have next : Agree (e.assignment "event" ++ l.state.assignment "state") (input m σ l e.tag) := by
    simpa [σ,values,Record.evaluate,Record.assignment,eventVars,Function.comp_def,Expr.val]
      using next_input (l := l) [] fields
  have same : Agree (l.state.assignment "state" ++ e.assignment "event") (input m σ l r.event) := by
    rw [he]
    exact fun k hk => (swap k hk).symm.trans (next k hk)
  rw [← he]
  exact .commit (.commit (route_mem found) hs ((same.holds cr.1).mp dom)
    (same.commit cr.2 answer))

-- A successful push identifies the reverse edge even if many other
-- reversible operations were performed and undone before its own pop.
theorem Transition.restore {m : Program} {l : Log} {prior e : Record} {ws r}
    (correct : Fox.Correct m) (saved : Framed m prior)
    (route : m.route prior.tag e.tag = .ok r) (rev : r.reversible)
    (result : decideStep m prior e = .ok (.commit l.state ws)) :
    Transition m true l ⟨prior,l.work,l.state.tag :: l.tags,l.events ++ [""]⟩ := by
  obtain ⟨r',found,_,answer⟩ := (decideStep_correct m correct ..).mp result
  rw [route] at found
  cases found
  obtain ⟨_,mem,_,eq⟩ := (Core.compilation_preserves_semantics ..).mpr answer
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
  cases he : b.result with
  | reject => simp [Rule.denote,he,evaluateAnswer] at eq
  | commit t ws =>
    simp only [Rule.denote,he,evaluateAnswer,Result.commit.injEq] at eq
    let a := Effect.mk r.state r.event t ws (.conj r.domain b.enabled) r.reversible
    have mem : a ∈ commitsOf m := List.mem_flatMap.mpr
      ⟨r,route_mem route,List.mem_filterMap.mpr ⟨b,hb,by simp [he,a]⟩⟩
    have dst := congrArg Record.tag eq.1
    exact .undo rfl saved mem rev dst (route_labels route).1

private theorem adjustment_shape {m j b id kind actor receipt amount t ws cs}
    (ok : Journal.execute m j b id (.adjust kind actor receipt amount) = .ok (.commit t ws,cs)) :
    t.tag = b.state.tag ∧ ws = [] := by
  simp only [Journal.execute,Bind.bind,Except.bind,Pure.pure,Except.pure] at ok
  repeat' first | contradiction | split at ok
  all_goals cases ok <;> exact ⟨rfl,rfl⟩

private theorem ordinary_shape {m j b id e t ws cs}
    (ok : Journal.execute m j b id (.ordinary e) = .ok (.commit t ws,cs)) :
    decideStep m b.state e = .ok (.commit t ws) := by
  cases reply : decideStep m b.state e with
  | error => simp [Journal.execute,Bind.bind,Except.bind,reply] at ok
  | ok d =>
    cases d <;> simp only [Journal.execute,Bind.bind,Except.bind,Pure.pure,Except.pure,reply] at ok
    all_goals repeat' first | contradiction | split at ok
    all_goals cases ok <;> rfl

def eventName : Journal.Command → String
  | .ordinary e => e.tag
  | .adjust .. => ""

def conforms (m : Program) (t : Record) : Journal.Command → Prop
  | .ordinary e => suitable m e.tag (e.evaluate []).fields
  | .adjust .. => Framed m t

-- The edit projection applies to accepted, well-typed posts. Journal.submit
-- checks revision, authority and the ledger separately. Refusals stutter.
theorem Transition.post {m : Program} {l : Log} {j b id rev cmd t ws next}
    (correct : Fox.Correct m) (cleanM : cleanProgram m)
    (current : b.state = l.state) (typed : conforms m t cmd)
    (posted : Journal.submit m j b id rev cmd = .ok (.commit t ws,next)) :
    next.state = t ∧
    Transition m true l ⟨t,l.work ++ ws,l.state.tag :: l.tags,l.events ++ [eventName cmd]⟩ := by
  simp only [Journal.submit] at posted
  split at posted
  · cases posted
  split at posted
  · cases posted
  split at posted
  · cases posted
  split at posted
  · cases posted
  · cases posted
  rename_i target work credits exec
  split at posted
  · cases posted
  split at posted
  · cases posted
  cases posted
  refine ⟨rfl,?_⟩
  cases cmd with
  | ordinary e =>
    have reply := ordinary_shape exec
    rw [current] at reply
    exact .decision correct cleanM typed reply
  | adjust =>
    obtain ⟨tag,rfl⟩ := adjustment_shape exec
    rw [List.append_nil]
    exact .adjust rfl typed (tag.trans (congrArg Record.tag current))

end Fox.History.Cycle
