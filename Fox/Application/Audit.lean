import Fox.Flow.Host

/- Replay typed commands supplied by the host. Accepted journal entries
   and successful flow batches each consume one revision. -/
namespace Fox.Audit

-- Keep the requests grouped by revision, including turns with no work.
private def collect {C S W : Type} (step : S → C → Check (S × List W))
    (start : S) (prior : List (List W)) : List C → Check (S × List (List W))
  | [] => .ok (start,prior.reverse)
  | c :: cs => match step start c with
    | .error msg => .error msg
    | .ok (next,ws) => collect step next (ws :: prior) cs

private theorem collect_preserves {C S W : Type} {step : S → C → Check (S × List W)}
    {start prior cmds final batches} (P : S → Prop) (base : P start)
    (preserve : ∀ {s c t ws}, P s → step s c = .ok (t,ws) → P t)
    (ok : collect step start prior cmds = .ok (final,batches)) : P final := by
  induction cmds generalizing start prior with
  | nil =>
    cases ok
    exact base
  | cons c cs ih =>
    rw [collect] at ok
    split at ok
    · contradiction
    · rename_i h
      exact ih (preserve base h) ok

private def journalStep (m : Program) (j : Journal.Spec) (b : Journal.Book)
    (entry : String × Nat × Journal.Command) : Check (Journal.Book × List Record) :=
  let (id,rev,cmd) := entry
  match Journal.submitChecked m j b id rev cmd with
  | .error msg => .error msg
  | .ok (.reject _,_) => .error s!"invalid journal entry {id}"
  | .ok (.commit _ ws,next) => .ok (next,ws)

def replayJournal (m : Program) (j : Journal.Spec) := collect (journalStep m j) {} []

theorem replayJournal_sound {m j cmds b batches}
    (ok : replayJournal m j cmds = .ok (b,batches)) : Journal.Consistent m j b := by
  refine collect_preserves (step := journalStep m j) (start := {}) (cmds := cmds) (prior := [])
    (Journal.Consistent m j) ⟨.nil,rfl,by simp,by simp⟩ ?_ ok
  intro prior c next ws h step
  unfold journalStep at step
  dsimp only at step
  split at step <;> try contradiction
  rename_i commit
  cases step
  exact (Journal.checked_sound h commit).1

structure FlowState where
  population : Flow.Population
  processed : List String := []

private def flowStep (m : Flow.Model) (b : FlowState) (entry : String × Nat × Flow.Host.Attempt) :=
  let (id,rev,input) := entry
  if b.processed.length != rev || b.processed.contains id then
    Except.error s!"invalid dispatch revision or repeated ID {id}"
  else match Flow.Host.dispatch m b.population input with
  | .error msg => .error msg
  | .ok none => .error s!"invalid dispatch {id}"
  | .ok (some batch) => .ok (FlowState.mk batch.population (id :: b.processed),batch.work)

def replayFlow (m : Flow.Model) (initial : Flow.Population) := collect (flowStep m) (FlowState.mk initial []) []

theorem replayFlow_sound {m n initial cmds b batches} (start : Flow.Host.Reachable m n initial)
    (ok : replayFlow m initial cmds = .ok (b,batches)) : Flow.Host.Reachable m n b.population := by
  refine collect_preserves (step := flowStep m) (start := FlowState.mk initial []) (cmds := cmds) (prior := [])
    (fun s => Flow.Host.Reachable m n s.population) start ?_ ok
  intro prior c next ws h step
  unfold flowStep at step
  dsimp only at step
  split at step
  · contradiction
  split at step <;> try contradiction
  rename_i dispatched
  cases step
  exact .next h (Flow.Host.dispatch_step dispatched)

end Fox.Audit
