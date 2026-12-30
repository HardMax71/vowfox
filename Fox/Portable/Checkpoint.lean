import Fox.Portable.History

/- The caller holds this value. Preserve the exact input of every accepted
   ID, including old adjustments. Positions determine revisions. Progress
   commands determine receipt names and their order, even after reversal. -/
namespace Fox.Portable.Receipts
open Journal

structure Checkpoint where
  state : Record
  commands : Table Command
  amounts : List Int

def checkpoint (b : Book) : Checkpoint :=
  ⟨b.state,b.accepted.map (fun p => (p.1,p.2.2)),b.credits.map Prod.snd⟩

private def receipt (j : Spec) (p : String × Command) : Option String :=
  match p.2 with
  | .ordinary e => if e.tag == j.qty.progress then some p.1 else none
  | .adjust .. => none

def Checkpoint.receipts (c : Checkpoint) (j : Spec) := c.commands.filterMap (receipt j)

def Checkpoint.expand (c : Checkpoint) (j : Spec) : Book :=
  let revs := (List.range c.commands.length).reverse
  let accepted := (c.commands.zip revs).map fun ((id,cmd),rev) => (id,rev,cmd)
  ⟨c.state,accepted,(c.receipts j).zip c.amounts⟩

-- Only the progress tag affects how implicit receipt names are rebuilt.
theorem Checkpoint.expand_eq (c : Checkpoint) {j k : Spec}
    (same : j.qty.progress = k.qty.progress) : c.expand j = c.expand k := by
  have tags : receipt j = receipt k := by
    funext p
    obtain ⟨id,cmd⟩ := p
    cases cmd <;> simp [receipt,same]
  simp only [Checkpoint.expand,Checkpoint.receipts,tags]

private theorem names_after {m j b id cmd s ws cs}
    (ok : execute m j b id cmd = .ok (.commit s ws,cs)) :
    cs.map Prod.fst = (receipt j (id,cmd)).toList ++ b.credits.map Prod.fst := by
  cases cmd with
  | ordinary e =>
    cases h : decideStep m b.state e with
    | error => simp [execute,h,Bind.bind,Except.bind] at ok
    | ok d =>
      cases d <;> by_cases progress : e.tag == j.qty.progress <;>
        simp [execute,h,Bind.bind,Except.bind,Pure.pure,Except.pure,progress] at ok <;>
        simp_all [receipt,Ledger.progress]
      rw [← ok.2]
      rfl
  | adjust kind actor target input =>
    simp only [execute,Pure.pure,Except.pure] at ok
    split at ok <;> try solve | cases ok
    split at ok
    · split at ok <;> try solve | cases ok
      split at ok <;> try solve | cases ok
      split at ok <;> try solve | cases ok
      split at ok <;> try solve | cases ok
      cases ok
      simp [receipt,Ledger.replace,Function.comp_def]
    · split at ok <;> try solve | cases ok
      split at ok <;> try solve | cases ok
      cases ok
      simp [receipt,Ledger.amend]

def Aligned (j : Spec) (b : Book) := b.credits.map Prod.fst = (checkpoint b).receipts j

private theorem aligned_step {m j b id rev cmd s ws t} (prior : Aligned j b)
    (ok : Journal.submit m j b id rev cmd = .ok (.commit s ws,t)) : Aligned j t := by
  unfold Journal.submit at ok
  split at ok <;> try solve | cases ok
  split at ok <;> try solve | cases ok
  split at ok <;> try solve | cases ok
  split at ok <;> try solve | cases ok
  next state work cs run =>
    split at ok <;> try solve | cases ok
    split at ok <;> try solve | cases ok
    cases ok
    have names := names_after run
    unfold Aligned at prior ⊢
    rw [names,prior]
    simp only [checkpoint,Checkpoint.receipts,List.map_cons,List.filterMap_cons]
    cases receipt j (id,cmd) <;> rfl

theorem aligned {m j xs b} (ok : restore (accept m j) {} xs = .ok b) : Aligned j b := by
  refine restore_preserves (P := fun s => Consistent m j s ∧ Aligned j s) (s := {})
    ?_ ⟨⟨.nil,rfl,by simp,by simp⟩,rfl⟩ ok |>.2
  intro s x t prior step
  unfold accept at step
  split at step <;> try contradiction
  rename_i h
  cases step
  have checked := checked_sound prior.1 h
  exact ⟨checked.1,aligned_step prior.2 checked.2⟩

theorem expand_checkpoint {m j b} (ok : Consistent m j b) (names : Aligned j b) :
    (checkpoint b).expand j = b := by
  have revs := congrArg List.reverse ok.revisions
  rw [List.reverse_reverse] at revs
  unfold Aligned at names
  unfold Checkpoint.expand
  rw [← names]
  simp only [checkpoint,List.length_map,← revs,List.zip_map',List.map_map,Function.comp_def]
  simp

theorem of_history {m j xs b} (ok : restore (accept m j) {} xs = .ok b) :
    (checkpoint b).expand j = b :=
  expand_checkpoint (consistent ok) (aligned ok)

-- A failed attempt reports its error and the caller keeps the old value.
-- Thus a continuation may include invalid commands and continue after them.
def attempt (m : Program) (j : Spec) (b : Book) (x : Post) : Check Answer × Book :=
  match submit m j b x with
  | .error msg => (.error msg,b)
  | .ok (answer,next) => (.ok answer,next)

/-- A summary from which the evaluator can answer every retry cannot
    identify two books recording different commands or revisions for an ID.
    No assumption about the representation of the summary is needed. -/
theorem retry_separates {S : Type} {m : Program} {j : Spec}
    (summary : Book → S) (reply : S → Post → Check Answer)
    {a b : Book}
    (left : ∀ x, reply (summary a) x = (attempt m j a x).1)
    (right : ∀ x, reply (summary b) x = (attempt m j b x).1)
    {key rev cmd prev} (valid : wellFormed m cmd)
    (first : a.accepted.lookup key = some (rev,cmd))
    (other : b.accepted.lookup key = some prev) (diff : prev ≠ (rev,cmd)) :
    summary a ≠ summary b := by
  intro same
  have eq := left ⟨key,rev,cmd⟩
  rw [same,right] at eq
  simp [attempt,submit,submitChecked,valid,duplicate first,conflict other diff] at eq

theorem maintain {m j b} (ok : Consistent m j b) (names : Aligned j b) (x : Post) :
    let t := (attempt m j b x).2
    Consistent m j t ∧ Aligned j t := by
  unfold attempt
  cases h : submit m j b x with
  | error => exact ⟨ok,names⟩
  | ok pair =>
    obtain ⟨d,t⟩ := pair
    have checked := checked_sound ok h
    refine ⟨checked.1,?_⟩
    cases d with
    | commit => exact aligned_step names checked.2
    | reject =>
      have unchanged : t = b := (submit_sound ok checked.2).2
      exact unchanged.symm ▸ names

def turns {S : Type} (step : S → Post → Check Answer × S) :
    S → List Post → List (Check Answer) × S
  | s, [] => ([],s)
  | s, x :: xs =>
    let (a,t) := step s x
    let (answers,last) := turns step t xs
    (a :: answers,last)

def resumeStep (m : Program) (j : Spec) (c : Checkpoint) (x : Post) :=
  Prod.map id checkpoint (attempt m j (c.expand j) x)

/-- A live book need only satisfy the two reconstruction invariants.
    A retained history is one way of establishing them. -/
theorem fromBook {m j b} (ok : Consistent m j b) (names : Aligned j b)
    (xs : List Post) :
    let full := turns (attempt m j) b xs
    let resumed := turns (resumeStep m j) (checkpoint b) xs
    resumed.1 = full.1 ∧ resumed.2 = checkpoint full.2 ∧ resumed.2.expand j = full.2 := by
  induction xs generalizing b with
  | nil => exact ⟨rfl,rfl,expand_checkpoint ok names⟩
  | cons x xs ih =>
    have next := maintain ok names x
    simp only [turns,resumeStep,expand_checkpoint ok names,Prod.map,id_eq,
      List.cons.injEq,true_and]
    exact ih next.1 next.2

/-- After any committed prefix, compacting between *every* future pair of
    commands preserves the entire trace, including refusals, ordered work,
    errors and the final record and ledger. -/
theorem continuation {m j history b} (prior : restore (accept m j) {} history = .ok b)
    (suffix : List Post) :
    let full := turns (attempt m j) b suffix
    let resumed := turns (resumeStep m j) (checkpoint b) suffix
    resumed.1 = full.1 ∧ resumed.2 = checkpoint full.2 ∧ resumed.2.expand j = full.2 :=
  fromBook (consistent prior) (aligned prior) suffix

-- Reference semantics for an unscoped caller that keeps only the committed
-- prefix. Every attempt starts from a fresh reconstruction of that prefix.
noncomputable def replayStep (m : Program) (j : Spec) (history : List Post) (x : Post) :
    Check Answer × List Post :=
  match restore (accept m j) {} history with
  | .error msg => (.error msg,history)
  | .ok b =>
    match submit m j b x with
    | .error msg => (.error msg,history)
    | .ok (.reject reason,_) => (.ok (.reject reason),history)
    | .ok (.commit s ws,_) => (.ok (.commit s ws),history ++ [x])

private theorem replay_turns {m j history b} (prior : restore (accept m j) {} history = .ok b)
    (xs : List Post) :
    let replayed := turns (replayStep m j) history xs
    let direct := turns (attempt m j) b xs
    replayed.1 = direct.1 ∧ restore (accept m j) {} replayed.2 = .ok direct.2 := by
  induction xs generalizing history b with
  | nil => exact ⟨rfl,prior⟩
  | cons x xs ih =>
    have step :
        (replayStep m j history x).1 = (attempt m j b x).1 ∧
        restore (accept m j) {} (replayStep m j history x).2 = .ok (attempt m j b x).2 := by
      simp only [replayStep,prior,attempt]
      cases h : submit m j b x with
      | error => exact ⟨rfl,prior⟩
      | ok pair =>
        obtain ⟨d,t⟩ := pair
        cases d with
        | commit => exact ⟨rfl,resume prior h⟩
        | reject =>
          have same := refused prior h
          subst t
          exact ⟨rfl,prior⟩
    have rest := ih step.2
    exact ⟨congr (congrArg List.cons step.1) rest.1,rest.2⟩

/-- Replaying from scratch before every command gives exactly the answers
    and final book of a caller that retains only successive checkpoints. -/
theorem full_replay {m j history b} (prior : restore (accept m j) {} history = .ok b)
    (suffix : List Post) :
    let replayed := turns (replayStep m j) history suffix
    let resumed := turns (resumeStep m j) (checkpoint b) suffix
    resumed.1 = replayed.1 ∧ restore (accept m j) {} replayed.2 = .ok (resumed.2.expand j) := by
  have re := replay_turns prior suffix
  have co := continuation prior suffix
  exact ⟨co.1.trans re.1.symm,re.2.trans (congrArg Except.ok co.2.2.symm)⟩

end Fox.Portable.Receipts
