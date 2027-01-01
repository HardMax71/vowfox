import Fox.CLI.LiveLayout
import Fox.CLI.LiveReview.Proof
import Fox.CLI.LiveFrames.Proof

namespace Fox.CLI.LiveLayout
open Lean (toJson Json)
open Fox.Migration Fox.Migration.Cohort Fox.Migration.Review Fox.Equivalence FrameMap
open LiveReview (Offer Verdict Request)

-- Every finite message covered by Ordinary.covered is admitted. On a
-- port that cannot be enumerated the proof must admit every event.
theorem Inputs.covers {m} (scope : Inputs m) {e} (mem : e ∈ Ordinary.events m) :
    scope.allows e := by
  cases scope with
  | all => trivial
  | finite events ok =>
    unfold Diff.Exact.alphabet at ok
    obtain ⟨_,_,ok⟩ := Check.bind_ok ok
    cases ok
    exact mem

theorem Inputs.message {m} (scope : Inputs m) {name fs xs}
    (port : (name,fs) ∈ m.events) (external : name ≠ "after")
    (valid : Flow.Payload.valid (fun _ => true) (Ordinary.schema m fs) xs) :
    scope.allows (Ordinary.message name fs xs) := by
  cases scope with
  | all => trivial
  | finite events ok => exact Diff.Exact.alphabet_covers ok port external valid

theorem Inputs.wake {m} (scope : Inputs m) : scope.allows .wake :=
  scope.covers (by simp [Ordinary.events])

theorem Inputs.undo {m} (scope : Inputs m) (enabled : m.runtime.canUndo) : scope.allows .undo :=
  scope.covers (by simp [Ordinary.events,enabled])

theorem Inputs.unbounded {m} (scope : Inputs m) {why}
    (wide : Diff.Exact.alphabet m = .error why) (e) : scope.allows e := by
  cases scope with
  | all => trivial
  | finite events ok => rw [wide] at ok; contradiction

-- The two lookup equalities are about the same input row, before any
-- key, age or undo frame is moved. The output order is the current
-- export order, even when the reviewed batch lists the IDs differently.
def Released (a b : DecisionPolicy) (q : Request) (prior current : Rows.Batch (Row Stored))
    (mapping : Node) (rules : Option Guarded.Rules) (o : Offer) : Prop :=
  o.ids = q.ids ∧ q.ids.Nodup ∧ q.ids ≠ [] ∧
  (∀ id ∈ q.ids, id.trimAscii.isEmpty = false) ∧
  prior.edition = current.edition ∧ o.expected = prior.edition.number ∧ o.expected < q.target ∧ o.target = q.target ∧
  ∃ (rows : Table Reissue.Snapshot) (f g : Map) (inputs : Inputs a.program),
    replacement o.replacement = .ok (q.target,rows) ∧
    rows.map Prod.fst = current.rows.map Prod.fst ∧ (rows.map Prod.fst).Perm q.ids ∧
    ∀ id ∈ q.ids, ∃ row item,
      prior.rows.lookup id = some row ∧ current.rows.lookup id = some row ∧
      Supplied a q.reviewed id row ∧ rows.lookup id = some item ∧
      match rules with
      | none =>
        Supplied a q.current id row ∧ item.revision = row.revision ∧
        read b item.saved = .ok (move f row.root) ∧
        Safe a.machine b.machine f inputs.allows row.root.frame
      | some rs =>
        Converted a b q.current id row item rs f g inputs.allows ∧
        ∀ r ∈ row.root.frame.current :: row.root.frame.stack,
          Conversion.Origin a.program b.program mapping rs r (f r)

theorem Ready.released {a b : DecisionPolicy} {q : Request} {old new prior current mapping rules o}
    (reviewed : load (runtime a) old q.ids q.reviewed = .ok prior)
    (loaded : load (runtime a) old q.ids q.current = .ok current)
    (bound : Bound a b mapping rules)
    (ready : Ready a b q.ids ⟨b.program.name,q.target,new⟩ prior current rules o) :
    Released (runtime a) (runtime b) q prior current mapping rules o := by
  obtain ⟨f,recovery,inputs,inspect,ran⟩ := ready
  obtain ⟨valid,distinct,checks,out,_,_,installed,issued,ids,expected,target⟩ := ran.proof
  obtain ⟨ha,hb,_,later,_⟩ := approved installed
  unfold reissue at issued
  obtain ⟨rows,made,encoded⟩ := Check.bind_ok issued
  have payload : LiveReview.replacementRows q.target rows = o.replacement := Except.ok.inj encoded
  have order := (Reissue.traversed made).1
  have keys : (rows.map Prod.fst).Perm q.ids := by
    rw [order]
    simpa [Rows.roster] using hb.2.1
  have readBack : replacement o.replacement = .ok (q.target,rows) :=
    payload ▸ replacement_exact q.target rows
  simp at valid
  refine ⟨ids,distinct,valid.1,valid.2,ha.2.2.1.trans hb.2.2.1.symm,expected,
    expected.symm ▸ later,target,?_⟩
  cases recovery with
  | conversion rs method =>
    have get := (converted (a := runtime a) (b := runtime b) (allowed := inputs.allows)
      (method := method) loaded installed made).2
    refine ⟨rows,f,method.back,inputs,readBack,order,keys,?_⟩
    intro id mem
    let k := (⟨id,mem⟩ : {id // id ∈ q.ids})
    obtain ⟨item,found,ok⟩ := get k
    have row := ha.2.2.2 k
    exact ⟨out.records k,item,row,hb.2.2.2 k,(supplied reviewed row).1,found,ok,
      fun _ h => ok.origin bound.2 h⟩
  | rename | symbolic =>
    have get := (complete installed made).2
    refine ⟨rows,f,id,inputs,readBack,order,keys,?_⟩
    intro id mem
    let k := (⟨id,mem⟩ : {id // id ∈ q.ids})
    obtain ⟨item,found,rev,readBack,safe,_⟩ := get k
    have row := hb.2.2.2 k
    have priorRow := ha.2.2.2 k
    exact ⟨out.records k,item,priorRow,row,(supplied reviewed priorRow).1,found,
      (supplied loaded row).1,rev,readBack,safe⟩

-- Start with the visible status. No installation, load, traversal or
-- inspector success is a premise of this theorem.
theorem eligible {left right : Report} {raw source compared file}
    (v : Verdict (Approved (.inl left) (.inl right) raw source))
    (visible : LiveReview.Eligible ((v.result compared).command "migrate" file)) :
    ∃ o q a b mapping prior current rules,
      LiveReview.Printed ((v.result compared).command "migrate" file) o ∧
      LiveReview.request raw = .ok q ∧ prepareDecision left = .ok a ∧ prepareDecision right = .ok b ∧
      Parser.parse source = .ok mapping ∧
      load (runtime a) (key left.snapshot) q.ids q.reviewed = .ok prior ∧
      load (runtime a) (key left.snapshot) q.ids q.current = .ok current ∧
      Bound a b mapping rules ∧ (runtime a).signature = (runtime b).signature ∧
      Ready (runtime a) (runtime b) q.ids ⟨b.program.name,q.target,key right.snapshot⟩ prior current rules o ∧
      Released (runtime a) (runtime b) q prior current mapping rules o := by
  obtain ⟨o,checked,sent⟩ := v.eligible visible
  obtain ⟨q,a,b,mapping,prior,current,rules,req,old,new,parsed,before,now,bound,same,ready⟩ := checked
  exact ⟨o,q,a,b,mapping,prior,current,rules,sent,req,old,new,parsed,before,now,bound,same,
    ready,ready.released before now bound⟩

end Fox.CLI.LiveLayout
