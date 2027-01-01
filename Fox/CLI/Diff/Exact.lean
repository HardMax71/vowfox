import Fox.CLI.Diff.Search
import Fox.Syntax.Projection
import Fox.Equivalence.Invariant
import Fox.Equivalence.Alphabet
import Fox.Equivalence.Explore
import Fox.Equivalence.Timed
import Fox.Equivalence.Journals
import Fox.Equivalence.Assumptions
import Fox.Equivalence.CaseClosure
import Fox.Equivalence.Components
import Fox.CLI.Diff.Journal

/- Exact agreement on the typed public interface from fresh. The output
   distinguishes a checked finite closure from a source proof certificate. -/
namespace Fox.CLI.Diff.Exact
open Lean (toJson Json)
open Fox.Equivalence

private def count (ds : Table Domain) : Check Nat := do
  let mut total := 1
  for (name,d) in ds do
    let .number lo hi := d |
      throw s!"Open key or instant field {name} has no finite enumeration."
    unless lo ≤ hi do throw s!"Empty domain for {name}."
    total := total * (hi+1-lo)
    if total > payloadLimit then throw s!"A port exceeds {payloadLimit} payloads."
  return total

def checkAlphabet (schemas : List (Table Domain)) : Check Unit := do
  let mut total := 0
  for ds in schemas do
    total := total + (← count ds)
    if total > payloadLimit then throw s!"Exceeded {payloadLimit} input payloads."

private def summary (size states edges : Nat) :=
  Json.mkObj ([("states",toJson states),("transitions",toJson edges)] ++
    if size == 0 then [] else [("cases",toJson size)])

private def stop (reason : String) : Check Change :=
  throw (reason ++ " No equivalence established. Try diff without --exact for a bounded witness.")

private def witness (p : Execution.Pair) (xs : Option (List Execution.Input))
    (states edges : Nat) : Check Change := do
  let some (last :: prior) := xs.map List.reverse |
    stop "The typed disagreement has no replayable input."
  let stats := (summary p.size states edges).setObjVal! "method" (toJson "finite closure")
  match Execution.evidence p prior.reverse last stats with
  | .ok change => return change
  | .error _ => stop "The typed check stopped without a distinguishing execution on the wire."

def ordinaryEvent (d : DecisionPolicy) : Ordinary.Event → Option Json
  | .wake => some (toJson "wake")
  | .undo => some (toJson "undo")
  | .event r => Execution.message d.program d.types "" r

def ordinaryWord (d : DecisionPolicy) (path : List (Nat × Ordinary.Event))
    (root := Ordinary.start) (elapsed := 0) :
    Option (List Execution.Input) := do
  let mut saved := root
  let mut prior := elapsed
  let mut inputs := []
  for (age,x) in path do
    let age := max prior age
    let e ← ordinaryEvent d x
    inputs := Execution.Input.mk 0 (age-prior) e :: inputs
    if let some ((_,entered),t) := Ordinary.call d.machine saved (age,x) then
      prior := age-entered
      saved := t
  return inputs.reverse

def flowEvent (p : Portable.Linked.Policy) (e : Flow.Delivery) : Option Json := do
  let name := e.1 ++ "." ++ e.2.tag
  if e.2.tag == "undo" then return toJson name
  if ["amend","correct","reverse"].contains e.2.tag then
    let fs := e.2.fields.map fun (k,v) => (k,toJson (v.val []))
    return Json.mkObj [("port",toJson name),("fields",Json.mkObj fs)]
  let r ← p.model.roles.lookup e.1
  Execution.message r.program (← p.types.lookup e.1) e.1 e.2

def alphabet (p : Program) : Check (List Ordinary.Event) := do
  let ds := p.events.filterMap fun (name,fs) =>
    if name == "after" then none else some (Ordinary.schema p fs)
  checkAlphabet ds
  return Ordinary.events p

-- Both enumeration loops fail on an unsupported field. A successful
-- traversal must visit every schema and every field without an early exit.
private theorem visited {α β} {xs : List α} {f : α → β → Check (ForInStep β)}
    {start finish : β} (run : forIn xs start f = .ok finish) (P : α → Prop)
    (step : ∀ a b v, f a b = .ok v → P a ∧ ∃ c, v = .yield c) :
    ∀ x ∈ xs, P x := by
  induction xs generalizing start with
  | nil => simp
  | cons a xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨v,h,rest⟩ := Check.bind_ok run
    obtain ⟨first,next,rfl⟩ := step _ _ _ h
    exact List.forall_mem_cons.mpr ⟨first,ih (start := next) rest⟩

private theorem counted {ds n} (ok : count ds = .ok n) : finite ds := by
  unfold count at ok
  obtain ⟨_,ran,_⟩ := Check.bind_ok ok
  apply List.all_eq_true.mpr
  apply visited ran
  rintro ⟨name,d⟩ b v h
  cases d <;> simp only at h
  all_goals try contradiction
  split at h
  · split at h
    · contradiction
    · cases h; exact ⟨rfl,_,rfl⟩
  · contradiction

theorem finite_of_checkAlphabet {schemas} (ok : checkAlphabet schemas = .ok ()) :
    ∀ ds ∈ schemas, finite ds := by
  unfold checkAlphabet at ok
  obtain ⟨_,ran,_⟩ := Check.bind_ok ok
  apply visited ran
  intro ds b v h
  obtain ⟨_,checked,h⟩ := Check.bind_ok h
  refine ⟨counted checked,?_⟩
  dsimp only at h
  split at h
  · contradiction
  · cases h; exact ⟨_,rfl⟩

theorem alphabet_covers {m events name fs xs} (ok : alphabet m = .ok events)
    (port : (name,fs) ∈ m.events) (external : name ≠ "after")
    (valid : Flow.Payload.valid (fun _ => true) (Ordinary.schema m fs) xs) :
    Ordinary.message name fs xs ∈ events := by
  unfold alphabet at ok
  obtain ⟨⟨⟩,checked,ok⟩ := Check.bind_ok ok
  cases ok
  apply Ordinary.covered port external _ valid
  apply finite_of_checkAlphabet checked
  exact List.mem_filterMap.mpr ⟨_,port,by simp [external]⟩

def processEvents (a b : DecisionPolicy) : Check (List Ordinary.Event) := do
  unless a.program.toSchemaSet = b.program.toSchemaSet && a.machine.canUndo == b.machine.canUndo do
    throw "Process schemas or undo interfaces differ."
  alphabet a.program

def processGraph (a b : DecisionPolicy) : Check (Graph Ordinary.State (Nat × Ordinary.Event)) := do
  return Ordinary.graph a.machine b.machine (← processEvents a b)

private def finiteProcess (a b : DecisionPolicy) : Check (Array Json ⊕ Change) := do
  match explore (← processGraph a b) with
  | .unresolved why => throw why
  | .checked states edges _ => return .inl #[summary 0 states.length edges]
  | .mismatch path visited edges =>
    return .inr (← witness ⟨.ordinary a,.ordinary b,0⟩ (ordinaryWord a path) visited edges)

def sameMachine (a b : Program) :=
  Decidable.decide (a.toSchemaSet = b.toSchemaSet ∧ a.invs = b.invs) && Symbolic.check a b

private def partitions (a b : Program) :=
  a.routes.zipWith (fun x y => Symbolic.stats (Symbolic.arms x) (Symbolic.arms y) x.domain) b.routes

private def guardStats (counts : List Symbolic.Stats) :=
  let total := (counts.map (·.booleanCells)).sum
  let checked := (counts.map (·.cells)).sum
  let outputs := (counts.map (·.outputCells)).sum
  [("cells",toJson checked),("booleanCells",toJson total),("excludedCells",toJson (total-checked)),
   ("atomLimit",toJson Symbolic.atomLimit),("cellLimit",toJson Symbolic.cellLimit)] ++
  if outputs = 0 then [] else [("outputCells",toJson outputs)]

def symbolicSummary (a b : Program) :=
  let counts := partitions a b
  Json.mkObj ([("method",toJson "symbolic guards"),("routes",toJson counts.length)] ++ guardStats counts)

def byFields (a b : Program) (s : Ordinary.State) :
    Option {_summary : Json // Invariant.Verified a b s} := do
  guard (Decidable.decide (a.toSchemaSet = b.toSchemaSet ∧ a.invs = b.invs))
  let ⟨ps,ok⟩ ← Invariant.prove a b s
  let facts := ps.map fun p => Json.mkObj [("state",toJson p.tag),
    ("left",toJson p.left),("right",toJson p.right)]
  let stats := Json.mkObj [("method",toJson "inductive field equalities"),("equalities", toJson facts)]
  return ⟨stats,ps,ok⟩

private def process (a b : DecisionPolicy) : Check (Array Json ⊕ Change) := do
  match finiteProcess a b with
  | .error why =>
    if sameMachine a.program b.program then return .inl #[symbolicSummary a.program b.program]
    if let some proof := byFields a.program b.program Ordinary.start then return .inl #[proof.val]
    if a.program.toSchemaSet = b.program.toSchemaSet then
      if let .ok c := Execution.compare (.ordinary a) (.ordinary b) [0] then
        if c.kind == "execution_trace" then return .inr c
    throw (why ++ " Symbolic checks did not establish machine equality.")
  | result => result

-- Compare scalar labels as tokens. Equal storage ranges alone can hide a
-- change of currency scale or the reordering of an enumeration.
private def literals (ts : Table Node) :=
  ts.map fun (k,n) => (k,n.spelling)

def flowSizes (a b : Portable.Linked.Policy) : Check (List Nat) := do
  Execution.compatible a b
  let sizes := a.sizes.eraseDups.mergeSort
  unless !sizes.isEmpty && sizes == b.sizes.eraseDups.mergeSort &&
      sizes.all (fun n => 0 < n && n ≤ Execution.caseLimit) do
    throw s!"Require the same checked population sizes, each within 1..{Execution.caseLimit}."
  for (name,r) in a.model.roles do
    let some other := b.model.roles.lookup name | throw "Participant names differ."
    unless r.program.toSchemaSet = other.program.toSchemaSet && r.origins == other.origins &&
        literals (a.types.lookup name).get! == literals (b.types.lookup name).get! do
      throw s!"Participant {name} changed schema or nominal types."
  return sizes

def flowEvents (a b : Portable.Linked.Policy) : Check (List Flow.Delivery) := do
  for m in [a.model,b.model] do
    checkAlphabet (m.accepts.map (Flow.Host.schema m))
  return Linked.accepted a.model ++ Linked.accepted b.model

private def finiteFlows (a b : Portable.Linked.Policy) (sizes : List Nat) : Check (Array Json ⊕ Change) := do
  let es ← flowEvents a b
  let mut checks := #[]
  for size in sizes do
    match explore (Linked.graph a.model b.model size es) with
    | .unresolved why => throw why
    | .checked states edges _ => checks := checks.push (summary size states.length edges)
    | .mismatch path visited edges =>
      let xs := path.mapM fun (i,e) => (flowEvent a e).map (Execution.Input.mk i 0)
      let .ok change := witness ⟨.flow a,.flow b,size⟩ xs visited edges |
        throw "Linked closure requires common role order, no active timers and replayable public moves."
      return .inr change
  return .inl checks

def boundSummary (kind : String) (sizes : List Nat := []) :=
  Json.mkObj ([("method",toJson "bound model equality"),("protocol",toJson kind)] ++
    if sizes.isEmpty then [] else [("sizes",toJson sizes)])

def journalSummary (a b : Program) (j k : Journal.Spec) :=
  if Bound.journal a b j k then boundSummary "journal" else
  let counts := partitions a b
  Json.mkObj ([("method",toJson "journal decision agreement"),("protocol",toJson "journal"),
    ("routes",toJson counts.length),("pending",toJson j.duty.pending),
    ("progress",toJson j.qty.progress),("amountLimit",toJson j.high),
    ("authorities",Json.mkObj (j.roles.map fun (name,actor) => (name,toJson actor)))] ++ guardStats counts)

def timedSummary (a b : Flow.Model) (sizes : List Nat) :=
  if Bound.linked a b then boundSummary "linked" sizes else
  let counts := a.roles.zipWith (fun (_,r) (_,t) => partitions r.program t.program) b.roles
  Json.mkObj ([("method",toJson "linked decision agreement"),("protocol",toJson "linked"),
    ("sizes",toJson sizes),("participants",toJson a.roles.length)] ++ guardStats counts.flatten)

-- Render the assumptions in the caller's vocabulary. A delivery is
-- labelled with its source even if the same value is also public.
def substitution (a b : Portable.Linked.Policy) (sizes : List Nat) :
    Option ({P : Flow.Case → Bool // Composition.Local a.model b.model P} × Json) := do
  guard (Composition.context a.model b.model)
  let offers ← a.model.offers.mapM (flowEvent a)
  let resources := a.model.capacities.map fun (name,limit,slots) =>
    Json.mkObj [("name",toJson name),("limit",toJson limit),
      ("members",toJson (slots.map fun (k,tag) => k ++ "." ++ tag))]
  let common := [("protocol",toJson "linked"),("sizes",toJson sizes),
    ("offers",toJson offers),("capacities",toJson resources)]
  let some proof := Composition.prove a.model b.model | do
    guard (!a.model.links.isEmpty)
    if let some (parts,proof) := Components.prove a.model b.model then
      let groups := parts.map fun p => Json.mkObj [("participants",toJson p.participants),
        ("states",toJson p.states),("transitions",toJson p.transitions)]
      return (proof,Json.mkObj (common ++ [("method",toJson "component closure"),
        ("components",toJson groups),("localStates",toJson (parts.map (·.states)).sum),
        ("localTransitions",toJson (parts.map (·.transitions)).sum)]))
    let (states,steps,proof) ← CaseClosure.prove a.model b.model
    return (proof,Json.mkObj (common ++ [("method",toJson "case closure"),
      ("participants",toJson (Composition.names a.model)),("caseStates",toJson states),
      ("caseTransitions",toJson steps)]))
  let mut children := #[]
  let mut links := #[]
  let mut batches := #[]
  let mut longest := 0
  let mut states := 0
  let mut steps := 0
  for k in Composition.names a.model do
    let s := Composition.summary proof.val k
    let blocks ← s.inputs.reverse.mapM fun es => es.mapM fun i => flowEvent a (k,i)
    let inputs := blocks.flatten.eraseDups
    for es in blocks do longest := max longest es.length
    let count := s.states.length * s.inputs.length
    states := states + s.states.length
    steps := steps + count
    children := children.push (Json.mkObj [("participant",toJson k),("inputs",toJson inputs),
      ("inputBlocks",toJson blocks),("states",toJson s.states.length),("transitions",toJson count)])
    for ws in s.outputs.reverse do
      let mut batch := #[]
      for w in ws do
        if let some e := Flow.Cascade.forward a.model.links k w then
          let link := Json.mkObj [("from",toJson (k ++ "." ++ w.tag)),("event",← flowEvent a e)]
          batch := batch.push link
          links := links.push link
      if !batch.isEmpty then batches := batches.push (.arr batch)
  return (⟨Composition.fits a.model proof.val,Composition.locality proof.property⟩,
    Json.mkObj (common ++ [("method",toJson "child substitution"),
      ("localStates",toJson states),("localTransitions",toJson steps),
      ("children",.arr children),("deliveries",.arr links),
      ("deliveryBlocks",.arr batches),("maxInputBlock",toJson longest)]))

private def flows (a b : Portable.Linked.Policy) : Check (Array Json ⊕ Change) := do
  let sizes ← flowSizes a b
  if !Bound.linked a.model b.model then
    if let some (_,summary) := substitution a b sizes then return .inl #[summary]
  match finiteFlows a b sizes with
  | .error why =>
    if Equivalence.Timed.check a.model b.model then return .inl #[timedSummary a.model b.model sizes]
    if let .ok c := Execution.compare (.flow a) (.flow b) sizes then
      if c.kind == "execution_trace" then return .inr c
    throw (why ++ " Could not establish linked decision and scheduling agreement.")
  | result => result

def compare (a b : Portable.Policy) : Check (Array Json ⊕ Change) := do
  match a,b with
  | .ordinary d,.ordinary f => process d f
  | .flow d,.flow f => flows d f
  | .journal x j _,.journal y k _ =>
    if Journals.check x.program y.program j k then
      return .inl #[journalSummary x.program y.program j k]
    if let some c := Receipts.compare a b then
      if c.kind == "journal_trace" then return .inr c
    throw "The journal models differ. The shared-history search found no witness."
  | .journal ..,_ | _,.journal .. => throw "Incompatible journal protocols."
  | _,_ => throw "A process and a flow have different input protocols."

def report (oldFile : String) (out : Check (Array Json ⊕ Change)) (journal := false) : CLI.Result :=
  let limits := if journal then [("method",toJson "journal comparison")] else
    [("method",toJson "finite closure"),("stateLimit",toJson stateLimit),
     ("transitionLimit",toJson edgeLimit),("payloadLimit",toJson payloadLimit)]
  let info := Json.mkObj ([("scope",toJson "typed executions from fresh"),("beforeFile",toJson oldFile),
    ("certified",toJson false),("contractsCompared",toJson false)] ++ limits)
  match out with
  | .error why =>
    {text := "Inconclusive. " ++ why,status := "inconclusive",code := 3,
     details := info.mergeObj (Json.mkObj [("reason",toJson why),("changes",.arr #[])])}
  | .ok (.inr c) =>
    let info := if ((c.details.getObjValD "search").getObjVal? "maxSteps").isOk then
        info.setObjVal! "method" (toJson "bounded replay")
      else info
    {text := c.text,status := "changed",code := 1,details := info.setObjVal! "changes" (.arr #[c.details])}
  | .ok (.inl checks) =>
    let method := (checks[0]?.bind (fun r => (r.getObjValD "method").getStr?.toOption)).getD "finite closure"
    let info := info.setObjVal! "method" (toJson method)
    let guardLine := fun (row : Json) =>
      if row.getObjValD "booleanCells" == toJson 0 then " The route bodies are identical." else
      " Checked " ++ (row.getObjValD "cells").compress ++ " of " ++
        (row.getObjValD "booleanCells").compress ++ " guard combinations on rewritten routes. " ++
        "Integer comparisons and declared bounds excluded " ++ (row.getObjValD "excludedCells").compress ++ "." ++
        match row.getObjVal? "outputCells" with
        | .ok n => " Proved equal outputs despite rewritten expressions in " ++ n.compress ++
            (if n == toJson 1 then " cell." else " cells.")
        | .error _ => ""
    let lines := checks.toList.map fun row =>
      if method == "bound model equality" then
        "The bound models agree for all typed continuations."
      else if method == "child substitution" then
        "Public offers and ordered deliveries satisfy the child assumptions. Checked " ++
          (row.getObjValD "localStates").compress ++ " local boundary states and " ++
          (row.getObjValD "localTransitions").compress ++ " state and block pairs across all sizes. " ++
          "The longest input block contains " ++ (row.getObjValD "maxInputBlock").compress ++
          (if row.getObjValD "maxInputBlock" == toJson 1 then " delivery." else " deliveries.")
      else if method == "component closure" then
        "Checked " ++ (row.getObjValD "localStates").compress ++ " states and " ++
          (row.getObjValD "localTransitions").compress ++ " transitions across linked components. " ++
          "Each delivery stays in its component. Shared limits apply to the whole population."
      else if method == "case closure" then
        "Checked " ++ (row.getObjValD "caseStates").compress ++ " states and " ++
          (row.getObjValD "caseTransitions").compress ++ " transitions of one complete case. " ++
          "Potentially admissible proposals agree. Shared limits still apply across all sizes."
      else if method == "journal decision agreement" then
        "The same typed posts preserve every decision, receipt and retry from the same book." ++ guardLine row
      else if method == "linked decision agreement" then
        "Participant decisions and scheduling agree for all elapsed times and typed continuations." ++ guardLine row
      else if method == "inductive field equalities" then
        let facts := ((row.getObjValD "equalities").getArr?.toOption.getD #[]).toList.map fun fact =>
          let name := fun key => ((fact.getObjValD key).getStr?.toOption.getD "")
          s!"{name "state"}.{name "left"} = {name "right"}"
        "Every commit preserves " ++ String.intercalate ", " facts ++ " from fresh."
      else if method == "symbolic guards" then
        "The typed machines agree for every saved frame." ++ guardLine row
      else
        let scope := match (row.getObjValD "cases").getNat? with
          | .ok n => s!"Population {n}"
          | _ => "Process"
        scope ++ " checked " ++ (row.getObjValD "states").compress ++ " saved states and " ++
          (row.getObjValD "transitions").compress ++ " transitions."
    {status := "equivalent",details := info.mergeObj (Json.mkObj [("checks",.arr checks),("changes",.arr #[])]),
     text := String.intercalate "\n" (["Equivalent typed executions from fresh."] ++ lines ++
      ["Review written obligations and live migrations separately. No source certificate was produced."])}

end Fox.CLI.Diff.Exact
