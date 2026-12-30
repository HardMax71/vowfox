import Fox.CLI.LiveReview
import Fox.Migration.FrameMap
import Fox.Migration

namespace Fox.CLI.LiveLayout
open Lean (toJson Json)
open Recorded Fox.Migration Fox.Migration.Cohort Fox.Migration.Review Fox.Equivalence
open FrameMap

structure Stored where
  frame : Ordinary.State
  keys : Keys
  age : Nat
  deriving DecidableEq

def read (p : DecisionPolicy) (saved : Json) : Check Stored := do
  LiveReview.required saved ["state","fields","ageMs","stack"]
  let (s,k) ← decodeFrame p saved
  return ⟨s,k,← readAs saved "ageMs"⟩

def move (f : Map) (s : Stored) : Stored := {s with frame := Simulation.frame f s.frame}

private def encode (p : DecisionPolicy) (s : Stored) : Check Json := do
  let emit := recordOf p.program p.types s.keys p.program.states "state"
  let current ← emit s.frame.current
  let stack ← s.frame.stack.mapM emit
  return (current.setObjVal! "stack" (toJson stack)).setObjVal! "ageMs" (toJson s.age)

def issue (p : DecisionPolicy) (f : Map) (_ : String) (row : Row Stored) :
    Check Reissue.Snapshot := do
  let value := move f row.root
  let saved ← encode p value
  unless (← read p saved) = value do throw "The mapped frame changed on reload."
  return ⟨row.revision,saved⟩

theorem reload {p f id row item} (ok : issue p f id row = .ok item) :
    item.revision = row.revision ∧ read p item.saved = .ok (move f row.root) := by
  unfold issue at ok
  cases h : encode p (move f row.root) with
  | error => simp [h,Bind.bind,Except.bind] at ok
  | ok raw =>
    cases e : read p raw with
    | error => simp [h,e,Bind.bind,Except.bind] at ok
    | ok x =>
      by_cases same : x = move f row.root <;>
        simp [h,e,same,Bind.bind,Except.bind,Pure.pure,Except.pure] at ok
      cases ok
      exact ⟨rfl,same ▸ e⟩

theorem complete {K : Type} {r : Roster K} {name : K → String}
    {prior current : Rows.Batch (Row Stored)} {old target : Edition}
    {a : Ordinary.Model} {b : DecisionPolicy} {f : Map} {allowed : Ordinary.Event → Prop}
    {checks : List (Evidence (fun s : Stored => Safe a b.machine f allowed s.frame))}
    {out : Live K (Row Stored)} {rows : Table Reissue.Snapshot}
    (approvedAll : Rows.install r name prior current (proposal old target checks) = .installed out)
    (made : Reissue.traverse (issue b f) current.rows = .ok rows) :
    (rows.map Prod.fst).Perm (r.keys.map name) ∧
    ∀ k, ∃ item, rows.lookup (name k) = some item ∧
      item.revision = (out.records k).revision ∧
      read b item.saved = .ok (move f (out.records k).root) ∧
      Safe a b.machine f allowed (out.records k).root.frame := by
  have matched := (approved approvedAll).2.1
  obtain ⟨keys,get⟩ := Reissue.traversed made
  refine ⟨keys ▸ matched.2.1,?_⟩
  intro k
  obtain ⟨item,here,issued⟩ := get _ _ (matched.2.2.2 k)
  exact ⟨item,here,(reload issued).1,(reload issued).2,(approved approvedAll).2.2.2.2 k⟩

private def assess (a b : DecisionPolicy) (f : Map) (ids : List String) (target : Edition)
    (prior current : Rows.Batch (Row Stored)) (allowed : Ordinary.Event → Prop)
    (inspect : LiveReview.Inspect (fun s : Stored => Safe a.machine b.machine f allowed s.frame)) :
    Check Result :=
  LiveReview.gate ids target prior current inspect fun _ => do
    let issued ← Reissue.traverse (issue b f) current.rows
    return LiveReview.replacementRows target.number issued

private def evaluate (left right : Report) (raw : Json) (source : String) : Check Result := do
  LiveReview.required raw ["roster","targetEdition","reviewed","current"]
  let ids ← readAs raw "roster"
  let a := { (← prepareDecision left) with machine := left.program.runtime }
  let b := { (← prepareDecision right) with machine := right.program.runtime }
  unless (← left.snapshot.resolve).2 == (← right.snapshot.resolve).2 do
    throw "Migration changes nominal type origins."
  let layout ← Migration.plan a.root (← Parser.parse source) b.root
  let key := fun (s : Snapshot) => toString (hash (s.source,s.libraries))
  let load := fun data => LiveReview.batch a.program.name (key left.snapshot) ids data fun row => do
    let saved ← row.getObjVal? "saved"
    return (saved.compress,← read a saved)
  let prior ← load (← raw.getObjVal? "reviewed")
  let current ← load (← raw.getObjVal? "current")
  let target : Edition := ⟨b.program.name,← readAs raw "targetEdition",key right.snapshot⟩
  let rename := tags layout.states
  if layout.fields.all (fun (_,fs) => fs.all fun (u,v) => u == v) &&
      layout.states.all (fun (u,v) => rename u == v) then
    if ok : RouteMap.Compatible rename left.program right.program then
      let f := RouteMap.retag rename
      let law := RouteMap.agrees (injective layout.states) ok
      let summary := Json.mkObj [("method",toJson "state rename")]
      return ← assess a b f ids target prior current (fun _ => True) fun _ row =>
        .inr ⟨summary,structural law row.root.frame⟩
  let .ok es := Diff.Exact.alphabet a.program |
    return LiveReview.held "The layout needs a finite public input alphabet." true
  let f := layout.record
  assess a b f ids target prior current (· ∈ es) fun _ row =>
    match explore ((FrameMap.graph a.machine b.machine f es).rooted row.root.frame) with
    | .checked states edges h =>
      let report := Json.mkObj [("method",toJson "layout closure"),
        ("states",toJson states.length),("transitions",toJson edges)]
      .inr ⟨report,FrameMap.checked h⟩
    | .unresolved why => .inl (LiveReview.held why true)
    | .mismatch .. => .inl (LiveReview.held "The mapped turns do not close at this saved case." true)

def run (before after : LiveReview.Input) (raw : Json) (mapping : String) : Result :=
  let r := match before,after with
    | .inl a,.inl b => match evaluate a b raw mapping with
      | .ok result => result
      | .error msg => LiveReview.held msg
    | _,_ => LiveReview.held "Live layout changes require ordinary processes." true
  {r with details := r.details.mergeObj (Json.mkObj [("scope",toJson "supplied live population"),
    ("installed",toJson false),("certified",toJson false),("contractsCompared",toJson false)])}

end Fox.CLI.LiveLayout
