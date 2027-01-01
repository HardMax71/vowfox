import Fox.CLI.LiveReview
import Fox.CLI.Conversion
import Fox.Migration.Decoded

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
  let age ← readAs saved "ageMs"
  if Decoded.accepts p.program s then return ⟨s,k,age⟩
  throw "The decoded current or undo record does not represent a valid state."

theorem read_valid {p saved value} (ok : read p saved = .ok value) :
    decodeFrame p saved = .ok (value.frame,value.keys) ∧
    readAs saved "ageMs" = .ok value.age ∧ Decoded.accepts p.program value.frame := by
  unfold read at ok
  obtain ⟨_,_,ok⟩ := Check.bind_ok ok
  obtain ⟨⟨frame,keys⟩,decoded,ok⟩ := Check.bind_ok ok
  obtain ⟨age,elapsed,ok⟩ := Check.bind_ok ok
  by_cases valid : Decoded.accepts p.program frame
  · simp [valid,Pure.pure,Except.pure] at ok
    cases ok
    exact ⟨decoded,elapsed,valid⟩
  · simp [valid] at ok

def load (p : DecisionPolicy) (key : String) (ids : List String) (data : Json) :=
  LiveReview.batch p.program.name key ids data fun row => do
    let saved ← row.getObjVal? "saved"
    return (saved.compress,← read p saved)

def Supplied (p : DecisionPolicy) (raw : Json) (id : String) (row : Row Stored) : Prop :=
  ∃ (inputs : List Json) (entry saved : Json), readAs raw "rows" = .ok inputs ∧ entry ∈ inputs ∧
    readAs entry "caseId" = .ok id ∧ readAs entry "revision" = .ok row.revision ∧
    entry.getObjVal? "saved" = .ok saved ∧ saved.compress = row.wire ∧ read p saved = .ok row.root

theorem supplied {a key ids raw batch id row} (loaded : load a key ids raw = .ok batch)
    (found : batch.rows.lookup id = some row) :
    Supplied a raw id row ∧ Decoded.accepts a.program row.root.frame := by
  obtain ⟨inputs,entry,array,here,ident,rev,ok⟩ := LiveReview.batch_decoded loaded found
  obtain ⟨saved,atEntry,ok⟩ := Check.bind_ok ok
  obtain ⟨root,decoded,ok⟩ := Check.bind_ok ok
  change Except.ok (saved.compress,root) = Except.ok (row.wire,row.root) at ok
  obtain ⟨wire,rfl⟩ := Prod.mk.inj (Except.ok.inj ok)
  exact ⟨⟨inputs,entry,saved,array,here,ident,rev,atEntry,wire,decoded⟩,(read_valid decoded).2.2⟩

def move (f : Map) (s : Stored) : Stored := {s with frame := Simulation.frame f s.frame}

def encode (p : DecisionPolicy) (s : Stored) : Check Json := do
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
    {b : DecisionPolicy} {f : Map} {P : Stored → Prop}
    {checks : List (Evidence P)}
    {out : Live K (Row Stored)} {rows : Table Reissue.Snapshot}
    (approvedAll : Rows.install r name prior current (proposal old target checks) = .installed out)
    (made : Reissue.traverse (issue b f) current.rows = .ok rows) :
    (rows.map Prod.fst).Perm (r.keys.map name) ∧
    ∀ k, ∃ item, rows.lookup (name k) = some item ∧
      item.revision = (out.records k).revision ∧
      read b item.saved = .ok (move f (out.records k).root) ∧
      P (out.records k).root := by
  have matched := (approved approvedAll).2.1
  obtain ⟨keys,get⟩ := Reissue.traversed made
  refine ⟨keys ▸ matched.2.1,?_⟩
  intro k
  obtain ⟨item,here,issued⟩ := get _ _ (matched.2.2.2 k)
  exact ⟨item,here,(reload issued).1,(reload issued).2,(approved approvedAll).2.2.2.2 k⟩

-- The old and new decoders, the selected result and the inverse refer
-- to the very same row. The continuation proof uses the same forward map.
structure Converted (a b : DecisionPolicy) (raw : Json) (id : String) (row : Row Stored)
    (item : Reissue.Snapshot) (rs : Guarded.Rules) (f g : Map)
    (allowed : Ordinary.Event → Prop) : Prop where
  source : Supplied a raw id row
  revision : item.revision = row.revision
  target : read b item.saved = .ok (move f row.root)
  represented : ∀ r ∈ row.root.frame.current :: row.root.frame.stack,
    Guarded.Admitted a.program r ∧ Guarded.Admitted b.program (f r)
  selected : ∀ r ∈ row.root.frame.current :: row.root.frame.stack,
    Migration.Conversion.select rs r = [f r]
  restored : move g (move f row.root) = row.root
  future : Safe a.machine b.machine f allowed row.root.frame

theorem Converted.origin {a b raw id row item rs f g allowed mapping}
    (ok : Converted a b raw id row item rs f g allowed)
    (parsed : Conversion.parse a.program b.program mapping = .ok rs)
    {r} (mem : r ∈ row.root.frame.current :: row.root.frame.stack) :
    Conversion.Origin a.program b.program mapping rs r (f r) :=
  Conversion.origin parsed (ok.selected r mem)

theorem converted {K : Type} {r : Roster K} {name : K → String}
    {prior current : Rows.Batch (Row Stored)} {old target : Edition}
    {a b : DecisionPolicy} {key ids raw rs f allowed}
    {method : Decoded.Method a.program b.program rs f}
    {checks : List (Evidence (fun s : Stored =>
      Safe a.machine b.machine f allowed s.frame ∧ method.acceptsRoot s.frame))}
    {out : Live K (Row Stored)} {rows : Table Reissue.Snapshot}
    (loaded : load a key ids raw = .ok current)
    (approvedAll : Rows.install r name prior current (proposal old target checks) = .installed out)
    (made : Reissue.traverse (issue b f) current.rows = .ok rows) :
    (rows.map Prod.fst).Perm (r.keys.map name) ∧
    ∀ k, ∃ item, rows.lookup (name k) = some item ∧
      Converted a b raw (name k) (out.records k) item rs f method.back allowed := by
  obtain ⟨keys,get⟩ := complete approvedAll made
  refine ⟨keys,?_⟩
  intro k
  obtain ⟨item,here,rev,targetRead,safe,root⟩ := get k
  obtain ⟨oldRow,oldValid⟩ := supplied loaded ((approved approvedAll).2.1.2.2.2 k)
  have newValid := (read_valid targetRead).2.2
  obtain ⟨one,restored⟩ := method.sound oldValid root
  refine ⟨item,here,oldRow,rev,targetRead,?_,one,?_,safe⟩
  · intro r h
    refine ⟨(Decoded.represented (List.all_eq_true.mp oldValid r h)).1,
      (Decoded.represented (List.all_eq_true.mp newValid (f r) ?_)).1⟩
    exact List.mem_map_of_mem (f := f) h
  · simp [move,restored]

end Fox.CLI.LiveLayout
