import Fox.Check.Review
import Lean.Data.Json

/- Read-only locations for the decision table. A shared handler can be
   compiled for several states, and several guards can share one line. -/
namespace Fox.Branch
open Lean (Json toJson)

abbrev Key := String × String × Nat
abbrev Hits := Std.HashSet Key

structure Location where
  state : String
  event : String
  index : Nat
  kind : String
  line : Nat
  deriving Lean.ToJson, Inhabited

private def locate (root : Node) (r : Route) (b : Rule) (i : Nat) : Location :=
  let (kind,line) := Review.stage root r b i
  ⟨r.state,r.event,i+1,kind,line⟩

-- Use only after the interpreter has accepted a step. Fail closed if
-- the table stops agreeing with it, even for an implicit refusal.
private def selected (m : Program) (s e : Record) (a : Answer) :
    Check (Route × Rule × Nat) := do
  let route ← m.route s.tag e.tag
  let env := s.assignment "state" ++ e.assignment "event"
  let [(b,i)] := route.rules.zipIdx.filter fun (b,_) => b.enabled.holds env
    | throw s!"inconclusive: no unique branch for {route.title}"
  unless evaluateAnswer env b.result == a do
    throw s!"inconclusive: branch disagrees with runtime for {route.title}"
  return (route,b,i)

def hit (m : Program) (s e : Record) (a : Answer) : Check Key := do
  let (_,_,i) ← selected m s e a
  return (s.tag,e.tag,i)

def explain (m : Program) (root : Node) (s e : Record) (a : Answer) : Check Json := do
  let (r,b,i) ← selected m s e a
  let env := s.assignment "state" ++ e.assignment "event"
  let contracts := (r.claims.filter (·.condition.holds env)).map fun c =>
    Json.mkObj [("name",toJson c.label),("line",toJson (Review.contractLine m c.label)),
      ("exact",toJson c.exact)]
  return (toJson (locate root r b i)).setObjVal! "contracts" (toJson contracts)

structure Coverage where
  covered : Array Location := #[]
  missed : Array Location := #[]
  defaults : Array Location := #[]
  deriving Inhabited

def coverage (m : Program) (root : Node) (hits : Hits) : Coverage := Id.run do
  let mut result : Coverage := {}
  for r in m.routes do
    for (b,i) in r.rules.zipIdx do
      let hit := hits.contains (r.state,r.event,i)
      if r.explicit then
        let loc := locate root r b i
        if hit then result := {result with covered := result.covered.push loc}
        else result := {result with missed := result.missed.push loc}
      else if hit then
        result := {result with defaults := result.defaults.push (locate root r b i)}
  return result

def Coverage.total (c : Coverage) := c.covered.size + c.missed.size

instance : Lean.ToJson Coverage where
  toJson c := Json.mkObj [("covered",toJson c.covered.size),("total",toJson c.total),
    ("hits",toJson c.covered),("missed",toJson c.missed),("defaults",toJson c.defaults)]

end Fox.Branch
