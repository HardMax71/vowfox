import Fox.Decision.Compile

namespace Fox
open Expr

structure Query where
  label : String
  formula : Expr
  witness : Bool := false
  deriving Inhabited, Repr, BEq, DecidableEq

def sameFields : Values → Values → Expr
  | [], [] => yes
  | (f,x) :: xs, (g,y) :: ys =>
    if f == g then conj (.op (.cmp .eq) x y) (sameFields xs ys) else no
  | _, _ => no

def sameWork : List Record → List Record → Expr
  | [], [] => yes
  | a :: xs, b :: ys =>
    if a.tag == b.tag then conj (sameFields a.fields b.fields) (sameWork xs ys) else no
  | _, _ => no

def Claim.met (c : Claim) (d : Answer) : Expr := Id.run do
  if c.forbidden != "" then return .truth (!d.work.any (·.tag == c.forbidden))
  match d with
  | .reject code => return .truth (c.reason == code)
  | .commit t ws =>
    if c.target != t.tag then return no
    let dest := match c.fields with
      | some fs => sameFields fs t.fields
      | none => replaceFields "next" t.fields c.guarantee
    return conj dest ((c.work.map (sameWork ws)).getD yes)

def Program.safeRecord (m : Program) (schema : Schema) (r : Record) : Expr :=
  match schema.lookup r.tag with
  | some fs => if fs.map Prod.fst == r.fields.map Prod.fst then m.bounds fs r.fields else no
  | none => no

def Program.safeOutput (m : Program) (d : Answer) : Expr :=
  match d with
  | .reject _ => yes
  | .commit t ws => conj (m.safeRecord m.states t) (every (ws.map (m.safeRecord m.sinks)))

def Route.title (r : Route) := r.state ++ " / " ++ r.event
def Route.coverage (r : Route) :=
  someOf ((r.claims.filter Claim.exact).map Claim.condition)

/-- A witness has to exist for a positive question. A negative question
    excludes every assignment, irrespective of the solver's return code. -/
def Query.Valid (q : Query) : Prop :=
  if q.witness then ∃ ρ, q.formula.Holds ρ else ∀ ρ, ¬q.formula.Holds ρ

def AllSatisfied (qs : List Query) := ∀ q ∈ qs, q.Valid

namespace VC

def inhabited (m : Program) (s : String × Fields) : Query :=
  ⟨"inhabited " ++ s.1, conj (m.bounds s.2 (fieldVars "state" s.2)) (m.inv s.1), true⟩

def exclude (r : Route) (label : String) (guard : Expr) : Query :=
  ⟨r.title ++ " " ++ label, conj r.domain guard, false⟩

def violation (r : Route) (b : Rule) (label : String) (predicate : Expr) :=
  exclude r s!"line {b.line} {label}" (conj b.enabled (not' predicate))

def invariant (m : Program) (r : Route) (b : Rule) (t : Record) (i : String × Expr) :=
  violation r b ("invariant " ++ i.1)
    (disj (not' (m.inv r.state)) (replaceFields "state" t.fields i.2))

def changesTimer (m : Program) (r : Route) (t : Record) :=
  r.state != t.tag && ((m.timers.lookup r.state).isSome || (m.timers.lookup t.tag).isSome)

def output (m : Program) (r : Route) (b : Rule) : List Query :=
  match b.result with
  | .reject _ => []
  | .commit t ws =>
    [violation r b "output range" (m.safeOutput b.result)] ++
    ((m.invs.lookup t.tag).getD []).map (invariant m r b t) ++
    (if r.reversible && !ws.isEmpty then [violation r b "reversible work" no] else []) ++
    (if r.reversible && changesTimer m r t then [violation r b "reversible timer change" no] else [])

def contract (r : Route) (b : Rule) (c : Claim) :=
  violation r b ("contract " ++ c.label) (disj (not' c.condition) (c.met b.result))

def feasible (r : Route) (b : Rule) : Query :=
  ⟨s!"{r.title} line {b.line} feasible branch", conj r.domain b.enabled, true⟩

def remaining (bs : List Rule) := someOf (bs.map Rule.enabled)

def overlap (r : Route) (b : Rule) (bs : List Rule) :=
  exclude r s!"line {b.line} guard overlap" (conj b.enabled (remaining bs))

def branches (m : Program) (r : Route) : List Rule → List Query
  | [] => []
  | b :: bs =>
    (if r.explicit then [feasible r b] else []) ++
    (if bs.isEmpty then [] else [overlap r b bs]) ++
    output m r b ++ r.claims.map (contract r b) ++ branches m r bs

def commits (b : Rule) := match b.result with | .commit .. => true | _ => false
def canCommit (r : Route) := conj r.domain (remaining (r.rules.filter commits))

def route (m : Program) (r : Route) : List Query :=
  [exclude r "guard gap" (not' (remaining r.rules))] ++
  (if m.complete then [exclude r "contract gap" (not' r.coverage)] else []) ++
  (if r.reversible then [⟨r.title ++ " reversible commit", canCommit r, true⟩] else []) ++
  branches m r r.rules

def opening (m : Program) : Query :=
  ⟨"opening commit", someOf ((m.routes.filter (·.state == "fresh")).map canCommit), true⟩

def premises (m : Program) := m.routes.flatMap fun r =>
  (r.claims.filter (·.label != "fallback")).map fun c => (c.label, conj r.domain c.condition)

def applicable (ps : Table Expr) (name : String) : Query :=
  ⟨"applicable " ++ name, someOf ((ps.filter (·.1 == name)).map Prod.snd), true⟩

end VC

-- Both the SMT script and the completeness proof use this very list.
def generateVCs (m : Program) : List Query :=
  let ps := VC.premises m
  m.states.map (VC.inhabited m) ++ m.routes.flatMap (VC.route m) ++ [VC.opening m] ++
    (ps.map Prod.fst).eraseDups.map (VC.applicable ps)

def obligations (m : Program) := (generateVCs m).toArray
end Fox
