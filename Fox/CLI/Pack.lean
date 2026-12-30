import Fox.CLI.Decision
import Fox.Application.Prepared

/- A deployment artifact contains decisions and boundary types. Keep solver
   queries, proof generation, input discovery and authoring in the full CLI. -/
namespace Fox.CLI.Pack
open Lean (Json toJson)

def expr : Expr → Json
  | .num x => .arr #[.str "i", .str (toString x)]
  | .truth b => .arr #[.str "b", .bool b]
  | .var k => .arr #[.str "v", .str k]
  | .choose p x y => .arr #[.str "?", expr p, expr x, expr y]
  | .op op x y => .arr #[.str op, expr x, expr y]

private def record (r : Record) : Json :=
  Json.mkObj [("tag", .str r.tag),
    ("fields", Json.mkObj (r.fields.map fun (name, value) => (name, expr value)))]

private def answer : Answer → Json
  | .reject code => Json.mkObj [("reject", .str code)]
  | .commit t ws => Json.mkObj [("next", record t), ("work", toJson (ws.map record))]

private def route (r : Prepared.Entry) : Json :=
  let rules := r.rules.map fun b =>
    Json.mkObj [("guard", expr b.enabled), ("answer", answer b.result)]
  Json.mkObj [("state", .str r.state), ("event", .str r.event), ("domain", expr r.domain),
    ("reversible", .bool r.reversible), ("rules", toJson rules)]

private def schema (s : Schema) : Json :=
  Json.mkObj (s.map fun (tag, fields) =>
    (tag, Json.mkObj (fields.map fun (k,ty) => (k,.str ty))))

private def domain (scalars : Table Node) (ty : String) (d : Domain) : Check Json := do
  let bounds := fun (lo hi : Nat) (kind : String) (extra : List (String × Json)) =>
    Json.mkObj ([("kind",.str kind),("lo",.str (toString lo)),("hi",.str (toString hi))] ++ extra)
  match d with
  | .key => return Json.mkObj [("kind", .str "key")]
  | .instant => return bounds 0 (2^63-1) "instant" []
  | .number lo hi =>
    if ty == Boolean.storage then return bounds lo hi "bool" []
    let some dom := scalars.lookup ty | return bounds lo hi "int" []
    if dom.has "|" then return bounds lo hi "choice" [("names",toJson dom.names)]
    let some price := Decimal.literal (dom.word 2) | throw s!"unsupported scalar type {ty}"
    unless price.exponent > 0 && price.exponent ≤ 100000 do
      throw s!"cannot pack {ty} with decimal scale {price.exponent}, expected 1 through 100000"
    return bounds lo hi "decimal" [("scale",toJson price.exponent)]

-- Match the compact reader's depth limit. The enclosing records count too.
def fitsDepth : Nat → Json → Bool
  | 0, .arr _ | 0, .obj _ => false
  | n+1, .arr a => a.all (fitsDepth n)
  | n+1, .obj o => o.toList.all (fun (_,v) => fitsDepth n v)
  | _, _ => true

def exportPolicy (p : DecisionPolicy) : Check Json := do
  let m := p.program
  let policy := Prepared.lower m
  let types ← m.types.mapM fun (name,d) => do pure (name, ← domain p.types name d)
  let invariants := m.invs.map fun (tag,_) => (tag,expr (m.inv tag))
  let timers := policy.timers.map fun (tag,ms) => (tag,Json.str (toString ms))
  let plan := Json.mkObj [
    ("format",.str "vowfox.turn/1"),("module",.str m.name),
    ("types",Json.mkObj types),("states",schema m.states),
    ("events",schema m.events),("sinks",schema m.sinks),
    ("invariants",Json.mkObj invariants),("timers",Json.mkObj timers),
    ("undo",.bool policy.canUndo),("routes",toJson (policy.routes.map route))]
  unless fitsDepth 127 plan do
    throw "cannot pack a plan deeper than 127 JSON containers, simplify nested expressions"
  return plan

end Fox.CLI.Pack
