import Fox.Decision.Compile
import Std.Data.HashSet

/- Inputs around every comparison of a route: just below the limit, on it and
   just above it, where this comparison alone decides the answer. -/
namespace Fox.Codegen.Limits

private def comparisons (x : Expr) : List Expr :=
  match x with
  | .choose p a b => comparisons p ++ comparisons a ++ comparisons b
  | .op o a b =>
    if ["==","!=","<","<=",">",">="].contains o then [x] else comparisons a ++ comparisons b
  | _ => []

private def flip (atom x : Expr) : Expr :=
  if x == atom then Expr.not' x else
  match x with
  | .choose p a b => .choose (flip atom p) (flip atom a) (flip atom b)
  | .op o a b => .op o (flip atom a) (flip atom b)
  | _ => x

private def update (change : Expr → Expr) (r : Record) : Record :=
  {r with fields := r.fields.map fun (name,x) => (name,change x)}

private abbrev Rules := List (Expr × Answer)

private def rewrite (r : Route) (change : Expr → Expr) : Rules :=
  r.rules.map fun b => (change b.enabled, match b.result with
    | .reject code => .reject code
    | .commit state requests => .commit (update change state) (requests.map (update change)))

private def answers (rules : Rules) (env : Assignment) : List Answer :=
  (rules.filter (·.1.holds env)).map fun (_,a) => evaluateAnswer env a

private def atoms (r : Route) : List Expr :=
  let values := r.rules.flatMap fun b =>
    match b.result with
    | .reject _ => [b.enabled]
    | .commit state requests => b.enabled :: (state :: requests).flatMap (·.fields.map (·.2))
  (values.flatMap comparisons).eraseDups

private def gap (atom : Expr) (env : Assignment) : Int :=
  match atom with
  | .op _ a b => a.val env - b.val env
  | _ => 0

/-- Values of one field one below the limit, on it and one above. With a factor in the rule
    these may fall between two whole numbers, so another field moves up or down to reach them. -/
private def around (atom : Expr) (env : Assignment) : List Assignment :=
  atom.names.flatMap fun name =>
    let start := fun env => gap atom ((name,0) :: env)
    let slope := gap atom ((name,1) :: env) - start env
    if slope == 0 then [] else
      let shifted := [1,-1].map fun (sign : Int) => atom.names.flatMap fun other =>
        (List.range (min slope.natAbs 100)).map fun n =>
          (other,(env.lookup other).getD 0 + sign * Int.ofNat n) :: env
      let exact := [0,1,-1].flatMap fun target => shifted.filterMap fun envs => do
        let env ← envs.find? fun env => (target - start env) % slope == 0
        return (name,(target - start env) / slope) :: env
      let limit := (-start env).fdiv slope
      exact ++ [limit,limit+1].map fun x => (name,x) :: env

/-- One input per comparison and side of its limit, as close to the limit as the search gets. -/
def inputs (r : Route) (keys : List String) (valid : Assignment → Bool)
    (starts : List Assignment) : List Assignment := Id.run do
  let atoms := atoms r
  let rules := rewrite r id
  let names := (starts.flatMap (·.map (·.1)) ++ atoms.flatMap (·.names)).eraseDups
  let mut seen : Std.HashSet Assignment := {}
  let mut tries := #[]
  for env in starts ++ (starts.flatMap fun env => atoms.flatMap (around · env)).filter valid do
    -- One value per field, so that equal inputs compare as equal.
    let env := names.map fun name => (name,(env.lookup name).getD 0)
    if seen.contains env then continue
    seen := seen.insert env
    tries := tries.push env
  let mut found := []
  for atom in atoms do
    let flipped := rewrite r (flip atom)
    let decides := fun env => valid env && answers rules env != answers flipped env
    let onLimit := found.any fun env => gap atom env == 0 && decides env
    let sides := if atom.names.any keys.contains then [[0],[1,-1]] else [[-1],[0],[1]]
    let mut missing := if onLimit then sides.erase [0] else sides
    let mut hits := []
    for env in tries do
      if missing.isEmpty then break
      for next in around atom env do
        let some side := missing.find? (·.contains (gap atom next).sign) | continue
        if decides next then
          missing := missing.erase side
          hits := (side,next) :: hits
    found := (sides.filterMap fun side => hits.lookup side).reverse ++ found
  return found.reverse

end Fox.Codegen.Limits
