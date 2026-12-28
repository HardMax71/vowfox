import Fox.Decision.Compile
import Std.Data.HashSet

/- Inputs around every comparison of a route: just below the limit, on it and
   just above it, where this comparison alone decides the answer.
   Around a rounding: the last input before the result changes and the first after. -/
namespace Fox.Codegen.Limits

private def comparisons (x : Expr) : List Expr :=
  match x with
  | .choose p a b => comparisons p ++ comparisons a ++ comparisons b
  | .op o a b =>
    if ["==","!=","<","<=",">",">="].contains o then [x] else comparisons a ++ comparisons b
  | _ => []

private def swap (atom new x : Expr) : Expr :=
  if x == atom then new else
  match x with
  | .choose p a b => .choose (swap atom new p) (swap atom new a) (swap atom new b)
  | .op o a b => .op o (swap atom new a) (swap atom new b)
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

private def values (r : Route) : List Expr :=
  r.rules.flatMap fun b => b.enabled :: Answer.values b.result

private def gap (atom : Expr) (env : Assignment) : Int :=
  match atom with
  | .op _ a b => a.val env - b.val env
  | _ => 0

/-- How far a field has to move for every rounding to move by a whole number. -/
private def period (name : String) (env : Assignment) : Expr → Int
  | .choose p a b =>
    let values : Int := (period name env a).lcm (period name env b)
    values.lcm (period name env p)
  | .op o a b =>
    let inner : Int := (period name env a).lcm (period name env b)
    if roundings.contains o then
      let slope := a.val ((name,inner) :: env) - a.val ((name,0) :: env)
      inner * (b.val env / slope.gcd (b.val env))
    else inner
  | _ => 1

private def firstTrue (test : Int → Bool) (lo hi : Int) : Int := Id.run do
  let mut lo := lo
  let mut hi := hi
  while hi - lo > 1 do
    let mid := (lo + hi) / 2
    if test mid then hi := mid else lo := mid
  return hi

/-- Values of one field one below the limit, on it and one above. With a factor in the rule
    these may fall between two whole numbers, so another field moves up or down to reach them. -/
private def around (atom : Expr) (env : Assignment) : List Assignment :=
  atom.names.flatMap fun name =>
    let period := period name env atom
    let start := fun env => gap atom ((name,0) :: env)
    let slope := gap atom ((name,period) :: env) - start env
    if slope == 0 then [] else
      let shifted := [1,-1].map fun (sign : Int) => atom.names.flatMap fun other =>
        (List.range (min slope.natAbs 100)).map fun n =>
          (other,(env.lookup other).getD 0 + sign * Int.ofNat n) :: env
      let exact := [0,1,-1].flatMap fun target => shifted.filterMap fun envs => do
        let env ← envs.find? fun env => (target - start env) * period % slope == 0
        return (name,(target - start env) * period / slope) :: env
      let limit := (-start env * period).fdiv slope
      let near := if period == 1 then [limit,limit+1] else
        let signed := fun x => gap atom ((name,x) :: env) * slope.sign
        [fun x => decide (signed x ≥ 0), fun x => decide (signed x > 0)].flatMap fun test =>
          let first := firstTrue test (limit - 2*period) (limit + 2*period)
          [first-1,first]
      exact ++ near.map fun x => (name,x) :: env

/-- How far from zero a rounding moves from 0 to 1. -/
private def tip (mode : String) (d : Int) : Int :=
  match mode with | "round_down" => d | "round_up" => 1 | _ => (d+1)/2

private structure Side where
  negative : Bool
  after : Bool
  deriving BEq

/-- With a rate of 5 / 100 the value before rounding moves in steps of 5.
    A rounding inside moves by whole numbers, so it counts like a field of its own. -/
private def grain (x : Expr) (d : Int) (env : Assignment) : Int :=
  let flat := fun (x : Expr) => x.rounded.foldl (fun x atom => swap atom (.num 0) x) x
  let fields := (flat x).names.map fun name =>
    (flat x).val ((name,1) :: env) - (flat x).val ((name,0) :: env)
  let inner := x.rounded.map fun atom => (flat (swap atom (.num 1) x)).val env - (flat x).val env
  (fields ++ inner).foldl (fun n step => n.gcd step) d

private def sideOf (atom : Expr) (env : Assignment) : Option Side := do
  let .op mode x (.num d) := atom | none
  let value := x.val env
  let past := value.natAbs - tip mode d
  if past ≥ 0 && past % d < grain x d env then some ⟨value < 0,true⟩
  else if (-past - 1) % d < grain x d env then some ⟨value < 0,false⟩
  else none

private def inverse (a m : Nat) : Nat :=
  if h : a ≤ 1 then a else (1 + m * (a - inverse (m % a) a)) / a
termination_by a
decreasing_by exact Nat.mod_lt m (by omega)

/-- Values of one field right before and right after a rounding moves on. -/
private def aroundRounding (atom : Expr) (env : Assignment) : List Assignment := Id.run do
  let .op mode x (.num d) := atom | return []
  x.names.flatMap fun name =>
    let step := period name env x
    let base := (env.lookup name).getD 0 % step
    let start := x.val ((name,base) :: env)
    let slope := x.val ((name,base+step) :: env) - start
    if slope == 0 then [] else
      let common := slope.gcd d
      let period := slope.natAbs / common
      let inverse := inverse (d.natAbs / common % period) period
      let here := (x.val env).natAbs / d
      [1,-1].flatMap fun (sign : Int) =>
        let last := (sign*start - tip mode d) / common
        [last+1,last].flatMap fun (offset : Int) =>
          let first := offset * inverse % period
          let near := here - (here - first) % period
          let steps := [first,first+period,near-period,near,near+period,near+2*period]
          -- Half to even differs from round_half_up after an even step, from round_down after an odd one.
          let (even,odd) := steps.partition (· % 2 == 0)
          (if mode == "round_down" then odd ++ even else even ++ odd).map fun k =>
            (name,base + step * (sign * (k*d - offset*common) / slope)) :: env

/-- The first input for each side that decides the answer. -/
private def search {σ} [BEq σ] (tries : Array Assignment) (sides : List σ) (side : Assignment → Option σ)
    (next : Assignment → List Assignment) (decides : Assignment → Bool) : List Assignment := Id.run do
  let mut missing := sides
  let mut hits := []
  for env in tries do
    if missing.isEmpty then break
    for next in next env do
      let some side := side next | continue
      if missing.contains side && decides next then
        missing := missing.erase side
        hits := (side,next) :: hits
  return sides.filterMap fun side => hits.lookup side

/-- One input per side of a limit or a rounding, as close to it as the search gets. -/
def inputs (r : Route) (keys : List String) (valid : Assignment → Bool)
    (starts : List Assignment) : List Assignment := Id.run do
  let atoms := ((values r).flatMap comparisons).eraseDups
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
    let flipped := rewrite r (swap atom (Expr.not' atom))
    let decides := fun env => valid env && answers rules env != answers flipped env
    let onLimit := found.any fun env => gap atom env == 0 && decides env
    let sides := if atom.names.any keys.contains then [[0],[1,-1]] else [[-1],[0],[1]]
    let side := fun env => sides.find? (·.contains (gap atom env).sign)
    let missing := if onLimit then sides.erase [0] else sides
    found := (search tries missing side (around atom) decides).reverse ++ found
  let rounded := ((values r).flatMap (·.rounded)).eraseDups
  for atom in rounded do
    let users := atoms.filter (·.rounded.contains atom)
    let inner := atom.rounded.erase atom
    let outer := rounded.filter fun other => other != atom && other.rounded.contains atom
    let move := fun others env => env :: ((others.flatMap (aroundRounding · env)).filter valid).eraseDups
    let next := fun env =>
      let near := (move inner env).flatMap fun env => (aroundRounding atom env).flatMap (move outer)
      near.eraseDups.flatMap fun env => env :: users.flatMap (around · env)
    let decides := fun env => valid env && (sideOf atom env).any fun s =>
      let other := atom.val env + (if s.negative == s.after then 1 else -1)
      answers rules env != answers (rewrite r (swap atom (.num other))) env
    let sides := [Side.mk false false,⟨false,true⟩,⟨true,false⟩,⟨true,true⟩]
    found := (search tries sides (sideOf atom) next decides).reverse ++ found
  return found.reverse

end Fox.Codegen.Limits
