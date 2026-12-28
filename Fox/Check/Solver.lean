import Fox.Decision.Obligations

namespace Fox

structure Finding where
  query : Query
  sat : Bool
  values : Table Int
  deriving Inhabited

abbrev Ask := Array Query → IO (Array Finding)

def Finding.matches (f : Finding) := f.sat == f.query.witness

def Finding.describe (f : Finding) : String :=
  let assignments := f.values.map fun (k,v) => s!"{k}={v}"
  let detail := if !f.sat then "no witness"
                else if assignments.isEmpty then "counterexample"
                else "counterexample " ++ String.intercalate ", " assignments
  f.query.label ++ "  " ++ detail

-- The same three definitions as in Fox/Decision/Rounding.lean.
private def rounding := "(define-fun round_down ((x Int) (d Int)) Int
  (div (ite (< x 0) (+ x (- d 1)) x) d))
(define-fun round_up ((x Int) (d Int)) Int
  (div (ite (< x 0) x (+ x (- d 1))) d))
(define-fun round_half_up ((x Int) (d Int)) Int
  (div (ite (< x 0) (+ x (div (- d 1) 2)) (+ x (div d 2))) d))\n"

def script (qs : Array Query) (models := false) : String := Id.run do
  let mut s := "(set-logic QF_LIA)\n(set-option :timeout 5000)\n" ++ rounding
  for q in qs do
    s := s ++ "; " ++ q.label ++ (if q.witness then " [expect sat]" else " [expect unsat]") ++ "\n(push 1)\n"
    let vars := q.formula.names
    for v in vars do s := s ++ s!"(declare-const {v} Int)\n"
    s := s ++ s!"(assert {q.formula.smt})\n(check-sat)\n"
    if models && !vars.isEmpty then
      s := s ++ "(get-value (" ++ String.intercalate " " vars ++ "))\n"
    s := s ++ "(pop 1)\n"
  return s

def proofToolchain := (include_str "../../lean-toolchain").trimAscii.toString

-- A release archive carries Z3, and the one for proofs carries our modules too. Lean comes from PATH.
def runtimeTool (name : String) : IO IO.Process.SpawnArgs := do
  let runtime := (← IO.appDir) / "runtime"
  unless ← runtime.isDir do return { cmd := name }
  let modules := runtime / "lib" / "lean"
  if name == "lean" && !(← modules.isDir) then
    throw <| IO.userError s!"inconclusive: this download can't run Lean proofs\n  \
      Get the archive with \"-proofs\" in its name from https://github.com/HardMax71/vowfox/releases \
      and install {proofToolchain} with Elan."
  let bundled := runtime / "bin" / name
  return { cmd := if ← bundled.pathExists then bundled.toString else name
           env := #[("ELAN_TOOLCHAIN", some proofToolchain),
                    ("LEAN_PATH", some modules.toString),
                    ("LEAN_SYSROOT", none)] }

private def z3 (text : String) : IO (List String) := do
  let child ← IO.Process.spawn { (← runtimeTool "z3") with args := #["-in","-smt2"], stdin := .piped, stdout := .piped, stderr := .inherit }
  let (input, child) ← child.takeStdin
  -- As in IO.Process.output, drain stdout even if every Lean worker is
  -- waiting for a child. A full pipe would otherwise block Z3 mid-query.
  let reader ← IO.asTask child.stdout.readToEnd .dedicated
  input.putStr (text ++ "(exit)\n")
  input.flush
  let code ← child.wait
  let out ← IO.ofExcept reader.get
  if code != 0 || (out.contains "(error") then
    throw <| IO.userError s!"Z3 failed ({code}) {out.take 400}"
  return (out.splitToList (fun c => c.isWhitespace || c == '(' || c == ')')).filter (· != "")

-- Never infer SAT from a missing response. Re-evaluate every assignment in Lean.
def replayModel (q : Query) (words : List String) : Check (Table Int × List String) := do
  let mut rest := words
  let mut env := []
  for name in q.formula.names do
    if rest.head? != some name then throw s!"missing value for {name}"
    rest := rest.drop 1
    let negative := rest.head? == some "-"
    if negative then rest := rest.drop 1
    let some n := rest.head?.bind String.toNat? | throw "invalid solver integer"
    env := (name, if negative then -(n:Int) else (n:Int)) :: env
    rest := rest.drop 1
  if !q.formula.holds env then throw s!"model replay failed for {q.label}"
  return (env.reverse, rest)

-- Only the solver work is shared. Every occurrence retains its label,
-- expected polarity and position in the independently checked proof tape.
def groupQueries (qs : Array Query) : Array Query × Array Nat := Id.run do
  let mut seen : Std.HashMap Expr Nat := {}
  let mut unique := #[]
  let mut slots := #[]
  for q in qs do
    if let some i := seen[q.formula]? then
      slots := slots.push i
    else
      seen := seen.insert q.formula unique.size
      slots := slots.push unique.size
      unique := unique.push q
  return (unique,slots)

private def solveBatch (all : Array Query) : IO (Array Finding) := do
  let (qs,slots) := groupQueries all
  let replies ← z3 (script qs)
  if replies.length != qs.size then throw <| IO.userError "incomplete Z3 response"
  let mut positive := #[]
  let mut errors := #[]
  for q in qs, r in replies, i in [:qs.size] do
    if r == "sat" then positive := positive.push q
    else if r != "unsat" then
      for original in all, j in slots do
        if j == i then errors := errors.push s!"query {i+1}, {original.label}: {r}"
  if !errors.isEmpty then
    throw <| IO.userError (s!"Z3 reported no decision ({qs.size} distinct queries, 5000 ms limit each)\n" ++
      String.intercalate "\n" errors.toList)
  let output ← if positive.isEmpty then pure [] else z3 (script positive true)
  let mut rest := output
  let mut results := #[]
  for q in qs, r in replies do
    let mut env := []
    if r == "sat" then
      if rest.head? != some "sat" then throw <| IO.userError s!"unstable solver response for {q.label}"
      let (vs, words) ← IO.ofExcept (replayModel q (rest.drop 1))
      env := vs
      rest := words
    results := results.push (Finding.mk q (r == "sat") env)
  if !rest.isEmpty then throw <| IO.userError "unexpected solver output"
  return all.zipWith (fun q i => {results[i]! with query := q}) slots

def solve (qs : Array Query) : IO (Array Finding) := do
  if qs.isEmpty then return #[]
  try solveBatch qs
  catch e =>
    throw <| IO.userError s!"inconclusive: solver batch starting at {qs[0]!.label} ({qs.size} queries)\n{e}"

end Fox
