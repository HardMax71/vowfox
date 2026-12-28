import Fox.Codegen

open Fox System

abbrev Gen := StateM StdGen

private def below (n : Nat) : Gen Nat := modifyGet (randNat · 0 (n-1))

private def pick (first : String) (rest : List String) : Gen String :=
  return (first :: rest).getD (← below (rest.length+1)) first

private def count : Nat → Gen String
  | 0 => pick "state.a" ["state.b", "event.a", "event.b"]
  | n+1 => do
    let x ← count n
    if (← below 4) == 0 then return s!"({x}) * {← pick "2" ["3"]}"
    return s!"({x}) {← pick "+" ["-"]} ({← count n})"

-- Linters refuse a repeated condition and a stacked "not", so each position has its own test.
private def test : Nat → Nat → Gen String
  | 0, leaf => do
    match leaf, ← below 2 with
    | 0, 0 => return "state.flag"
    | 1, 0 => return "event.flag"
    | 2, 0 => return s!"event.color {← pick "==" ["!="]} state.color"
    | _, _ => return s!"{← count 2} {← pick "==" ["!=", "<", "<=", ">", ">="]} {← count 1}"
  | n+1, leaf => do
    let x ← test n (2*leaf)
    let op ← pick "implies" ["and", "and", "or", "or"]
    return s!"({x}) {op} {← pick "" ["", "not "]}({← test n (2*leaf+1)})"

-- The second guard excludes the first one, because the interpreter wants exactly one answer.
private def program (seed : Nat) : Gen String := do
  let low ← below 3
  let high ← pick "9" ["40", "1000", "2147483647"]
  let total ← count 2
  let first := s!"({← test 2 0}) and {total} >= {low} and {total} <= {high}"
  return s!"module Random.P{seed}
key Case
type Count = Int[{low}..{high}]
type Color = Red | Blue | Gold
source Desk = Open(a: Count, b: Count, color: Color, flag: Bool) | Ask(a: Count, b: Count, color: Color, flag: Bool)
sink Mail = Note(total: Count, flag: Bool)
process Machine by Case \{
  state Waiting(a: Count, b: Count, color: Color, flag: Bool) | Done
  start Desk.Open -> Waiting(a = event.a, b = event.b, color = event.color, flag = event.flag)
  in Waiting \{
    on Desk.Ask \{
      when {first} -> Done emit Mail.Note(total = {total}, flag = {← test 1 0})
      when not ({first}) and ({← test 2 0}) -> reject Small
      else -> Waiting(a = event.b, b = state.a, color = event.color, flag = {← test 1 0})
    }
    after 5min -> Done
  }
  otherwise reject Closed
}
"

-- A program with a branch that no input reaches is not valid Fox, so the next seed replaces it.
def main (args : List String) : IO Unit := do
  let [out,size] := args | throw <| IO.userError "expected output directory and number of programs"
  let some size := size.toNat? | throw <| IO.userError s!"bad number of programs: {size}"
  let mut kept := 0
  for seed in [1:10*size] do
    if kept == size then break
    let source := (program seed |>.run (mkStdGen seed)).1
    try
      let model ← IO.ofExcept (← loadSnapshot out source).compile
      if (← solve (Codegen.testQueries model).toArray).all (·.sat) then
        IO.FS.writeFile (FilePath.mk out / s!"p{seed}.fox") source
        kept := kept + 1
    catch e => throw <| IO.userError s!"{e}\n{source}"
  unless kept == size do throw <| IO.userError s!"only {kept} of {size} random programs are valid"
