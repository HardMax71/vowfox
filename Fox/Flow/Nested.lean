import Fox.Decision.Language

namespace Fox.Flow.Nested

private def rename (n : Node) (i : Nat) (name : String) : Node :=
  .mk n.kind n.line (n.parts.set! i (.mk name n.line #[]))

-- A longer name nests to the right. Merge it into one participant name.
private def merge (n : Node) : Node := n.fold fun kind line parts =>
  let n := Node.mk kind line ⟨parts⟩
  if kind == "place" || (kind == "endpoint" && (n.arg 2).kind == "endpoint") then
    rename (n.arg 2) 0 (n.word 0 ++ "." ++ (n.arg 2).word 0)
  else n

-- Put the alias in front of every name and report problems at the `use` line.
private def within (role : String) (line : Nat) (n : Node) : Node :=
  let states := n.kind == "constraint" || n.kind == "assertion"
  let n := n.fold fun kind _ parts =>
    let n := Node.mk kind line ⟨parts⟩
    if kind == "endpoint" || (kind == "port" && states) then rename n 0 (role ++ "." ++ n.word 0) else n
  if n.kind == "participant" then rename n 3 (role ++ "." ++ n.word 3)
  else if n.has "capacity" || (n.kind == "inlet" && !n.has "endpoint") then rename n 1 (role ++ "." ++ n.word 1)
  else n

-- Only unwrap a single primary. In particular ((AG p) or q) does
-- not reduce to AG p. Keep the original assertion for proof and reporting.
private def single (p : Node) : Option Node := do
  guard (p.kind == "proposition" && p.parts.size == 1 && (p.arg 0).parts.size == 1 &&
    ((p.arg 0).arg 0).parts.size == 1)
  return ((p.arg 0).arg 0).arg 0

private def carried (n : Node) : Bool := Id.run do
  let root : Node := (n.one "proposition").fold fun k line parts =>
    let node := Node.mk k line parts.toArray
    if k == "primary" && node.word 0 == "(" then (single (node.arg 1)).getD node else node
  let some q := single root | return false
  unless ["always","AG"].contains (q.word 0) do return false
  -- Global observations and nested temporal operations change meaning in a parent.
  let words := (q.arg 2).fold fun kind _ parts => if parts.isEmpty then [kind] else parts.flatten
  return !words.any ["always","possible","eventually","AG","EF","AF","EG","AX","EX","AU","EU","finished","deadlock"].contains

/-- What every `use` stands for, next to the outer flow with merged names. -/
structure Unfolded where
  uses : Table (Node × List Node)
  outer : Node

def Unfolded.flat (u : Unfolded) : Node :=
  let inherited := u.uses.flatMap fun (_,_,ns) => ns
  let own := u.outer.parts.toList.filter (·.kind != "participant")
  let collect := fun kind => (inherited ++ own).filter (·.kind == kind)
  .mk "flow" u.outer.line ⟨u.outer.parts.toList.takeWhile (·.kind != "participant") ++
    ["participant","connection","constraint","inlet","assertion"].flatMap collect ++ [u.outer.parts.back!]⟩

/-- The checks of an inner flow that stay behind when another flow uses it. -/
def skipped (flow : Node) : List Node := (flow.all "assertion").filter (!carried ·)

private def expand (flows : Table Node) : Nat → List String → Node → Check Unfolded
  | 0,_,doc => throw s!"line {doc.line}: invalid flow nesting"
  | fuel+1,above,doc => do
    let mut uses := []
    for n in doc.all "participant" do
      let path := (n.one "path").text
      let name := n.word 3
      if n.has "tags" then
        uses ← insert n uses name (n,[n])
        continue
      let flow ← lookup n flows path
      let chain := path :: above
      ensure n (!above.contains path) s!"flow contains itself: {String.intercalate " in " chain}"
      let inner ← (expand flows fuel chain flow).mapError fun msg => s!"line {n.line}: in {path}, {msg}"
      let brought := inner.flat.parts.toList.filter fun p =>
        ["participant","connection","constraint","inlet"].contains p.kind || (p.kind == "assertion" && carried p)
      uses ← insert n uses name (n,brought.map (within name n.line))
    for n in doc.all "inlet" do
      ensure n (!n.has "inner") s!"offer can't set an input inside {n.word 1} yet, write it in the inner flow"
    let outer := Node.mk doc.kind doc.line (doc.parts.map merge)
    let inherited := uses.flatMap fun (_,n,ns) => if n.has "tags" then [] else ns
    let names := (inherited.filter (·.kind == "participant")).map (·.word 3)
    let accepts := (inherited.filter (·.has "accept")).map fun n => (n.one "endpoint").text
    let mut linked := []
    for n in outer.parts do
      if n.kind != "connection" && !(n.kind == "inlet" && n.has "endpoint") then continue
      let target := if n.kind == "connection" then n.arg 3 else n.one "endpoint"
      ensure n (!names.contains (target.word 0) || accepts.contains target.text)
        s!"{target.text} is not an open input of the inner flow"
      if n.kind == "connection" then linked := target.text :: linked
    let kept := uses.map fun (name,n,ns) =>
      (name,n,ns.filter fun p => !(p.has "accept" && linked.contains (p.one "endpoint").text))
    return ⟨kept,outer⟩

/-- Replace every inner flow with its own participants, links, constraints and open inputs. -/
def unfold (flows : Table Node) (doc : Node) : Check Unfolded :=
  expand flows (flows.length+1) [doc.word 1] doc

end Fox.Flow.Nested
