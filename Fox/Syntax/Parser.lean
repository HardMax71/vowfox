import Fox.Syntax.Productions

/- Interpret the parser productions of the checked-in grammar directly.
   The small lexer below handles its ASCII token classes and longest match. -/
namespace Fox

inductive Node where
  | mk (kind : String) (line : Nat) (parts : Array Node)
  deriving Inhabited, Repr

namespace Node
def kind : Node → String | .mk k _ _ => k
def line : Node → Nat | .mk _ l _ => l
def parts : Node → Array Node | .mk _ _ p => p
def arg (n : Node) (i : Nat) := n.parts[i]!
def word (n : Node) (i : Nat) := (n.arg i).kind
def all (n : Node) (k : String) := n.parts.toList.filter (·.kind == k)
def find? (n : Node) (k : String) := n.parts.find? (·.kind == k)
def has (n : Node) (k : String) := (n.find? k).isSome
def one (n : Node) (k : String) := (n.find? k).getD default
mutual
def fold {α : Type} (f : String → Nat → List α → α) : Node → α
  | .mk k i ⟨parts⟩ => f k i (foldList f parts)
termination_by structural n => n
def foldList {α : Type} (f : String → Nat → List α → α) : List Node → List α
  | [] => []
  | n :: ns => fold f n :: foldList f ns
termination_by structural ns => ns
end
def text := fold fun k _ children => if children.isEmpty then k else String.join children
def depth := fold fun _ _ children => 1 + children.foldl max 0
def words (n : Node) := n.parts.toList.map kind
def names (n : Node) := n.words.filter (fun s => s != "," && s != "|")
end Node

namespace Parser
private def index : Std.HashMap String Pattern := Std.HashMap.ofList rules

structure Token where
  kind : String
  value : String
  line : Nat
  deriving Inhabited, Repr

def lexLine (literals : List String) (line : Nat) (s : String) : Except String (Array Token) := do
  let mut cs := s.toList
  let mut ts := #[]
  for _ in [:cs.length] do
    if cs.isEmpty then break
    let c := cs.head!
    if c.isWhitespace then cs := cs.tail!; continue
    if cs.take 2 == ['/', '/'] then cs := cs.dropWhile (fun t => t != '\n' && t != '\r'); continue
    let mut value := ""
    let mut kind := ""
    if c.isAlpha then
      value := String.ofList (cs.takeWhile fun t => t.isAlphanum || (c.isLower && t == '_'))
      if !literals.contains value then kind := if c.isUpper then "NAME" else "ID"
    else if c.isDigit then
      let digits := if c == '0' then ['0'] else cs.takeWhile (·.isDigit)
      let rest := cs.drop digits.length
      value := String.ofList digits
      kind := "NAT"
      if rest.head? == some '.' && (rest[1]?.any (·.isDigit)) then
        value := value ++ "." ++ String.ofList (rest.tail!.takeWhile (·.isDigit))
        kind := "DECIMAL"
      else
        for u in ["ms", "min", "s", "h", "d"] do
          if rest.take u.length == u.toList then
            value := value ++ u
            kind := if u == "ms" then "TIME" else "DURATION"
            break
    else if c == '"' then
      let chars := cs.tail!.takeWhile fun t => t.isAlphanum || "_@.-".toList.contains t
      if chars.isEmpty || cs[chars.length+1]? != some '"' then throw s!"line {line}: invalid key"
      value := "\"" ++ String.ofList chars ++ "\""
      kind := "KEY"
    else
      let pair := String.ofList (cs.take 2)
      value := if literals.contains pair then pair else String.singleton c
      if !literals.contains value then throw s!"line {line}: invalid token {value}"
    ts := ts.push ⟨kind, value, line⟩
    cs := cs.drop value.toList.length
  return ts

def tokens (literals : List String) (lines : List String) : Except String (List Token) := do
  let chunks ← lines.zipIdx.mapM fun (s,i) => lexLine literals (i+1) s
  return chunks.flatMap Array.toList

private def lex (s : String) : Except String (Array Token) := do
  let lines := s.splitOn "\n"
  let ts ← tokens literals lines
  return ts.toArray.push ⟨"EOF", "<end>", lines.length⟩

private abbrev Matches := Array (Nat × Array Node)
private structure Memo where
  farthest : Nat := 0
  cache : Std.HashMap (String × Nat) Matches := {}

-- Keep alternative endpoints until the surrounding expression has matched.
private partial def matchAt (ts : Array Token) (pos : Nat) (p : Pattern) :
    StateM Memo Matches := do
  match p with
  | .sym name =>
    if pos >= ts.size then return #[]
    let t := ts[pos]!
    if let some rule := index[name]? then
      if let some saved := (← get).cache[(name,pos)]? then return saved
      let found := (← matchAt ts pos rule).map fun (j, ns) => (j, #[Node.mk name t.line ns])
      modify fun m => { m with cache := m.cache.insert (name,pos) found }
      return found
    if name == t.kind || name == "'" ++ t.value ++ "'" then
      modify fun m => { m with farthest := max m.farthest (pos+1) }
      return #[(pos+1, #[.mk t.value t.line #[]])]
    return #[]
  | .group x => matchAt ts pos x
  | .opt x => return (← matchAt ts pos x).push (pos, #[])
  | .alt x y => return (← matchAt ts pos x) ++ (← matchAt ts pos y)
  | .seq x y =>
    let mut paths := #[]
    for (i,ns) in ← matchAt ts pos x do
      for (j,rest) in ← matchAt ts i y do paths := paths.push (j,ns ++ rest)
    return paths
  | .plus x => matchAt ts pos (.seq x (.many x))
  | .many x =>
    let mut paths := #[(pos, #[])]
    let mut k := 0
    while k < paths.size do
      let (i, ns) := paths[k]!
      for (j, rest) in ← matchAt ts i x do
        if j > i then paths := paths.push (j, ns ++ rest)
      k := k+1
    return paths

def parse (source : String) : Except String Node := do
  let tokens ← lex source
  let (results, memo) := (matchAt tokens 0 (.sym "document")).run {}
  if let some (_, nodes) := results[0]? then return nodes[0]!.arg 0
  let token := tokens[min memo.farthest (tokens.size-1)]!
  throw s!"line {token.line}: unexpected {token.value}"

end Parser
end Fox
