import Std

/- The EBNF subset of Fox.g4. Quoted punctuation is a terminal, including
   parentheses and repetition marks. Whitespace never splits a literal. -/
namespace Fox.Parser

inductive Pattern where
  | sym (s : String)
  | seq (p q : Pattern)
  | alt (p q : Pattern)
  | group (p : Pattern)
  | opt (p : Pattern)
  | many (p : Pattern)
  | plus (p : Pattern)
  deriving Inhabited, Repr, DecidableEq

namespace Grammar

abbrev Table := List (String × Pattern) × List String

-- Kernel reduction of String.toList decodes UTF-8 one character at a time.
-- Try the common ASCII case and check the round trip before using it.
def chars (s : String) : List Char :=
  let cs := s.toUTF8.data.toList.map (fun b => Char.ofNat b.toNat)
  if String.ofList cs == s then cs else s.toList

theorem chars_eq (s : String) : chars s = s.toList := by
  unfold chars
  dsimp only
  split
  · rename_i h
    simpa using congrArg String.toList (beq_iff_eq.mp h)
  · rfl

def scan : Nat → List Char → Option (List String)
  | _, [] => some []
  | 0, _ => none
  | n+1, c :: cs => do
    if c.isWhitespace then return ← scan n cs
    if c == '\'' then
      let body := cs.takeWhile (· != '\'')
      let '\'' :: tail := cs.drop body.length | none
      if body.isEmpty then none else
        return String.ofList (c :: body ++ [c]) :: (← scan n tail)
    if c.isAlpha then
      let rest := cs.takeWhile Char.isAlphanum
      return String.ofList (c :: rest) :: (← scan n (cs.drop rest.length))
    if ['(',')','?','+','*','|',':',';'].contains c then
      return String.singleton c :: (← scan n cs)
    none

structure Frame where
  alternatives : Option Pattern := none
  sequence : Option Pattern := none
  atom : Option Pattern := none
  suffixed : Bool := false
  deriving Inhabited

def append (op : Pattern → Pattern → Pattern) (p : Option Pattern) (q : Pattern) :=
  match p with | none => q | some prior => op prior q

def Frame.term (f : Frame) (p : Pattern) : Frame :=
  { f with atom := some p, suffixed := false, sequence :=
    match f.atom with
    | none => f.sequence
    | some a => some (append .seq f.sequence a) }

def Frame.close (f : Frame) : Option Pattern := do
  return append .alt f.alternatives (append .seq f.sequence (← f.atom))

-- Require a complete group before closing a production. A suffix binds to
-- one atom, concatenation binds more tightly than alternation.
def readRules (words : List String) : Option Table := do
  let mut lhs := ""
  let mut colon := false
  let mut here : Frame := {}
  let mut stack := []
  let mut rules := []
  let mut literals := []
  for token in words do
    if lhs == "" then
      if !(chars token).head!.isLower then return ← none
      if (rules.lookup token).isSome then return ← none
      lhs := token
      colon := true
    else if colon then
      if token != ":" then return ← none
      colon := false
    else
      match token with
      | "(" => stack := here :: stack; here := {}
      | ")" =>
        let parent :: rest := stack | return ← none
        here := parent.term (.group (← here.close))
        stack := rest
      | "|" => here := { alternatives := some (← here.close) }
      | "?" | "*" | "+" =>
        if here.suffixed then return ← none
        let p ← here.atom
        let q := if token == "?" then Pattern.opt p else if token == "*" then .many p else .plus p
        here := {here with atom := some q, suffixed := true}
      | ":" => return ← none
      | ";" =>
        if !stack.isEmpty then return ← none
        rules := (lhs,← here.close) :: rules
        lhs := ""
        here := {}
      | name =>
        if (chars name).head? == some '\'' then
          literals := String.ofList ((chars name).drop 1).dropLast :: literals
        here := here.term (.sym name)
  if lhs != "" || rules.isEmpty then return ← none
  return (rules.reverse,literals.eraseDups)

def bodyTokens (lines : List String) : Option (List String) := do
  let chunks ← lines.mapM fun line =>
    let cs := chars line
    scan cs.length cs
  let "grammar" :: "Fox" :: ";" :: body := chunks.flatten | none
  return body

def compile (lines : List String) : Option Table :=
  bodyTokens lines >>= readRules

-- Inverse grammar. Reject any tree whose printed text would change the
-- scope of a suffix or a choice. Explicit groups are retained verbatim.
def render : Pattern → Nat → Option (List String)
  | .sym s, _ => if ["(",")","?","*","+","|",":",";"].contains s then none else some [s]
  | .group p, _ => do return "(" :: (← render p 0) ++ [")"]
  | .seq p q, k => do
    guard (k ≤ 1)
    return (← render p 1) ++ (← render q 2)
  | .alt p q, k => do
    guard (k == 0)
    return (← render p 0) ++ "|" :: (← render q 1)
  | .opt p, k => do guard (k ≤ 2); return (← render p 3) ++ ["?"]
  | .plus p, k => do guard (k ≤ 2); return (← render p 3) ++ ["+"]
  | .many p, k => do guard (k ≤ 2); return (← render p 3) ++ ["*"]

def renderRules (rs : List (String × Pattern)) : Option (List String) := do
  let groups ← rs.mapM fun (name,p) => do
    return name :: ":" :: (← render p 0) ++ [";"]
  return groups.flatten

def TerminalTable (body : List String) : List String :=
  (body.filterMap fun token =>
    if (chars token).head? == some '\'' then some (String.ofList ((chars token).drop 1).dropLast)
    else none).reverse.eraseDups


-- Processes, flows and both kinds of migration share this grammar. The syntax test checks that
-- the embedded productions match the source after an incremental build.
-- The same grammar parses versioned conversions and entitlement clauses.
-- Rebuild this module after editing the included grammar.
def source := include_str "Fox.g4"

-- Changes to token classes must be reflected in the two lexers.
def lexer := "DECIMAL : DIGITS '.' [0-9]+ ;
TIME : DIGITS 'ms' ;
DURATION : DIGITS ('s' | 'min' | 'h' | 'd') ;
NAT : DIGITS ;
fragment DIGITS : '0' | [1-9] [0-9]* ;
NAME : [A-Z] [a-zA-Z0-9]* ;
ID : [a-z] [a-zA-Z0-9_]* ;
KEY : '\"' [A-Za-z0-9_@.-]+ '\"' ;
WHITESPACE : [ \\t\\r\\n]+ -> skip ;
COMMENT : '//' ~[\\r\\n]* -> skip ;"

def lines : Except String (List String) := do
  let [body,suffix] := source.splitOn "\nDECIMAL :" | throw "missing lexer section"
  unless ("DECIMAL :" ++ suffix).trimAscii.toString == lexer do
    throw "Fox.g4 lexer changed, update the token definitions"
  return body.splitOn "\n"

end Grammar
end Fox.Parser
