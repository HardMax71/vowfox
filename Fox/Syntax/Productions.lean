import Fox.Syntax.Grammar

namespace Fox.Parser

-- Only compare the token with literals that start with the same UTF-8 byte.
private def initial (s : String) := (s.toUTF8.data.toList.head?.getD 0).toNat

private def buckets (ls : List String) (keys : List Nat) :=
  keys.map fun k => (k,ls.filter fun s => initial s == k)

private def groupLiterals (ls : List String) :=
  buckets ls (ls.map initial).eraseDups

private def quotePattern : Pattern → Lean.Term
  | .sym s => Lean.Syntax.mkCApp ``Pattern.sym #[Lean.quote s]
  | .seq p q => Lean.Syntax.mkCApp ``Pattern.seq #[quotePattern p,quotePattern q]
  | .alt p q => Lean.Syntax.mkCApp ``Pattern.alt #[quotePattern p,quotePattern q]
  | .group p => Lean.Syntax.mkCApp ``Pattern.group #[quotePattern p]
  | .opt p => Lean.Syntax.mkCApp ``Pattern.opt #[quotePattern p]
  | .many p => Lean.Syntax.mkCApp ``Pattern.many #[quotePattern p]
  | .plus p => Lean.Syntax.mkCApp ``Pattern.plus #[quotePattern p]

private instance : Lean.Quote Pattern := ⟨quotePattern⟩

-- Precompute the table once. The proof below checks the precomputation
-- against the parser productions, independent of the macro.
local macro "grammar_tables " ls:ident ts:ident rs:ident lits:ident index:ident : command => do
  let lines ← match Grammar.lines with
    | .error msg => Lean.Macro.throwError msg
    | .ok ls => pure ls
  let some tokens := Grammar.bodyTokens lines | Lean.Macro.throwError "invalid grammar tokens in Fox.g4"
  let some (rules,literals) := Grammar.readRules tokens | Lean.Macro.throwError "invalid EBNF production in Fox.g4"
  `(def $ls : List String := $(Lean.quote lines)
    private def $ts : List String := $(Lean.quote tokens)
    def $rs : List (String × Pattern) := $(Lean.quote rules)
    def $lits : List String := $(Lean.quote literals)
    private def $index : List (Nat × List String) := $(Lean.quote (groupLiterals literals)))

-- Quoting the entire token list needs more recursion than ordinary proofs.
set_option maxRecDepth 32768 in
grammar_tables grammarLines grammarTokens rules literals literalIndex

-- Both directions use the same checked token stream. The macro's
-- precomputation is justified once, independently of either grammar tree.
private theorem scanned : Grammar.bodyTokens grammarLines = some grammarTokens := by
  decide +kernel

theorem grammarCompiled : Grammar.compile grammarLines = some (rules,literals) := by
  unfold Grammar.compile
  rw [scanned]
  decide +kernel

-- Independently check the table against the tokens, without running the
-- forward parser. Both sides must succeed, including the terminal set.
theorem grammarRoundTrip :
    Grammar.renderRules rules = Grammar.bodyTokens grammarLines ∧
    Grammar.renderRules rules ≠ none ∧
    (Grammar.renderRules rules).map Grammar.TerminalTable = some literals := by
  have printed : Grammar.renderRules rules = some grammarTokens := by decide +kernel
  rw [printed,scanned]
  decide +kernel

private theorem indexed : literalIndex = groupLiterals literals := by decide +kernel

def isLiteral (s : String) : Bool :=
  (literalIndex.lookup (initial s)).any (·.contains s)

private theorem lookup_bucket (s : String) (ls : List String) (keys : List Nat) :
    ((buckets ls keys).lookup (initial s)).any (·.contains s) ↔
      initial s ∈ keys ∧ s ∈ ls := by
  induction keys with
  | nil => simp [buckets]
  | cons k ks ih =>
    by_cases h : k = initial s
    · subst k; simp [buckets]
    · have ne : (initial s == k) = false := by simp [Ne.symm h]
      simp [buckets, List.lookup, ne, Ne.symm h] at ih ⊢
      exact ih

theorem isLiteral_eq (s : String) : isLiteral s = literals.contains s := by
  rw [isLiteral, indexed, groupLiterals, Bool.eq_iff_iff, lookup_bucket]
  simp only [List.mem_eraseDups, List.contains_iff_mem]
  exact ⟨And.right, fun h => ⟨List.mem_map_of_mem h,h⟩⟩
end Fox.Parser
