import Fox.Syntax.Grammar
import Lean.Elab.Command

namespace Fox.Parser

-- Only compare the token with literals that start with the same UTF-8 byte.
private def initial (s : String) := (s.toUTF8.data.toList.head?.getD 0).toNat

private def buckets (ls : List String) (keys : List Nat) :=
  keys.map fun k => (k,ls.filter fun s => initial s == k)

private def groupLiterals (ls : List String) :=
  buckets ls (ls.map initial).eraseDups

-- Precompute the table once. The proof below checks the precomputation
-- against the parser productions, independent of the command elaborator.
open Lean Elab Command in
run_cmd do
  let lines ← match Grammar.lines with
    | .error msg => throwError "{msg}"
    | .ok ls => pure ls
  let some tokens := Grammar.bodyTokens lines | throwError "invalid grammar tokens in Fox.g4"
  let some (rs,ls) := Grammar.readRules tokens | throwError "invalid EBNF production in Fox.g4"
  for (decl,v) in [("def grammarLines : List String := ",repr lines),
                   ("private def grammarTokens : List String := ",repr tokens),
                   ("def rules : List (String × Pattern) := ",repr rs),
                   ("def literals : List String := ",repr ls),
                   ("private def literalIndex : List (Nat × List String) := ",repr (groupLiterals ls))] do
    match Lean.Parser.runParserCategory (← getEnv) `command (decl ++ v.pretty 10000000) with
    | .error msg => throwError "{msg}"
    | .ok cmd => elabCommand cmd

set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

-- Both directions use the same checked token stream. The elaborator's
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
