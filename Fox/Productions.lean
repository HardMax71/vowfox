import Fox.Grammar
import Lean.Elab.Command

namespace Fox.Parser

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
                   ("def literals : List String := ",repr ls)] do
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

end Fox.Parser
