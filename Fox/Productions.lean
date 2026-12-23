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
  let some (rs,ls) := Grammar.compile lines | throwError "invalid EBNF production in Fox.g4"
  for (decl,v) in [("def grammarLines : List String := ",repr lines),
                   ("def rules : List (String × Pattern) := ",repr rs),
                   ("def literals : List String := ",repr ls)] do
    match Lean.Parser.runParserCategory (← getEnv) `command (decl ++ v.pretty 10000000) with
    | .error msg => throwError "{msg}"
    | .ok cmd => elabCommand cmd

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
theorem grammarCompiled : Grammar.compile grammarLines = some (rules,literals) := by decide +kernel

-- Independently check the table against the tokens, without running the
-- forward parser. Both sides must succeed, including the terminal set.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
theorem grammarRoundTrip :
    Grammar.renderRules rules = Grammar.bodyTokens grammarLines ∧
    Grammar.renderRules rules ≠ none ∧
    (Grammar.renderRules rules).map Grammar.TerminalTable = some literals := by decide +kernel

end Fox.Parser
