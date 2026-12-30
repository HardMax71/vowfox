import TestSupport.Discovery

def main (args : List String) : IO Unit := do
  -- Package checks require built archives and run separately on each target.
  if let "--package" :: rest := args then
    TestSupport.run (← TestSupport.collect "tests/PackageTests") rest
  else
    TestSupport.run (← TestSupport.collect "tests/CLITests") args
