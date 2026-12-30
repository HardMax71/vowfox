import TestSupport.History

def main : IO Unit := do
  historyExtensionTests
  historyCycleTests
  historyEditTests
