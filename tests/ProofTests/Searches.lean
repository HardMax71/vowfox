import TestSupport.History
import Fox.History.Cycle.Induction

#print axioms Fox.History.Cycle.Proof.ofChecks
#print axioms Fox.History.Cycle.eventually
#print axioms Fox.History.certified_sound

def main : IO Unit := do
  historyExtensionTests
  historyCountdownTests
  historyEditTests
