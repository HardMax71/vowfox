import FlatCertificate

/- This specific ground computation trusts Lean's native evaluator.
   The generic soundness theorems have no such dependency. -/
namespace FlatGround
def source := include_str "../clock.fox"
theorem accepted : FlatCertificate.allChecks source = true := by native_decide
theorem result : FlatCertificate.Certified source := FlatCertificate.sound source accepted
#print axioms result

def wrongWork := source.replace "start Input.Day -> S1 emit Work.Tick"
                                "start Input.Day -> S1 emit Work.Paused"
def wrongContract := source.replace "in fresh on Input.Day must commit S1 requests exactly [Work.Tick]"
                                    "in fresh on Input.Day must commit S1 requests exactly [Work.Paused]"
#guard !FlatReplay.check wrongWork
#guard FlatReplay.check wrongContract
#guard !FlatCertificate.allChecks wrongContract
end FlatGround
