import Fox.Codegen.Scala.Rules
import Fox.Codegen.Scala.Tests

namespace Fox.Codegen.Scala

def target : Target := { suite with
  name := "scala"
  ext := "scala"
  entry := rules
  modules := [("types_", types)] }

end Fox.Codegen.Scala
