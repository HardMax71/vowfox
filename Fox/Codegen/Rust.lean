import Fox.Codegen.Rust.Rules
import Fox.Codegen.Rust.Tests

namespace Fox.Codegen.Rust

def target : Target := { suite with
  name := "rust"
  ext := "rs"
  entry := rules
  modules := [("types_", types)] }

end Fox.Codegen.Rust
