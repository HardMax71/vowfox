import Fox.Codegen.Python.Rules
import Fox.Codegen.Python.Tests

namespace Fox.Codegen.Python

/-- Ruff sorts imported names without case and `__all__` with it, constants first in both. -/
private def order (names : List String) (fold : String → String) : List String :=
  let sort := fun (ns : List String) => ns.mergeSort (fun a b => fold a ≤ fold b)
  let (constants, rest) := names.partition fun s => s.length > 1 && !s.toList.any Char.isLower
  sort constants ++ sort rest

private def exports (m : Program) : String :=
  let ctors := kinds.flatMap fun k => (variants m k).map fun (tag,_) => k.ctor m tag
  let names := kinds.map Kind.name ++ ["Answer", "Commit", "Reject"] ++ ctors
  let library := Generate.moduleName m
  lines <| [s!"from rules_{library} import Store, post", s!"from types_{library} import ("] ++
    (order names String.toLower).map (s!"    {·},") ++ [")", "", "__all__ = ["] ++
    (order (names ++ ["Store"]) id ++ ["post"]).map (s!"    \"{·}\",") ++ ["]"]

def target : Target := { suite with
  name := "python"
  ext := "py"
  entry := exports
  modules := [("types_", types), ("rules_", rules)] }

end Fox.Codegen.Python
