import Fox.Flow.Evidence
import Lean.Elab.Command

namespace Fox.Flow.Numeric

-- Elaborator reduction stops at library implementation details such as
-- array iteration. Submit reflexivity directly for kernel checking.
open Lean Elab Tactic in
elab "numeric_rfl" : tactic => do
  let g ← getMainGoal
  let some (_,_,rhs) := (← g.getType).consumeMData.eq? | throwError "expected equality"
  g.assign (← Meta.mkEqRefl rhs)
  replaceMainGoal []

end Fox.Flow.Numeric

open Lean Elab Command in
private def flowEvidence (src : String) (deps : List String) (standalone : Bool) : CommandElabM Unit := do
  let result := Fox.Flow.reconstruct src deps
  match result with
  | .error msg => throwError "{msg}"
  | .ok v =>
    let .ok inputs := Fox.Source.inputDeclarations (src :: deps)
      | throwError "could not reconstruct flow inputs"
    let app := if standalone then
        let roles := v.model.roles.map fun (a,r) =>
          (a,{r with program := {r.program with annotations := []}})
        ["def claims : Fox.Flow.Claims := " ++ (repr v.checks).pretty 10000000,
         "def boundModel : Fox.Flow.Model := " ++ (repr {v.model with roles}).pretty 10000000]
      else []
    let zones := v.zones.toList.map fun cs =>
      "def zoneControls : Fox.Flow.Zone.Tables := " ++ (repr cs).pretty 10000000
    for cmd in inputs ++ app ++ zones ++ [
        "def fromText : Fox.CTL.Suite := " ++ (repr v.data).pretty 10000000,
        "def indexed : Fox.Flow.Indexed := " ++ (repr v.indexed).pretty 10000000] do
      match Lean.Parser.runParserCategory (← getEnv) `command cmd with
      | .error msg => throwError "{msg}"
      | .ok cmd => elabCommand cmd

elab "fox_flow " raw:str files:str* : command =>
  flowEvidence raw.getString (files.toList.map (·.getString)) true

elab "fox_evidence " raw:str files:str* : command =>
  flowEvidence raw.getString (files.toList.map (·.getString)) false
