import Fox.Decision.Replay
import Fox.Decision.Boolean
import Fox.Decision.Decimal
import Lean.Data.Json

namespace Fox.Recorded
open Lean (Json)

abbrev Keys := List (Int × String)

def quotedKey (field text : String) : Check String := do
  unless !text.isEmpty && text.toList.all (fun c => c.isAlphanum || "_@.-".toList.contains c) do
    throw s!"invalid key in {field}"
  return "\"" ++ text ++ "\""

-- Source positions do not affect a public field. The spelling of a
-- choice and the scale of a decimal do, even at identical integer bounds.
inductive Literal where
  | choice (labels : List String)
  | decimal (low high : String)
  deriving DecidableEq

def literal (dom : Node) : Literal :=
  if dom.has "|" then .choice dom.names else .decimal (dom.word 2) (dom.word 4)

structure Codec where
  domains : Table Domain
  format : String → Option Literal

def codec (types : Table Node) (m : Program) : Codec :=
  ⟨m.types,fun ty => (types.lookup ty).map literal⟩

namespace Codec

def expected (c : Codec) (ty : String) : String := Id.run do
  if ty == Boolean.storage then return "Bool (true, false, 0 or 1)"
  match c.format ty with
  | some (.choice labels) => return ty ++ " (one of " ++ String.intercalate ", " labels ++ ")"
  | some (.decimal low high) =>
    if let some n := Decimal.literal low then
      let range := if low.length + high.length ≤ 80 then s!" from {low} through {high}" else ""
      return s!"{ty} (decimal{range} with {n.exponent} fractional digits)"
  | none => pure ()
  match c.domains.lookup ty with
  | some .key => return s!"{ty} (nonempty key string using ASCII letters, digits or _@.-)"
  | some .instant => return s!"{ty} (integer milliseconds from 0 to 9223372036854775807)"
  | some (.number lo hi) => return s!"{ty} (integer {lo} through {hi})"
  | none => return ty

structure Value where
  number : Int
  quoted : Option String := none
  deriving DecidableEq

-- The CLI also accepts fixed-point text. Recorded logs require a JSON
-- number. Both forms have to carry the declared number of decimal places.
def number (field ty : String) (d : Domain) (form : Option Literal)
    (textDecimals : Bool) (x : Json) : Check Int := do
  match form with
  | some (.choice labels) =>
    let label ← x.getStr?
    let some i := labels.idxOf? label | throw s!"unknown choice {label} for {field}"
    return i
  | some (.decimal low _) =>
    let some bound := Decimal.literal low | throw "invalid decimal bound"
    let n ← match textDecimals,x with
      | true,.str s => do
        let some n := Decimal.literal s | throw s!"invalid decimal for {field}"
        pure n
      | _,_ => x.getNum?
    unless n.exponent == bound.exponent do throw s!"wrong decimal scale for {field}"
    return n.mantissa
  | none =>
    if d == .number 0 1 && ty == Boolean.storage && x.getBool?.isOk then
      return if ← x.getBool? then 1 else 0
    return ← x.getNat?

def scalar (port field ty : String) (d : Domain) (form : Option Literal)
    (textDecimals : Bool) (x : Json) : Check Value := do
  if d = .key then
    let q ← quotedKey s!"{port}.{field}" (← x.getStr?)
    return ⟨keyValue q,some q⟩
  return ⟨← number field ty d form textDecimals x,none⟩

def field (c : Codec) (port : String) (raw : Json) (text : Bool) (entry : String × String) :
    Check Value := do
  let (name,ty) := entry
  let x ← raw.getObjVal? name
  let some d := c.domains.lookup ty | throw s!"unknown type {ty}"
  let v ← scalar port name ty d (c.format ty) text x
  unless (d.bounds (.num v.number)).holds [] do throw s!"out of domain {port}.{name}"
  return v

def readField (c : Codec) (port : String) (raw : Json) (path : Option String)
    (entry : String × String) : Check Value :=
  (c.field port raw path.isSome entry).mapError fun err => match path with
    | none => err
    | some p => s!"{p}.{entry.1} in {port} expects {c.expected entry.2}"

def arguments (fs : Fields) (vs : List Value) : Values :=
  fs.zipWith (fun f v => (f.1,Expr.num v.number)) vs

def added (vs : List Value) : Keys :=
  (vs.filterMap fun v => v.quoted.map (v.number,·)).reverse

def read (c : Codec) (keys : Keys) (schema : Schema) (port : String) (raw : Json)
    (path : Option String) : Check (Record × Keys) := do
  let some fs := schema.lookup port | throw s!"unknown port {port}"
  let obj ← raw.getObj?.mapError fun err => match path with
    | none => err
    | some p => s!"{p} in {port} expects an object"
  unless obj.size == fs.length do
    if let some path := path then
      if let some (name,ty) := fs.find? (fun (name,_) => !obj.contains name) then
        throw s!"missing {path}.{name} for {port}, expected {c.expected ty}"
      throw s!"unexpected field in {path} for {port}, expected [{String.intercalate ", " (fs.map Prod.fst)}]"
    throw s!"wrong fields for {port}"
  let vs ← fs.mapM (c.readField port raw path)
  return (⟨port,arguments fs vs⟩,added vs ++ keys)

end Codec

def messageAt (types : Table Node) (m : Program) (keys : Keys) (schema : Schema)
    (port : String) (raw : Json) (path : Option String) : Check (Record × Keys) :=
  (codec types m).read keys schema port raw path

end Fox.Recorded
