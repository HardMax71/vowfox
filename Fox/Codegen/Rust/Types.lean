import Fox.Codegen.Model

namespace Fox.Codegen.Rust

def language : Syntax where
  scope k := if k == .request then "Request::" else ""
  literal i := if i.natAbs < 2^63 then s!"BigInt::from({i}i64)" else s!"\"{i}\".parse::<BigInt>().unwrap()"
  read v := v ++ ".clone()"
  binding i f := if f.any Char.isUpper || f.contains "__" then toString i else f
  choose c a b := "if " ++ c ++ " { " ++ a.text ++ " } else { " ++ b.text ++ " }"

private def data (m : Program) (k : Kind) : String := Id.run do
  let vs := variants m k
  let mut rows := ["#[derive(Debug, Clone, PartialEq, Eq)]",
    "pub enum " ++ k.name ++ " {"]
  for (tag,fs) in vs do
    let params := fs.map fun (f,ty) =>
      let typ := if isKey m ty then "String" else "BigInt"
      s!"/* {f}: {ty} */ {typ}"
    let fields := if fs.isEmpty then "" else "(" ++ comma params ++ ")"
    rows := rows ++ [s!"    {k.ctor m tag}{fields},"]
  return lines (rows ++ ["}"])

private def answers := r#"#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Answer {
    Reject(&'static str),
    Commit { state: State, requests: Vec<Request>, reversible: bool },
}"#

def types (m : Program) : String :=
  let numbers := (m.states ++ m.events ++ m.sinks).any fun (_,fs) => fs.any fun (_,ty) => !isKey m ty
  String.intercalate "\n\n" ((if numbers then ["use num_bigint::BigInt;"] else []) ++ kinds.map (data m) ++ [answers])

end Fox.Codegen.Rust
