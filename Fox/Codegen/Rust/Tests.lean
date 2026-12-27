import Fox.Codegen.Rust.Types
import Fox.Codegen.Tests

namespace Fox.Codegen.Rust

private def delivery := r#"use super::*;

#[test]
fn delivery() {
    let mut store = Store::default();
    store.post("one", 0, 1.into(), None).unwrap();
    assert_eq!(store.revision(), 1);
    let saved = store.clone();
    assert_eq!(store.post("one", 0, 1.into(), None), Err("Duplicate"));
    assert_eq!(store.post("two", 0, 1.into(), None), Err("StaleRevision"));
    assert_eq!(store.post("two", 1, 0.into(), None), Err("StaleTime"));
    assert_eq!(store, saved);
}"#

def suite : Suite := { language with
  number := fun x => if x.natAbs < 2^31 then s!"{x}.into()" else language.literal x
  key := fun label => label ++ ".into()"
  scope := fun k => k.name ++ "::"
  list := fun xs => "vec![" ++ comma xs ++ "]"
  reject := fun code => s!"Answer::Reject(\"{code}\")"
  commit := fun state requests save =>
    "Answer::Commit { state: " ++ state ++ ", requests: " ++ requests ++ ", reversible: " ++ toString save ++ " }"
  wakeAt := "wake_at()"
  step := fun _ params answers checks =>
    [s!"let answers = store.post({params}).unwrap();", s!"assert_eq!(answers, {answers});"] ++
    checks.map fun (attr,v) => s!"assert_eq!(store.{attr}, {v});"
  test := fun i name initial body =>
    let first := (initial.map fun s => "Store { state: " ++ s ++ ", ..Store::default() }").getD "Store::default()"
    lines ["#[test]", s!"fn test_{i}_{Tests.snake name}() " ++ "{", "    let mut store = " ++ first ++ ";", indent 4 body, "}"]
  file := fun _ tests => [delivery, "", String.intercalate "\n\n" tests, ""] }

end Fox.Codegen.Rust
