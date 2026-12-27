import Fox.Codegen.Scenarios

namespace Fox.Codegen

namespace Tests

private def value (t : Target) (keys : List (Int × String)) (key : Bool) (x : Int) : String :=
  if key then
    let label := (keys.lookup x).getD s!"\"key{x}\""
    if t == .rust then label ++ ".into()" else label
  else if t == .rust && x.natAbs < 2^31 then s!"{x}.into()"
  else if t == .scala && x.natAbs < 2^31 then toString x
  else literal t x

private def construct (t : Target) (m : Program) (s : Scenario) (k : Kind) (r : Record) : String :=
  let fields := ((k.schema m).lookup r.tag).getD []
  let params := r.fields.map fun (name,e) =>
    value t s.keys (isKey m (fields.lookup name).get!) (e.val [])
  let scope := match t with
    | .python => "app."
    | .rust => k.name ++ "::"
    | .scala => k.name ++ "."
  scope ++ k.ctor m r.tag ++
    (if t != .python && params.isEmpty then "" else "(" ++ comma params ++ ")")

private def collection (t : Target) (xs : List String) : String :=
  match t with
  | .python => "(" ++ comma xs ++ (if xs.length == 1 then "," else "") ++ ")"
  | .scala => "List(" ++ comma xs ++ ")"
  | .rust => "vec![" ++ comma xs ++ "]"

private def optional (t : Target) : Option String → String
  | none => "None"
  | some x => if t == .python then x else "Some(" ++ x ++ ")"

private def answer (t : Target) (m : Program) (s : Scenario) (save : Bool) : Answer → String
  | .reject code =>
    let ctor := match t with
      | .python => "app.Reject"
      | .rust => "Answer::Reject"
      | .scala => "Reject"
    ctor ++ s!"(\"{code}\")"
  | .commit state work =>
    let next := construct t m s .state state
    let requests := collection t (work.map (construct t m s .request))
    match t with
    | .python => s!"app.Commit({next}, {requests}" ++ (if save then ", reversible=True)" else ")")
    | .scala => s!"Commit({next}, {requests}, {save})"
    | .rust => "Answer::Commit { state: " ++ next ++ ", requests: " ++ requests ++
      ", reversible: " ++ toString save ++ " }"

private def checks (t : Target) (m : Program) (s : Scenario) (turn : Turn) (i : Nat) : List String :=
  let ctor := construct t m s
  let input := optional t (match turn.input with
    | .event e => some (ctor .event e)
    | .undo => some (ctor .event ⟨"Undo",[]⟩)
    | .wake => none)
  let now := value t [] false turn.now
  let params := s!"\"{i}\", {i}, {now}, {input}"
  let state := ctor .state turn.saved.frame.current
  let answers := collection t (turn.answers.zipIdx.map fun (a,j) =>
    -- Expiry can precede the external decision. Only the latter can push a frame.
    let save := match turn.input with
      | .event _ => j+1 == turn.answers.length && !turn.saved.frame.stack.isEmpty
      | _ => false
    answer t m s save a)
  let wake := optional t (turn.wake.map fun n => value t [] false n)
  let stack := turn.saved.frame.stack.map (ctor .state)
  let stack := collection t (if t == .scala then stack else stack.reverse)
  let expected := turn.saved.outbox.map (ctor .request)
  let outbox := if t == .scala then "Vector(" ++ comma expected ++ ")" else collection t expected
  let checks := [("state",state),("outbox",outbox)] ++
    (if turn.now == 0 then [] else [("clock", now), ("entered", value t [] false turn.saved.entered)]) ++
    (if reversible m then [("stack",stack)] else []) ++
    (if m.timers.isEmpty then [] else [((match t with
      | .python => "wake_at" | .rust => "wake_at()" | .scala => "wakeAt"),wake)])
  match t with
  | .python =>
    [s!"store, answers = app.post(store, {params})", s!"self.assertEqual(answers, {answers})"] ++
    checks.map fun (attr,v) => s!"self.assertEqual(store.{attr}, {v})"
  | .rust =>
    [s!"let answers = store.post({params}).unwrap();", s!"assert_eq!(answers, {answers});"] ++
    checks.map fun (attr,v) => s!"assert_eq!(store.{attr}, {v});"
  | .scala =>
    [s!"val (s{i+1}, a{i+1}) = post(s{i}, {params}).toOption.get", s!"assert(a{i+1} == {answers})"] ++
    checks.map fun (attr,v) => s!"assert(s{i+1}.{attr} == {v})"

private def test (t : Target) (m : Program) (s : Scenario) (i : Nat) : String :=
  let init := construct t m s .state s.initial
  let fresh := s.initial.tag == "fresh"
  let body := lines (s.turns.zipIdx.flatMap fun (turn,j) => checks t m s turn j)
  let name := String.ofList (s.name.toList.map fun c => if c.isAlphanum then c.toLower else '_')
  match t with
  | .python =>
    let first := if fresh then "app.Store()" else s!"app.Store({init})"
    lines [s!"def test_{i}_{name}(self) -> None:", "    store = " ++ first, indent 4 body]
  | .rust =>
    let first := if fresh then "Store::default()" else "Store { state: " ++ init ++ ", ..Store::default() }"
    lines ["#[test]", s!"fn test_{i}_{name}() " ++ "{", "    let mut store = " ++ first ++ ";",
      indent 4 body,"}"]
  | .scala =>
    let first := if fresh then "Store()" else s!"Store({init})"
    lines [s!"private def test{i}(): Unit = " ++ "{", "  // " ++ s.name, "  val s0 = " ++ first,
      indent 2 body,"}"]

private def python := r#"class ProcessTests(unittest.TestCase):
    def test_delivery(self) -> None:
        store, _ = app.post(app.Store(), "one", 0, 1, None)
        self.assertEqual(store.revision, 1)
        with self.assertRaisesRegex(ValueError, "Duplicate"):
            app.post(store, "one", 0, 1, None)
        with self.assertRaisesRegex(ValueError, "StaleRevision"):
            app.post(store, "two", 0, 1, None)
        with self.assertRaisesRegex(ValueError, "StaleTime"):
            app.post(store, "two", 1, 0, None)"#

private def rust := r#"use super::*;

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

private def scala := r#"  def main(args: Array[String]): Unit = {
    val (store, _) = post(Store(), "one", 0, 1, None).toOption.get
    assert(store.revision == 1)
    assert(post(store, "one", 0, 1, None) == Left("Duplicate"))
    assert(post(store, "two", 0, 1, None) == Left("StaleRevision"))
    assert(post(store, "two", 1, 0, None) == Left("StaleTime"))"#

def render (t : Target) (m : Program) (cases : List Scenario) : String :=
  let name := Generate.moduleName m
  let tests := String.intercalate "\n\n" (cases.zipIdx.map fun (s,i) => test t m s i)
  let heading := (if t == .python then "# " else "// ") ++ "Generated by vow from " ++ m.name ++ "."
  match t with
  | .python => lines [heading, "import unittest", "", s!"import {name} as app", "", "", python, "",
      indent 4 tests, ""]
  | .rust => lines [heading,rust,"",tests,""]
  | .scala =>
    let calls := lines (cases.zipIdx.map fun (_,i) => s!"    test{i}()")
    lines [heading, "object Test_" ++ name ++ " {", s!"  import {name}.*", "", scala, calls, "  }", "",
      indent 2 tests, "}", ""]

end Tests
end Fox.Codegen
