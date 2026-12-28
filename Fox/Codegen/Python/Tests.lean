import Fox.Codegen.Python.Types
import Fox.Codegen.Tests

namespace Fox.Codegen.Python

private def delivery := r#"class ProcessTests(unittest.TestCase):
    def test_delivery(self) -> None:
        store, _ = app.post(app.Store(), "one", 0, 1, None)
        self.assertEqual(store.revision, 1)
        with self.assertRaisesRegex(ValueError, "Duplicate"):
            app.post(store, "one", 0, 1, None)
        with self.assertRaisesRegex(ValueError, "StaleRevision"):
            app.post(store, "two", 0, 1, None)
        with self.assertRaisesRegex(ValueError, "StaleTime"):
            app.post(store, "two", 1, 0, None)"#

def suite : Suite := { language with
  scope := fun _ => "app."
  list := fun xs => "(" ++ comma xs ++ (if xs.length == 1 then "," else "") ++ ")"
  some := id
  reject := fun code => s!"app.Reject(\"{code}\")"
  commit := fun state requests save =>
    s!"app.Commit({state}, {requests}" ++ (if save then ", reversible=True)" else ")")
  wakeAt := "wake_at"
  step := fun _ params answers checks =>
    [s!"store, answers = app.post(store, {params})", s!"self.assertEqual(answers, {answers})"] ++
    checks.map fun (attr,v) => s!"self.assertEqual(store.{attr}, {v})"
  probe := fun state params result =>
    let call := s!"app.post(app.Store({state.getD ""}), {params})"
    match result with
    | .ok answers => [s!"self.assertEqual({call}[1], {answers})"]
    | .error code => [s!"with self.assertRaisesRegex(ValueError, \"{code}\"):", "    " ++ call]
  test := fun i name initial body =>
    lines [s!"def test_{i}_{Tests.snake name}(self) -> None:", s!"    store = app.Store({initial.getD ""})", indent 4 body]
  file := fun library tests =>
    ["import unittest", "", s!"import {library} as app", "", "", delivery, "",
      indent 4 (String.intercalate "\n\n" tests), ""] }

end Fox.Codegen.Python
