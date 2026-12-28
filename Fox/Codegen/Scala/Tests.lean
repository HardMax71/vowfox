import Fox.Codegen.Scala.Types
import Fox.Codegen.Tests

namespace Fox.Codegen.Scala

private def delivery := r#"  def main(args: Array[String]): Unit = {
    val (store, _) = post(Store(), "one", 0, 1, None).toOption.get
    assert(store.revision == 1)
    assert(post(store, "one", 0, 1, None) == Left("Duplicate"))
    assert(post(store, "two", 0, 1, None) == Left("StaleRevision"))
    assert(post(store, "two", 1, 0, None) == Left("StaleTime"))"#

def suite : Suite := { language with
  start := "Test_"
  number := fun x => if x.natAbs < 2^31 then toString x else language.literal x
  scope := fun k => k.name ++ "."
  list := fun xs => "List(" ++ comma xs ++ ")"
  outbox := fun xs => "Vector(" ++ comma xs ++ ")"
  stack := id
  reject := fun code => s!"Reject(\"{code}\")"
  commit := fun state requests save => s!"Commit({state}, {requests}, {save})"
  wakeAt := "wakeAt"
  step := fun i params answers checks =>
    [s!"val (s{i+1}, a{i+1}) = post(s{i}, {params}).toOption.get", s!"assert(a{i+1} == {answers})"] ++
    checks.map fun (attr,v) => s!"assert(s{i+1}.{attr} == {v})"
  probe := fun state params result =>
    let call := s!"post(Store({state.getD ""}), {params})"
    match result with
    | .ok answers => [s!"assert({call}.map(_._2) == Right({answers}))"]
    | .error code => [s!"assert({call} == Left(\"{code}\"))"]
  test := fun i name initial body =>
    lines [s!"private def test{i}(): Unit = " ++ "{", "  // " ++ name, s!"  val s0 = Store({initial.getD ""})", indent 2 body, "}"]
  file := fun library tests =>
    let calls := lines (tests.zipIdx.map fun (_,i) => s!"    test{i}()")
    ["object Test_" ++ library ++ " {", s!"  import {library}.*", "", delivery, calls, "  }", "",
      indent 2 (String.intercalate "\n\n" tests), "}", ""] }

end Fox.Codegen.Scala
