import Fox.Application
import Fox.Decision.Routes

open Fox Fox.Nominal

#print axioms Table.lookup_common
#print axioms typed_scope
#print axioms Fields.bound_substitution
#print axioms Form.replaceFields
#print axioms expression_typed
#print axioms predicate_typed
#print axioms Form.construct
#print axioms Check.loop
#print axioms schemas_storage
#print axioms Storage.handlerEnv
#print axioms Typed.common
#print axioms Typed.next
#print axioms compiled
#print axioms selected

private def types : SchemaSet :=
  { types := [("Cost",.number 0 4),("Count",.number 0 4),("Time",.instant)] }
private def bindOne (expected : String) (args : Env) :=
  Fields.bind [("n",expected)] types (.mk "record" 6 #[]) "A" args

-- An expression with a name has already committed to that type.
#guard match bindOne "Count" [("n",.num 2,"Cost"),("n",.num 2,"Count")] with
  | .error "line 6: wrong type for A.n, expected Count, found Cost" => true
  | _ => false
#guard (bindOne "Time" [("n",.num 2,"ms")]).toOption.isSome
#guard (bindOne "Count" [("n",.num 2,"ms")]).toOption.isNone
-- Even equal names cannot turn an unlowered predicate into stored data.
#guard (bindOne "Bool" [("n",.truth true,"Bool")]).toOption.isNone
#guard (Table.common [[("n","Count")],[("n","Cost"),("n","Count")]]).isEmpty

-- Reorder the written arguments into schema order before substitution.
private def fields : Fields := [("n","Count"),("m","Count")]
private def values : Values := [("n",.var "next_m"),("m",.num 2)]
private def test : Expr := .op (.cmp .le) (.var "next_n") (.var "event_k")
#guard replaceFields "next" values test == .op (.cmp .le) (.var "next_m") (.var "event_k")

-- A(m = 2, n) uses a computed field and a shorthand argument.
private def literal : Node :=
  .mk "argument" 6 #[Scalar.token 6 "m", Scalar.token 6 "=", Scalar.num 6 2]
private def shorthand : Node := .mk "argument" 6 #[Scalar.token 6 "n"]
private def record : Node :=
  .mk "record" 6 #[Scalar.token 6 "A", .mk "arguments" 6 #[literal,shorthand]]

-- next_m in the argument denotes the original variable. Substituting it
-- again would turn the guard into 2 <= event_k.
example : Form types [("next_m","Count"),("event_k","Count")] .test
    (replaceFields "next" values test) := by
  have ok : construct types [("A",fields)] [("n",.var "next_m","Count")] [] record =
      .ok ⟨"A",values⟩ := rfl
  apply Form.construct ok rfl
  · intro f x t h
    simp [List.lookup_cons] at h
    split at h
    · obtain ⟨rfl,rfl⟩ := h
      exact .field rfl
    · contradiction
  · intro _ _ _ h
    contradiction
  · intro fs hf
    cases (show some fields = some fs from hf)
    exact .compare (t := "Count") .le (by decide) (by decide) (.field rfl) (.field rfl)

-- Route metadata can decide a tag test without making the tag a value.
private def tags := routeTags "A" "Desk.Put"
#guard (expression types [] (Scalar.atom 6 "@state") tags).toOption.isNone
#guard (expression {types with states := [("A",[])]} []
    (Scalar.binary (Scalar.token 6 "state") "is" (Scalar.token 6 "A")) tags).toOption ==
  some (.truth true,"Bool")
#guard match expression types [] (Scalar.binary (Scalar.num 6 1) "*" (Scalar.atom 6 "x")) with
  | .error "line 6: expected a natural factor" => true
  | _ => false

private def shared := "module Groups
key K
type Count = Int[0..4]
type Cost = Int[0..4]
source Desk = Put(n: Count) | Apply(k: Count)
policy allow(x: Count, k: Count) -> Bool { when k > 0 -> true else -> false }
process P by K {
  state A(n: Count) | B(n: Cost)
  start Desk.Put(n) -> A(n)
  in A | B { on Desk.Apply { when allow(state.n, event.k) -> B(n = 1) else -> reject Zero } }
  otherwise reject Bad
}"

private def wildcard := "module Visibility
key K
type Count = Int[0..4]
type Cost = Int[0..4]
source Desk = Add(n: Count) | Charge(n: Cost)
policy base(x: Count) -> Count { when true -> 2 else -> 2 }
process P by K {
  state A(n: Count)
  start Desk.Add -> A(n = 2)
  start Desk.Charge -> A(n = 2)
  otherwise reject Bad
}
contract Price {
  in fresh on any
  must commit A(n = base(event.n)) requests exactly []
}"

private def renamed := "module Rename
key K
type Count = Int[0..4]
type Cost = Int[0..4]
source Desk = Open(id: K, n: Count) | Adjust(n: Cost)
sink Billing = Charge(fee: Cost, units: Count)
process P by K {
  fixed id: K
  state A(n: Count) | Full(n: Count, fee: Cost)
  start Desk.Open(id, n) -> A(n)
  in A(n as saved) {
    on Desk.Adjust(n as price) -> Full(n = saved, fee = price)
      emit Billing.Charge(units = saved, fee = price)
  }
  otherwise reject Bad
}
example Carry {
  Desk.Open(id = \"K1\", n = 2) -> A(id = \"K1\", n = 2)
  Desk.Adjust(n = 3) -> Full(id = \"K1\", n = 2, fee = 3) emit Billing.Charge(fee = 3, units = 2)
}"

private def compileSource (src : String) := (Snapshot.mk src []).compile

private def rejects (src why : String) : IO Unit := do
  match compileSource src with
  | .error msg => unless msg.contains why do throw <| IO.userError msg
  | .ok _ => throw <| IO.userError s!"expected {why} in {src}"

def main : IO Unit := do
  -- The two occurrences of n have equal ranges and different types.
  rejects (renamed.replace "n = saved" "n = price") "expected Count, found Cost"
  rejects (renamed.replace "units = saved" "units = price") "expected Count, found Cost"
  rejects (renamed.replace "n as price" "n as id") "binding shadows fixed field id"
  rejects (renamed.replace "n as saved" "id as saved") "invalid repeated or fixed binding id"
  IO.FS.withTempDir fun dir => discard <| Application.write dir renamed
  -- Both policies ignore their first parameter. Check it before substitution.
  rejects shared "line 10: inconsistent type of state.n"
  rejects (shared.replace "in A | B" "in B | A") "inconsistent type of state.n"
  rejects (shared.replace "B(n: Cost)" "B(m: Cost)") "unknown state.n"
  let unused := shared.replace "state.n" "1"
  discard <| IO.ofExcept (compileSource unused)
  rejects (unused ++ "\ninvariant Both { in A | B always allow(state.n, 2) }")
    "inconsistent type of state.n"
  let localName := (shared.replace "in A | B" "in A(n as x) | B(m as x)").replace "state.n" "x"
    |>.replace "B(n: Cost)" "B(m: Count)" |>.replace "B(n = 1)" "B(m = 1)"
  discard <| IO.ofExcept (compileSource localName)
  rejects (localName.replace "B(m: Count)" "B(m: Cost)") "inconsistent bindings"
  rejects wildcard "line 15: inconsistent type of event.n"
  let coverSource := (wildcard.splitOn "contract Price").head! ++
    "cover Both { in fresh on any when base(event.n) == 2 }"
  rejects coverSource "inconsistent type of event.n"
  rejects (wildcard.replace "Charge(n: Cost)" "Charge(k: Count)") "unknown event.n"
  rejects (wildcard.replace "in fresh on any" "in A after 5min") "unknown event.n"
  rejects ((wildcard.replace "in fresh on any" "in any on Desk.Add").replace "event.n" "state.n")
    "unknown state.n"
  discard <| IO.ofExcept (compileSource (wildcard.replace "on any" "on Desk.Add"))
  -- A sink cannot contribute a field to an input selector. The example
  -- exercises the same request grammar as an outgoing message.
  let ok := wildcard.replace "Charge(n: Cost)" "Charge(n: Count)\nsink Audit = Post(n: Cost)"
    |>.replace "contract Price" "contracts complete otherwise reject Bad\ncontract Price"
  IO.FS.withTempDir fun dir => do
    discard <| Application.write dir (ok ++ "\nexample SecondInput { Desk.Charge(n = 4) -> A(n = 2) }")
