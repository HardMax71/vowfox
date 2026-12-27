import Fox.Application.Generate

/- Lower the checked decision once. Keep the explicit cases and the common
   refusal separate, so the output grows with handlers, not state × event. -/
namespace Fox.Codegen

inductive Target where
  | python | scala | rust
  deriving BEq, Repr, Inhabited

def targets := [Target.python, .scala, .rust]

def Target.name : Target → String
  | .python => "python"
  | .scala => "scala"
  | .rust => "rust"

def Target.ext : Target → String
  | .python => "py"
  | .scala => "scala"
  | .rust => "rs"

def Target.testName (t : Target) (m : Program) :=
  (if t == .scala then "Test_" else "test_") ++ Generate.moduleName m ++ "." ++ t.ext

def comma := String.intercalate ", "
def lines := String.intercalate "\n"
def indent (n : Nat) (s : String) : String :=
  lines <| (s.splitOn "\n").map fun line =>
    if line.isEmpty then "" else String.ofList (List.replicate n ' ') ++ line

inductive Kind where
  | state | event | request
  deriving BEq, Inhabited

def Kind.name : Kind → String
  | .state => "State"
  | .event => "Event"
  | .request => "Request"

def Kind.schema (k : Kind) (m : Program) : Schema :=
  match k with | .state => m.states | .event => m.events | .request => m.sinks

def Kind.side (k : Kind) := if k == .state then "state" else "event"

def kinds := [Kind.state, .event, .request]

def reversible (m : Program) := m.annotations.any (·.kind == "undo")

def variants (m : Program) (k : Kind) :=
  k.schema m ++ if k == .event && reversible m then [("Undo",[])] else []

private def simple (tag : String) := tag.replace "." ""

/-- Keep domain names unless flattening Port.Message would be ambiguous
    or shadow a name used by one of the runtimes. Reserve Fox for escapes. -/
def Kind.ctor (k : Kind) (m : Program) (tag : String) : String := Id.run do
  if k == .state && tag == "fresh" then return "Fresh"
  if k == .event && tag == "Undo" then return "Undo"
  let name := simple tag
  let reserved := ["Fresh", "Undo", "State", "Event", "Request", "Answer", "Store", "Commit", "Reject",
    "True", "False", "None", "ValueError", "TypeAlias", "NoReturn", "Self", "Some", "Ok", "Err",
    "Default", "BigInt", "String", "Vec", "HashSet", "Option", "Result", "Left", "Right", "Either",
    "Set", "Vector", "List", "Nil", "Boolean", "Int", "Unit", "Any", "Nothing", "Null", "Object"]
  if name.startsWith "Fox" || reserved.contains name || kinds.any (fun other =>
      (variants m other).any fun (alt,_) => (other != k || alt != tag) && simple alt == name) then
    let size := match tag.splitOn "." with
      | [port,_] => toString port.length
      | _ => ""
    return "Fox" ++ k.name ++ size ++ name
  return name

/-- Rust exposes positional fields. Use their position for a private binding
    when the original spelling would violate rustc's naming rules. A Fox
    field cannot start with a digit, so no user field can capture it. -/
def args (t : Target) (k : Kind) (fs : Fields) : List String :=
  fs.zipIdx.map fun ((f,_),i) =>
    let localName := if t == .rust && (f.any Char.isUpper || f.contains "__") then toString i else f
    k.side ++ "_" ++ localName

def bindings (t : Target) (k : Kind) (fs : Fields) : Values :=
  (fs.zip (args t k fs)).map fun ((f,_),v) => (k.side ++ "_" ++ f, Expr.var v)

def checkSupported (m : Program) : Check Unit := do
  if m.annotations.any (·.kind == "journal") then
    throw "native targets do not support journals yet, use --target lean"
  for k in kinds do
    let ns := (k.schema m).map fun (tag,_) => k.ctor m tag
    if ns.eraseDups.length != ns.length then throw "target constructor name collision"

/-- Keep the gate order. In particular a mismatched key must be refused
    before considering any amount checks in that handler. -/
structure Cases where
  tests : List (Expr × Answer)
  fallback : Answer

def Cases.run (ρ : Assignment) (c : Cases) : Answer :=
  match c.tests.find? (fun p => p.1.holds ρ) with
  | none => evaluateAnswer ρ c.fallback
  | some (_, a) => evaluateAnswer ρ a

private def compact (c : Cases) : Cases :=
  match c.tests with
  | [(.truth true, a)] => ⟨[], a⟩
  | _ => c

private theorem compact_run (c : Cases) (ρ : Assignment) : (compact c).run ρ = c.run ρ := by
  unfold compact
  split
  · rename_i _ h
    simp [Cases.run, h, Expr.holds, Expr.val]
  · rfl

def lower : Core.Decision → Cases
  | .gate _ test reason rest =>
    let c := lower rest
    {c with tests := (test.compile.not', .reject reason) :: c.tests}
  | .choose bs d =>
    let tests := bs.map fun b => (b.test.compile, Core.compileAction b.action)
    compact ⟨tests, (d.map fun x => Core.compileAction x.2).getD (.reject "Unreachable")⟩

private theorem choose_run (bs : List Core.Branch) (ρ : Assignment) (d : Option (Nat × Core.Action))
    (ok : ∃ a, (Core.Decision.choose bs d).Answers ρ a) :
    (Core.Decision.choose bs d).Answers ρ ((lower (.choose bs d)).run ρ) := by
  simp only [Core.Decision.Answers, Core.Decision.denote, Fox.Handler.Answers, lower, compact_run] at *
  unfold Cases.run
  split
  · rename_i h
    have missed : Missing (bs.map (Core.Branch.denote ρ)) := by
      simp [Missing, Core.Branch.denote]
      intro b mem yes
      have off := List.find?_eq_none.mp h _ (List.mem_map_of_mem mem)
      have on := (Core.Guard.correct b.test ρ).mpr yes
      simp [Expr.holds, Expr.Holds] at off on
      contradiction
    obtain ⟨a,selected | ⟨_,eq⟩⟩ := ok
    · obtain ⟨r, mem, en, _⟩ := selected
      exact False.elim (missed r mem en)
    · right
      refine ⟨missed,?_⟩
      cases d <;> simp_all
  · rename_i p a h
    obtain ⟨b,mem,eq⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    have yes := List.find?_some h
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    left
    refine ⟨_, List.mem_map_of_mem mem, ?_, ?_⟩
    · exact (Core.Guard.correct ..).mp (by simpa [Expr.holds, Expr.Holds] using yes)
    · simp [Core.Branch.denote]

private theorem lower_answers (d : Core.Decision) (ρ : Assignment) (ok : ∃ a, d.Answers ρ a) :
    d.Answers ρ ((lower d).run ρ) := by
  induction d with
  | choose bs fallback => exact choose_run bs ρ fallback ok
  | gate l test reason rest ih =>
    simp only [Core.Decision.Answers, Core.Decision.denote, Fox.Handler.Answers] at ok ⊢
    by_cases h : test.denote ρ
    · have off : test.compile.not'.holds ρ = false := by
        simpa [Expr.holds, Expr.Holds, Expr.not', Expr.val] using (Core.Guard.correct test ρ).mpr h
      simp only [lower, Cases.run, List.find?_cons, off]
      exact .inr ⟨h, ih (by simpa [h, Core.Decision.Answers] using ok)⟩
    · have on : test.compile.not'.holds ρ = true := by
        have hn := (Expr.not_holds test.compile ρ).mpr (by simpa using h)
        simpa [Expr.holds, Expr.Holds] using hn
      left
      exact ⟨h, by simp [lower, Cases.run, on, evaluateAnswer]⟩

/-- The ordered tests shared by the printers implement the unordered Fox
    rule set whenever the local checks establish one enabled occurrence. -/
theorem lower_correct (d : Core.Decision) (ρ : Assignment) (a : Answer)
    (unique : Single ((d.compile .yes).map (Rule.denote ρ)) a) :
    (lower d).run ρ = a := by
  have spec := fun b => (Core.compilation_preserves_semantics d ρ b).symm.trans (unique.only b)
  exact ((spec _).mp (lower_answers d ρ ⟨a, (spec a).mpr rfl⟩)).symm

private def refs : Answer → List String
  | .reject _ => []
  | .commit s ws => (s :: ws).flatMap fun r => r.fields.flatMap (·.2.names)

structure Handler where
  state : String
  event : String
  body : Cases
  save : Bool
  delay : Option Nat

private def pattern (m : Program) (k : Kind) (tag : String) (vs : Values) (used : List String) : String :=
  let names := vs.map fun (name,v) =>
    match v with
    | .var id => if used.contains name then id else "_"
    | _ => "_"
  k.ctor m tag ++ (if names.isEmpty then "" else "(" ++ comma names ++ ")")

private def bindCases (vs : Values) (body : Cases) : Cases :=
  let bindRecord := fun (r : Record) => {r with fields := r.fields.map fun (f,e) => (f, e.subst vs)}
  let bind := fun (a : Answer) => match a with
    | .reject _ => a
    | .commit s ws => .commit (bindRecord s) (ws.map bindRecord)
  ⟨body.tests.map (fun (t,a) => (t.subst vs, bind a)), bind body.fallback⟩

def handlers (t : Target) (m : Program) : List Handler :=
  (m.routes.filter (·.explicit)).map fun r =>
    let body := lower r.handler
    let used := refs body.fallback ++ body.tests.flatMap (fun (test,a) => test.names ++ refs a)
    let state := bindings t .state (m.states.lookup r.state).get!
    let event := bindings t .event ((m.events.lookup r.event).getD [])
    let e := if r.event == "after" then "" else pattern m .event r.event event used
    ⟨pattern m .state r.state state used, e, bindCases (state ++ event) body,
      r.reversible, if e.isEmpty then m.timers.lookup r.state else none⟩

def hasDefault (m : Program) := reversible m || m.routes.any (!·.explicit)

def otherwise (m : Program) : Answer :=
  match m.routes.find? (!·.explicit) with
  | some r => (lower r.handler).fallback
  | none => .reject "Unreachable"

def isKey (m : Program) (ty : String) := m.types.lookup ty == some .key

def bounds (m : Program) (ty : String) : Nat × Nat :=
  match m.types.lookup ty with
  | some (.number lo hi) => (lo,hi)
  | some .instant => (0, 2^63-1)
  | _ => (1,0)

def literal (t : Target) (i : Int) : String :=
  match t with
  | .python => if i.natAbs < 10^640 then toString i else
      (if i < 0 then "-" else "") ++ "0x" ++ String.ofList (Nat.toDigits 16 i.natAbs)
  | .scala => "BigInt(\"" ++ toString i ++ "\")"
  | .rust => if i.natAbs < 2^63 then s!"BigInt::from({i}i64)"
      else s!"\"{i}\".parse::<BigInt>().unwrap()"

private def operator (t : Target) : String → String
  | "and" => if t == .python then "and" else "&&"
  | "or" => if t == .python then "or" else "||"
  | op => op

private def variableName (t : Target) (v : String) :=
  if t == .rust then v ++ ".clone()" else v

private def binary (t : Target) (op : String) (x y : Expr) (a b : String) : String :=
  let (l,r) := match t, x, y with
    | .rust, .var u, .var v =>
      if ["==","!=","<",">","<=",">="].contains op then (u,v) else (a,b)
    | _, _, _ => (a,b)
  "(" ++ l ++ " " ++ operator t op ++ " " ++ r ++ ")"

private def ungroup (text : String) : String :=
  if text.startsWith "(" then (text.drop 1 |>.dropEnd 1).toString else text

def expr (t : Target) : Expr → String
  | .num i => literal t i
  | .var v => variableName t v
  | .truth b => if t == .python then (if b then "True" else "False") else toString b
  | .op "not" (.op op x y) _ =>
    let inverse := [("==","!="), ("!=","=="), ("<",">="), (">","<="), ("<=",">"), (">=","<")]
    match inverse.lookup op with
    | some relation => binary t relation x y (expr t x) (expr t y)
    | none => (if t == .python then "not " else "!") ++ expr t (.op op x y)
  | .op "not" x _ => (if t == .python then "not " else "!") ++ "(" ++ expr t x ++ ")"
  | .op op x y => binary t op x y (expr t x) (expr t y)
  | .choose p x y =>
    let a := expr t x
    let b := expr t y
    let c := ungroup (expr t p)
    match t with
    | .python => s!"({a} if {c} else {b})"
    | .scala => s!"(if ({c}) {a} else {b})"
    | .rust => "(if " ++ c ++ " { " ++ ungroup a ++ " } else { " ++ ungroup b ++ " })"

def guardExpr (t : Target) (e : Expr) := ungroup (expr t e)

def record (m : Program) (t : Target) (k : Kind) (r : Record) : String :=
  k.ctor m r.tag ++ if r.fields.isEmpty && t != .python then "" else
    "(" ++ comma (r.fields.map (fun (_,x) => guardExpr t x)) ++ ")"

def header (t : Target) (m : Program) (notes : List String) : String :=
  let marker := if t == .python then "# " else "// "
  let intro := ["Generated by vow from " ++ m.name ++ ". DO NOT EDIT. Regenerate from Fox.",
    "Use integer minor units for decimals and zero-based indices for choices."]
  lines <| (intro ++ notes.map (fun s => (s.drop 7).toString)).map (marker ++ ·)

def call (pat : String) := if pat.endsWith ")" then pat else pat ++ "()"

end Fox.Codegen
