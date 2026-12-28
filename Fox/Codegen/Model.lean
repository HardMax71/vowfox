import Fox.Application.Generate

/- Lower the checked decision once. Keep the explicit cases and the common
   refusal separate, so the output grows with handlers, not state × event. -/
namespace Fox.Codegen

/-- An expression and whether it needs parentheses inside another one. -/
structure Text where
  text : String
  compound : Bool := false

def Text.grouped (x : Text) := if x.compound then "(" ++ x.text ++ ")" else x.text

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
    "True", "False", "None", "ValueError", "ClassVar", "Literal", "TypeAlias", "NoReturn", "Self", "Some",
    "Ok", "Err", "Default", "BigInt", "String", "Vec", "HashSet", "Option", "Result", "Left", "Right",
    "Either", "Set", "Vector", "List", "Nil", "Boolean", "Int", "Unit", "Any", "Nothing", "Null", "Object"]
  if name.startsWith "Fox" || reserved.contains name || kinds.any (fun other =>
      (variants m other).any fun (alt,_) => (other != k || alt != tag) && simple alt == name) then
    let size := match tag.splitOn "." with
      | [port,_] => toString port.length
      | _ => ""
    return "Fox" ++ k.name ++ size ++ name
  return name

/-- What the shared code needs to know about a language. -/
structure Syntax where
  comment : String := "// "
  and : String := "&&"
  or : String := "||"
  not : String := "!"
  truth : Bool → String := toString
  empty : String := ""
  scope : Kind → String := fun _ => ""
  literal : Int → String
  read : String → String := id
  binding : Nat → String → String := fun _ f => f
  choose : String → Text → Text → String

def Syntax.ctor (l : Syntax) (m : Program) (k : Kind) (tag : String) := l.scope k ++ k.ctor m tag

/-- Rust exposes positional fields. Use their position for a private binding
    when the original spelling would violate rustc's naming rules. A Fox
    field cannot start with a digit, so no user field can capture it. -/
def args (l : Syntax) (k : Kind) (fs : Fields) : List String :=
  fs.zipIdx.map fun ((f,_),i) => k.side ++ "_" ++ l.binding i f

def bindings (l : Syntax) (k : Kind) (fs : Fields) : Values :=
  (fs.zip (args l k fs)).map fun ((f,_),v) => (k.side ++ "_" ++ f, Expr.var v)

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

private def refs (a : Answer) : List String := (Answer.values a).flatMap (·.names)

/-- The roundings that the printed tests, answers and invariants call. -/
def usedRoundings (m : Program) : List String :=
  let rules := m.routes.map fun r => lower r.handler
  let values : List Expr := rules.flatMap fun c =>
    c.tests.map (·.1) ++ (c.fallback :: c.tests.map (·.2)).flatMap Answer.values
  let used := (values ++ m.states.map (m.inv ·.1)).flatMap (·.rounded)
  roundings.filter fun mode => used.any fun | .op o _ _ => o == mode | _ => false

structure Handler where
  state : String
  event : String
  body : Cases
  save : Bool
  delay : Option Nat

private def pattern (l : Syntax) (m : Program) (k : Kind) (tag : String) (vs : Values) (used : List String) : String :=
  let names := vs.map fun (name,v) =>
    match v with
    | .var id => if used.contains name then id else "_"
    | _ => "_"
  l.ctor m k tag ++ (if names.isEmpty then "" else "(" ++ comma names ++ ")")

private def bindCases (vs : Values) (body : Cases) : Cases :=
  let bindRecord := fun (r : Record) => {r with fields := r.fields.map fun (f,e) => (f, e.subst vs)}
  let bind := fun (a : Answer) => match a with
    | .reject _ => a
    | .commit s ws => .commit (bindRecord s) (ws.map bindRecord)
  ⟨body.tests.map (fun (t,a) => (t.subst vs, bind a)), bind body.fallback⟩

def handlers (l : Syntax) (m : Program) : List Handler :=
  (m.routes.filter (·.explicit)).map fun r =>
    let body := lower r.handler
    let used := refs body.fallback ++ body.tests.flatMap (fun (test,a) => test.names ++ refs a)
    let state := bindings l .state (m.states.lookup r.state).get!
    let event := bindings l .event ((m.events.lookup r.event).getD [])
    let e := if r.event == "after" then "" else pattern l m .event r.event event used
    ⟨pattern l m .state r.state state used, e, bindCases (state ++ event) body,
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

private def binary (l : Syntax) (op : String) (x y : Expr) (a b : Text) : Text :=
  let sign := match op with | "and" => l.and | "or" => l.or | _ => op
  match x, y with
  | .var u, .var v =>
    if ["==","!=","<",">","<=",">="].contains op then ⟨s!"{u} {op} {v}",true⟩
    else ⟨s!"{a.text} {sign} {b.text}",true⟩
  | _, _ => ⟨s!"{a.grouped} {sign} {b.grouped}",true⟩

def expr (l : Syntax) : Expr → Text
  | .num i => {text := l.literal i}
  | .var v => {text := l.read v}
  | .truth b => {text := l.truth b}
  | .op "not" (.op op x y) _ =>
    let inverse := [("==","!="), ("!=","=="), ("<",">="), (">","<="), ("<=",">"), (">=","<")]
    match inverse.lookup op with
    | some relation => binary l relation x y (expr l x) (expr l y)
    | none => {text := l.not ++ (expr l (.op op x y)).grouped}
  | .op "not" x _ => {text := l.not ++ "(" ++ (expr l x).grouped ++ ")"}
  | .op op x y =>
    if roundings.contains op then {text := s!"{op}({(expr l x).text}, {(expr l y).text})"}
    else binary l op x y (expr l x) (expr l y)
  | .choose p x y => ⟨l.choose (expr l p).text (expr l x) (expr l y),true⟩

def record (m : Program) (l : Syntax) (k : Kind) (r : Record) : String :=
  l.ctor m k r.tag ++ if r.fields.isEmpty then l.empty else
    "(" ++ comma (r.fields.map (fun (_,x) => (expr l x).text)) ++ ")"

def header (l : Syntax) (m : Program) (notes : List String) : String :=
  let intro := ["Generated by vowfox from " ++ m.name ++ ". DO NOT EDIT. Regenerate from Fox.",
    "Use integer minor units for decimals and zero-based indices for choices."]
  lines <| (intro ++ notes.map (fun s => (s.drop 7).toString)).map (l.comment ++ ·)

def call (pat : String) := if pat.endsWith ")" then pat else pat ++ "()"

end Fox.Codegen
