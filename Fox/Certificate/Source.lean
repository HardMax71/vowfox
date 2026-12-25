import Fox.Certificate.Generate
import Fox.Syntax.Derivation
import Fox.Extension.Commitment
import Fox.Check.Plan
import Lean.Elab.Command

/- The certificate elaborator reads a snapshot and emits the surface decisions
   without calling compile, lower, obligations, or the solver. It shares the
   grammar, import resolution and nominal schema with the checker. -/
namespace Fox.Source

private def wrap (op a b : String) := "(" ++ a ++ " " ++ op ++ " " ++ b ++ ")"

-- Interpret source expressions directly as Lean syntax. In particular this
-- does not go through Expr.subst, the SMT renderer or flattened guards.
private partial def expr (env : Table String) (n : Node) : Check String := do
  if n.kind == "atom" then
    if n.word 0 == "(" && n.parts.size == 8 then
      return "(if " ++ (← expr env (n.arg 2)) ++ " then " ++ (← expr env (n.arg 4)) ++
        " else " ++ (← expr env (n.arg 6)) ++ ")"
    if n.word 0 == "(" && n.parts.size == 3 then return ← expr env (n.arg 1)
    let s := n.text
    if s == "true" || s == "false" then return if s == "true" then "True" else "False"
    let num := if s.endsWith "ms" then (s.dropEnd 2).toString else s
    if num.toNat?.isSome then return "(" ++ num ++ " : Int)"
    return ← lookup n env s
  if n.parts.size == 3 && n.word 1 == "is" then
    return if (← lookup n env ("@" ++ n.word 0)) == (n.arg 2).text then "True" else "False"
  if n.word 0 == "not" then return "(¬ " ++ (← expr env (n.arg 1)) ++ ")"
  let mut lhs ← expr env (n.arg 0)
  for i in [1:n.parts.size:2] do
    let token := n.word i
    let rhs ← if token == "*" then pure (n.word (i+1)) else expr env (n.arg (i+1))
    let op := match token with
      | "==" => "=" | "!=" => "≠" | "and" => "∧" | "or" => "∨" | "implies" => "→"
      | "<=" => "≤" | ">=" => "≥" | _ => token
    lhs := wrap op lhs rhs
  return lhs

private def arguments (env : Table String) (schema : Schema) (fixed : Table String)
    (n : Node) : Check String := do
  let tag := (n.arg 0).text
  let fields ← lookup n schema tag
  let mut named := fixed
  for a in (n.one "arguments").all "argument" do
    let name := a.word 0
    let v ← if a.parts.size == 1 then lookup a env name else expr env (a.arg 2)
    named ← insert a named name v
  let args ← fields.mapM fun (f,_) => lookup n named f
  let kind := if n.kind == "record" then "S" else "W"
  return "(" ++ kind ++ "." ++ kind ++ "_" ++ tag.replace "." "_" ++
    String.join (args.map (" " ++ ·)) ++ ")"

private def answer (m : SchemaSet) (env fixed : Table String) (n : Node) : Check String := do
  if n.kind == "refusal" then return s!"(Result.reject \"{n.word 1}\")"
  let dest ← arguments env m.states fixed (n.one "record")
  let work ← (n.all "request").mapM (arguments env m.sinks [])
  return s!"(Result.commit {dest} [{String.intercalate ", " work}])"

private def single (out : String) := s!"Handler.choose [⟨True, {out}⟩] none"

private def handler (m : SchemaSet) (p : Node) (s e : String) : Check String := do
  let mut found := []
  if s == "fresh" then
    for start in p.all "start" do
      if ((start.one "input").one "port").text == e then found := (default,start) :: found
  else
    for block in p.all "block" do
      for pat in block.all "pattern" do
        if pat.word 0 != s then continue
        for r in block.all "route" do
          let tag := if r.has "duration" then "after" else ((r.one "input").one "port").text
          if tag == e then found := (pat,r) :: found
  if found.isEmpty then
    if e == "after" then return "Handler.choose [] none"
    return single s!"(Result.reject \"{p.word (p.parts.size-2)}\")"
  let [(pat,src)] := found | throw "ambiguous source handler"
  let fixed := m.fixed.map fun (f,_) => (f, (if s == "fresh" then "event_" else "state_") ++ f)
  let mut env := ("@state",s) :: ("@event",e) :: (if s == "fresh" then [] else fixed)
  for (side,node,fields) in [("state",pat,(m.states.lookup s).get!),
      ("event",src.one "input",(m.events.lookup e).getD [])] do
    for (f,_) in fields do env := (side ++ "." ++ f,side ++ "_" ++ f) :: env
    for b in (node.one "bindings").all "binding" do
      env := (b.parts.back!.kind,side ++ "_" ++ b.word 0) :: env
  if e == "after" then return single (← answer m env fixed (src.one "move"))
  let body := (src.one "handler").one "body"
  let mut gates := []
  if let some names := body.find? "names" then
    let pairs := names.names.map fun f => s!"(state_{f} = event_{f})"
    gates := [(String.intercalate " ∧ " pairs,body.one "refusal")]
  if body.has "require" then
    gates := ((← expr env (body.one "expr")),(body.all "refusal").getLast!) :: gates
  let mut cases := []
  let mut fallback := "none"
  for i in [:body.parts.size] do
    let part := body.arg i
    if part.kind != "result" then continue
    let result ← answer m env fixed (part.arg 0)
    if i ≥ 2 && body.word (i-2) == "else" then fallback := "(some " ++ result ++ ")"
    else
      let g ← if i ≥ 2 && body.word (i-2) == "expr" then expr env (body.arg (i-2)) else pure "True"
      cases := cases ++ [s!"⟨{g}, {result}⟩"]
  let mut h := s!"Handler.choose [{String.intercalate ", " cases}] {fallback}"
  for (test,refusal) in gates do
    h := s!"Handler.gate ({test}) {← answer m env fixed refusal} ({h})"
  return h

private def bounds (m : SchemaSet) (side : String) (fs : Fields) : String := Id.run do
  let mut tests := []
  for (f,t) in fs do
    let dom := (m.types.lookup t).get!
    if dom == .key then continue
    let (a,b) := match dom with
      | .number lo hi => (lo,hi)
      | _ => (0,2^63-1)
    let x := side ++ "_" ++ f
    tests := tests ++ [s!"({a} ≤ {x} ∧ {x} ≤ {b})"]
  return if tests.isEmpty then "True" else String.intercalate " ∧ " tests

private def selectors (n : Node) (s e : String) : Bool :=
  let q := n.one "premise"
  let state := if q.has "tags" then (q.one "tags").names.contains s
               else q.word 1 == "any" || s == "fresh"
  state && (if q.has "duration" then e == "after" else
    e != "after" && (!q.has "port" || (q.one "port").text == e))

private def requirements (m : SchemaSet) (anns : List Node) (s e : String)
    (env : Table String) (invs : List String) : Check String := do
  let full := anns.find? (·.kind == "completeness")
  let mut precise := []
  let mut tests := []
  for c in anns.filter (fun a => a.kind == "contract" && a.has "premise" && selectors a s e) do
    let mut condition := "True"
    if let some test := (c.one "premise").find? "expr" then condition ← expr env test
    if c.has "within" then
      for i in invs.reverse do condition := if condition == "True" then i else wrap "∧" i condition
    let o := c.one "outcome"
    let mut rhs := ""
    if o.word 0 == "reject" then
      rhs := s!"d = Result.reject \"{o.word 1}\""
      precise := precise ++ [condition]
    else if o.word 0 == "not" then
      rhs := s!"∀ w ∈ d.work, port w ≠ \"{(o.one "port").text}\""
    else
      let record := o.find? "record"
      let tag := if let some t := record then t.word 0 else o.word 2
      let fields ← lookup o m.states tag
      let dest := Proof.pattern "S" tag "next" fields
      let mut test := "True"
      if let some t := record then
        let fixed := m.fixed.map fun (f,_) => (f, (if s == "fresh" then "event_" else "state_") ++ f)
        test := wrap "=" dest (← arguments env m.states fixed t)
      else if let some post := o.find? "expr" then
        let next := fields.map fun (f,_) => ("next." ++ f,"next_" ++ f)
        test ← expr (next ++ env) post
      let mut work := ""
      let wc := o.one "requestCheck"
      if wc.word 0 == "exactly" then
        let ws ← (wc.all "request").mapM (arguments env m.sinks [])
        work := " ∧ ws = [" ++ String.intercalate ", " ws ++ "]"
        if record.isSome then precise := precise ++ [condition]
      rhs := s!"match d with | .commit {dest} ws => ({test}){work} | _ => False"
    tests := tests ++ [s!"({condition} → ({rhs}))"]
  if let some f := full then
    if tests.isEmpty && e != "after" && f.has "refusal" then
      tests := [s!"(True → (d = Result.reject \"{(f.one "refusal").word 1}\"))"]
      precise := ["True"]
    let coverage := if precise.isEmpty then "False" else "(" ++ String.intercalate " ∨ " precise ++ ")"
    tests := coverage :: tests
  return if tests.isEmpty then "True" else String.intercalate " ∧ " tests

-- Interpret the postcondition on an arbitrary result. In particular, do
-- not select the handler branches or enumerate the solver's obligations.
private def promises (m : SchemaSet) (ds : List Duty) (s e : String) (rev : Bool) : String := Id.run do
  if ds.isEmpty then return "True"
  let check := fun a => (Expr.every (ds.map fun d =>
    Expr.conj (d.allows m s e a) (if rev then d.unchanged s a else Expr.yes))).lean
  let mut out := "match d with | .reject _ => " ++ check (.reject "")
  for (tag,fs) in m.states do
    let dest := Proof.pattern "S" tag "next" fs
    let t := Record.mk tag (variables "next" fs)
    out := out ++ s!" | .commit {dest} _ => {check (.commit t [])}"
  return out

def declarations (snapshot : Snapshot) : Check (List String) := do
  let (unit,_) ← snapshot.resolve
  let m ← schemas unit
  let p := unit.one "process"
  let anns := (unit.all "annotation").map (·.arg 0)
  let duties ← Duty.collect {toSchemaSet := m, name := (unit.arg 1).text, annotations := anns}
  let mut timers := []
  for b in p.all "block" do
    for pat in b.all "pattern" do
      for r in b.all "route" do
        if r.has "duration" then timers := timers ++ [(pat.word 0,duration (r.arg 1))]
  let mut original := "def original : S → E → Handler (Result S W)\n"
  let mut contracts := "def originalRequired : S → E → Result S W → Prop\n"
  let mut commitments := "def promises : S → E → Result S W → Prop\n"
  let mut valid := "def originalInv : S → Prop\n"
  let mut admitted := "def originalDomain : S → E → Prop\n"
  let mut reversible := "def originalRev : S → E → Bool\n"
  let mut delay := "def originalDelay : S → Option Nat\n"
  let events := if timers.isEmpty then m.events else m.events ++ [("after",[])]
  for (s,fs) in m.states do
    let state := Proof.pattern "S" s "state" fs
    let env := ("@state",s) :: fs.map fun (f,_) => ("state." ++ f,"state_" ++ f)
    let mut inv := bounds m "state" fs
    let mut invs := []
    for a in anns.filter (·.kind == "invariant") do
      if (a.one "tags").names.contains s then
        let test ← expr env (a.one "expr")
        invs := test :: invs
    for test in invs do inv := wrap "∧" inv test
    valid := valid ++ s!"  | {state} => {inv}\n"
    delay := delay ++ s!"  | {state} => {reprStr (timers.lookup s)}\n"
    for (e,ef) in events do
      let event := Proof.pattern "E" e "event" ef
      let lhs := s!"  | {state}, {event} => "
      let context := ("@event",e) :: env ++ ef.map fun (f,_) => ("event." ++ f,"event_" ++ f)
      let props ← if e == "after" && (timers.lookup s).isNone then pure "True"
                  else requirements m anns s e context invs
      contracts := contracts ++ s!"  | {state}, {event}, d => {props}\n"
      let mut rev := false
      for u in anns.filter (·.kind == "undo") do
        for ts in u.all "tags", port in u.all "port" do
          if ts.names.contains s && port.text == e then rev := true
      commitments := commitments ++ s!"  | {state}, {event}, d => {promises m duties s e rev}\n"
      let typed := if e == "after" && (timers.lookup s).isNone then "False" else
        wrap "∧" (bounds m "state" fs) (bounds m "event" ef)
      admitted := admitted ++ lhs ++ typed ++ "\n"
      original := original ++ lhs ++ (← handler m p s e) ++ "\n"
      reversible := reversible ++ lhs ++ toString rev ++ "\n"
  return [original,valid,admitted,reversible,delay,contracts,commitments]

-- Only the resolved parts of a program enter the verification conditions.
-- Annotation syntax is checked separately by rebuilding the extension plan.
def core (m : Program) :=
  (m.toSchemaSet,m.name,m.invs,m.timers,m.routes,m.complete)

abbrev CoreImage := SchemaSet × String × Table (Table Expr) × Table Nat × List Route × Bool

def bindTrees : List Node → Check (CoreImage × History.Policy × List Query)
  | [] => .error "missing module"
  | unit :: libs => do
    let m ← compile (← resolveTrees unit libs).1
    let p ← plan m
    let pol ← historyPolicy m p.exchanges
    return (core m,pol,p.extra.toList)

def exampleProgram : List Node → Check Program
  | [] => .error "missing module"
  | unit :: libs => do compile (← resolveTrees unit libs).1

def examples (m : Program) := m.annotations.filter (·.kind == "example")

def exampleCheck (ts : List Node) :=
  match exampleProgram ts with
  | .error _ => false
  | .ok m => (examples m).all fun n => (replay m n).toOption.isSome

def ExamplesVerified (ts : List Node) :=
  ∃ m, exampleProgram ts = .ok m ∧ ∀ n ∈ examples m, replay m n = .ok ()

theorem example_sound {ts} (ok : exampleCheck ts) : ExamplesVerified ts := by
  unfold exampleCheck at ok
  split at ok
  · contradiction
  next m built =>
    refine ⟨m,built,?_⟩
    intro n hn
    have done := List.all_eq_true.mp ok n hn
    cases run : replay m n <;> simp_all [Except.toOption]

def journalPlan : List Node → Check (Program × Journal.Spec)
  | [] => .error "missing module"
  | unit :: libs => do
    let m ← compile (← resolveTrees unit libs).1
    let some j ← Journal.resolve m (← Duty.collect m) | throw "missing journal"
    return (m,j)

def histories (m : Program) := m.annotations.filter (·.kind == "history")

def journalCheck (ts : List Node) :=
  match journalPlan ts with
  | .error _ => false
  | .ok (m,j) => (histories m).all fun h => (Journal.replay m j h).toOption.isSome

def JournalVerified (ts : List Node) :=
  ∃ m j, journalPlan ts = .ok (m,j) ∧ ∀ h ∈ histories m,
    ∃ b, Journal.replay m j h = .ok b ∧ Journal.Consistent m j b

theorem journal_sound {ts} (ok : journalCheck ts) : JournalVerified ts := by
  unfold journalCheck at ok
  split at ok
  · contradiction
  next m j plan =>
    refine ⟨m,j,plan,?_⟩
    intro h hh
    have done := List.all_eq_true.mp ok h hh
    cases run : Journal.replay m j h with
    | error => simp [run,Except.toOption] at done
    | ok b => exact ⟨b,rfl,Journal.replay_sound run⟩

def inputDeclarations (texts : List String) : Check (List String) := do
  let trees ← texts.mapM Parser.parse
  let lines := texts.map fun s => s.splitOn "\n"
  return ["def inputLines : List (List String) := " ++ (repr lines).pretty 10000000,
    "def parsed : List Fox.Node := " ++ (repr trees).pretty 10000000]

-- Reconstruct the obligation inputs independently of the submitted queries.
-- The bits choose the symbolic path frontier. Both polarities require proofs.
def evidenceInputs (snapshot : Snapshot) (transcript : String) : Check (List String) := do
  let m ← snapshot.compile
  let p ← plan m
  discard <| p.traces m
  let count := (generateVCs m).length + p.extra.size
  let bits := transcript.toList
  if bits.length < count then throw "incomplete local evidence"
  unless bits.all (fun c => c == '0' || c == '1') do throw "invalid transcript"
  let (pol, history) ← replayPaths m p.exchanges ((bits.drop count).map (· == '1'))
  let core := {m with annotations := []}
  let expected := generateVCs core ++ (p.extra.toList ++ History.certifiedQueries core pol history)
  return ["def typedProgram : Fox.Program := " ++ (repr core).pretty 10000000,
    "def expected : List Fox.Query := " ++ (repr expected).pretty 10000000,
    "def localExtra : List Fox.Query := " ++ (repr p.extra.toList).pretty 10000000,
    "def historyPolicy : Fox.History.Policy := " ++ (repr pol).pretty 10000000,
    "def historyRounds : Fox.History.Transcript := " ++ (repr history).pretty 10000000,
    "def extensionQueries := localExtra ++ Fox.History.certifiedQueries typedProgram historyPolicy historyRounds"]

end Fox.Source

-- A certificate is self-contained with respect to the input files. Rechecking
-- it elaborates the quoted source again, independently of the emitted rules.
open Lean Elab Command in
elab "fox_source " raw:str libs:str* " using " bits:str : command => do
  let snapshot : Fox.Snapshot := ⟨raw.getString, libs.toList.map (·.getString)⟩
  let result := do
    let cmds ← Fox.Source.declarations snapshot
    return (← Fox.Source.inputDeclarations (snapshot.source :: snapshot.libraries)) ++ cmds ++ (← Fox.Source.evidenceInputs snapshot bits.getString)
  let cmds ← match result with
    | .error msg => throwError "{msg}"
    | .ok cmds => pure cmds
  for cmd in cmds do
    match Lean.Parser.runParserCategory (← getEnv) `command cmd with
    | .error msg => throwError "{msg}"
    | .ok cmd => elabCommand cmd
