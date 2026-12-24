import Fox.Flow.Transfer

namespace Fox.Flow

private def participant (sources : Table (Node × List Node)) (n : Node) : Check Role := do
  let (unit,libs) ← lookup n sources (n.one "path").text
  let (resolved,origins) ← resolveTrees unit libs
  let m ← compile resolved
  let duties ← Duty.collect m
  let journal ← Journal.resolve m duties
  let tags := (n.one "tags").names
  ensure n (tags == tags.eraseDups) "duplicate finish"
  for tag in tags do
    discard <| lookup n m.states tag
    ensure n ((m.timers.lookup tag).isNone) "finish hides a timer"
    for d in duties do
      ensure n (!d.pending.contains tag && !d.cancel.any (fun c => c.into == tag && c.receipt != ""))
        "finish hides a duty"
    for x in m.annotations.filter (·.kind == "exchange") do
      ensure n (!(x.one "tags").names.contains tag) "finish hides an exchange"
    for route in m.routes.filter (·.state == tag) do
      for b in route.rules do
        if let .commit .. := b.result then throw s!"line {n.line}: finish hides a decision in {tag}"
  return ⟨m,origins,tags,journal⟩

private def portFields (m : Model) (n : Node) (outgoing : Bool) : Check Fields := do
  let r ← lookup n m.roles (n.word 0)
  let schema := if outgoing then r.program.sinks else r.program.events
  let fs ← lookup n schema (n.one "port").text
  fs.mapM fun (f,t) => do return (f,← lookup n r.origins t)

private def resolve (doc : Node) (sources : Table (Node × List Node)) : Check Model := do
  let mut m : Model := {}
  for n in doc.all "participant" do
    m := {m with roles := ← insert n m.roles (n.word 3) (← participant sources n)}
  for n in doc.all "connection" do
    let a := n.arg 1
    let b := n.arg 3
    let out ← portFields m a true
    let input ← portFields m b false
    ensure n (out.length == input.length && out.all input.contains) "incompatible link fields or nominal types"
    m := {m with links := ← insert n m.links a.text (b.word 0,(b.one "port").text)}
  for n in doc.all "constraint" do
    let mut members := []
    for p in n.all "port" do
      let role ← lookup p m.roles (p.word 0)
      let tag := p.word 2
      discard <| lookup p role.program.states tag
      if n.has "capacity" then ensure p (!role.finish.contains tag) "finish holds capacity"
      members := (p.word 0,tag) :: members
    if n.has "capacity" then
      let limit := (numeral (n.word 2)).get!
      ensure n (limit > 0) "zero capacity"
      m := {m with capacities := ← insert n m.capacities (n.word 1) (limit,members)}
    else m := {m with avoid := members :: m.avoid}
  for n in doc.all "inlet" do
    if !n.has "endpoint" && !n.has "request" then
      let role := n.word 1
      let kind := n.word 3
      let amount := if n.has "offer" then numeral (n.word 5) else none
      let r ← lookup n m.roles role
      if kind == "undo" then
        ensure n (r.program.routes.any (·.reversible)) s!"{role} has no reversible decision"
      else
        let some j := r.journal | throw s!"line {n.line}: {role} has no journal"
        if let some k := amount then
          ensure n (k > 0 && k ≤ j.high) s!"{role}.{kind} amount outside 1..{j.high}"
      m := {m with edits := ⟨role,kind,amount⟩ :: m.edits}
      continue
    let a := if n.has "accept" then n.one "endpoint" else n
    let name := if n.has "accept" then a.word 0 else n.word 1
    let r ← lookup n m.roles name
    let tag := ((if n.has "accept" then a else n.one "request").one "port").text
    discard <| lookup n r.program.events tag
    ensure n (!m.links.any (·.2 == (name,tag))) "linked input cannot be an inlet"
    if n.has "accept" then m := {m with accepts := (name,tag) :: m.accepts}
    else
      let e ← sample r.program [] r.program.events (n.one "request")
      m := {m with offers := (name,e) :: m.offers}
  return {m with offers := m.offers.eraseDups, accepts := m.accepts.eraseDups, edits := m.edits.eraseDups}

structure Reach where
  size : Nat
  nodes : Array Population
  edges : CTL.Graph
  paths : Array String
  deriving Inhabited

private def explore (m : Model) (size : Nat) : Check Reach := do
  if size == 0 then throw "empty population"
  if size > 64 then throw s!"inconclusive: population budget, {size} cases (limit 64)"
  let mut nodes := #[initial m size]
  let mut paths := #["fresh"]
  let mut edges := #[]
  let mut count := 0
  while edges.size < nodes.size do
    let j := edges.size
    let (attempts,results) ← (exploreRow m nodes[j]!).mapError fun msg => s!"{msg}\n  {paths[j]!}"
    count := count + attempts
    if count > 100000 then throw s!"inconclusive: batch exploration budget, {count} attempts (limit 100000), {nodes.size} configurations\n  {paths[j]!}"
    let mut succ := []
    for (pop,label) in results do
      let dest := nodes.idxOf pop
      if dest == nodes.size then
        if nodes.size ≥ 2000 then throw s!"inconclusive: reachable population budget, {nodes.size+1} configurations (limit 2000)\n  {paths[j]!} -> {label}"
        nodes := nodes.push pop
        paths := paths.push s!"{paths[j]!} -> {label}"
      unless succ.contains dest do succ := dest :: succ
    edges := edges.push succ
  return ⟨size,nodes,edges.toList,paths⟩

private def atom (m : Model) (size : Nat) (n : Node) : Check Assertion := do
  let indexed := n.has "["
  let k := if indexed then (numeral (n.word 2)).get! else 1
  ensure n (k > 0 && k ≤ size) "case index outside population"
  match n.word 0 with
  | "port" =>
    ensure n (indexed || size == 1) "case index required"
    let p := n.one "port"
    let r ← lookup p m.roles (p.word 0)
    discard <| lookup p r.program.states (p.word 2)
    return .atom (.state k (p.word 0) (p.word 2))
  | "deadlock" => return .atom .deadlock
  | "finished" => return .atom (.finished (if indexed then some k else none))
  | _ => throw "unknown observation"

private def formula (m : Model) (size : Nat) : Nat → Node → Check Assertion
  | 0, _ => throw "invalid assertion tree"
  | fuel+1, n => do
    let sub := formula m size fuel
    if n.kind != "primary" then
      let mut acc ← sub (n.arg 0)
      for i in [1:n.parts.size:2] do
        let rhs ← sub (n.arg (i+1))
        match n.word i with
        | "or" => acc := .join acc rhs
        | "and" => acc := .meet acc rhs
        | "implies" => acc := .implies acc rhs
        | _ => throw "unknown connective"
      return acc
    match n.word 0 with
    | "finished" | "deadlock" | "port" => atom m size n
    | "not" => return .neg (← sub (n.arg 1))
    | "(" => sub (n.arg 1)
    | op =>
      let p ← sub (n.arg 2)
      match op with
      | "EX" | "AX" => return .next (op == "AX") p
      | "EU" | "AU" => return .untilOp (op == "AU") p (← sub (n.arg 4))
      | "possible" | "EF" => return .eventually false p
      | "eventually" | "AF" => return .eventually true p
      | "always" | "AG" => return .always true p
      | "EG" => return .always false p
      | _ => throw s!"unknown temporal operator {op}"

abbrev Claims := List (Nat × Assertion)
abbrev Indexed := List (Nat × List Population × CTL.Graph)

def sizes (as : Claims) := if as.isEmpty then [1] else (as.map Prod.fst).eraseDups

def suite (m : Model) (xs : Indexed) (as : Claims) : CTL.Suite :=
  xs.map fun (k,nodes,g) =>
    (g,(as.filter (·.1 == k)).map fun a => a.2.lower g (observe m nodes g))

def Verified (m : Model) (xs : Indexed) (as : Claims) :=
  ∀ k a, (k,a) ∈ as → ∃ ns g, (k,ns,g) ∈ xs ∧ a.Holds g (observe m ns g) 0

theorem assertions_sound {m xs as}
    (covered : xs.map Prod.fst = sizes as)
    (ok : CTL.Verified (suite m xs as)) : Verified m xs as := by
  intro k a mem
  have seen : k ∈ xs.map Prod.fst := by
    rw [covered]
    have nonempty := List.ne_nil_of_mem mem
    simp [sizes,nonempty]
    exact ⟨a,mem⟩
  obtain ⟨⟨j,ns,g⟩,atSize,eq⟩ := List.mem_map.mp seen
  change j = k at eq
  subst j
  refine ⟨ns,g,atSize,?_⟩
  rw [← Assertion.lower_correct]
  exact (ok g _ (List.mem_map.mpr ⟨(k,ns,g),atSize,rfl⟩)).2.2 _
    (List.mem_map.mpr ⟨(k,a),List.mem_filter.mpr ⟨mem,by simp⟩,rfl⟩)

def HostVerified (m : Model) (as : Claims) :=
  ∀ k a, (k,a) ∈ as → Host.Holds m a (initial m k)

theorem host_sound {m xs as}
    (exact : ∀ k ns g, (k,ns,g) ∈ xs → Host.Exact m k ns g)
    (verified : Verified m xs as) : HostVerified m as := by
  intro k a mem
  obtain ⟨ns,g,hi,holds⟩ := verified k a mem
  have h := exact k ns g hi
  exact (h.transfer a h.initial).mp holds

structure Analysis where
  model : Model
  graphs : List Reach
  checks : Claims

abbrev Sources := Table (Node × List Node)

private def bindFlow (doc : Node) (sources : Sources) : Check (Model × Claims) := do
  ensure doc (doc.kind == "flow") "expected flow"
  let m ← resolve doc sources
  let checks ← (doc.all "assertion").mapM fun n => do
    let k := if n.has "cases" then (numeral (n.word 1)).get! else 1
    let p := n.one "proposition"
    return (k,← formula m k p.depth p)
  return (m,checks)

private def discover (m : Model) (as : Claims) : Check Analysis := do
  return ⟨m,← (sizes as).mapM (explore m),as⟩

def analyzeGraphs (doc : Node) (sources : Table Snapshot) : Check Analysis := do
  let trees ← sources.mapM fun (key,s) => do return (key,← s.trees)
  let (m,as) ← bindFlow doc trees
  (discover m as).mapError fun msg =>
    let lines := (doc.all "inlet" ++ doc.all "assertion").map (fun n => toString n.line)
    msg ++ "\n  flow " ++ doc.word 1 ++ ", input and assertion lines " ++ String.intercalate ", " lines

structure Verification extends Analysis where
  name : String
  source : String
  participants : Table Report
  inlets : List String

def populationView (pop : Population) :=
  String.intercalate " / " (pop.toList.zipIdx.map fun (c,i) =>
    let states := c.map fun (alias,slot) =>
      let age := if slot.age == 0 then "" else s!" at {slot.age} ms"
      let undo := if slot.stack.isEmpty then "" else s!" undo [{String.intercalate ", " (slot.stack.map concreteRecord)}]"
      let credits := if slot.credits.isEmpty then "" else s!" credits {slot.credits}"
      alias ++ "." ++ concreteRecord slot.state ++ age ++ undo ++ credits
    s!"[{i+1}] " ++ String.intercalate ", " states)

def assertionText (n : Node) : String := Id.run do
  let assertion := (n.one "proposition").fold fun op _ children =>
    if children.isEmpty then op else String.intercalate " " children
  let assertion := assertion.replace " . " "." |>.replace "( " "(" |>.replace " )" ")"
    |>.replace " [ " "[" |>.replace " ]" "]"
  return assertion

def analyzeFile (dir : System.FilePath) (source file : String) : IO Verification := do
  let doc ← IO.ofExcept (Parser.parse source)
  let names := (doc.all "participant").map fun n => (n.one "path").text
  let sources ← dependencies dir names
  let mut reports := []
  for (name,path,src) in sources do
    let participant := if file.isEmpty then "" else path.toString
    let r ← Diagnostic.withSource participant src do
      analyzeSnapshot (← loadSnapshot dir src) participant
    reports := (name,r) :: reports
  let graphs ← IO.ofExcept (analyzeGraphs doc (reports.map fun (name,r) => (name,r.snapshot)))
  for n in doc.all "assertion", (k,a) in graphs.checks do
    let g := (graphs.graphs.find? (·.size == k)).get!
    let p := a.lower g.edges (observe graphs.model g.nodes.toList g.edges)
    unless (CTL.eval g.edges p).contains 0 do
      let mut notes := []
      if let .neg (.untilOp false _ (.neg cond)) := p then
        let ok := CTL.eval g.edges cond
        if let some j := (List.range g.nodes.size).find? (!ok.contains ·) then
          let steps := (g.paths[j]!.splitOn " -> ").drop 1
          notes := steps.zipIdx.map fun (step,i) => s!"step {i+1}: {step}"
          let cases := (populationView g.nodes[j]!).splitOn " / "
          notes := notes ++ cases.map ("reached: " ++ ·)
      if file.isEmpty then
        throw <| IO.userError s!"line {n.line}: failed {g.size} case assertion {assertionText n}\n{String.intercalate "\n" notes}"
      if n.fold (fun _ line children => line > n.line || children.any id) then
        notes := ("assertion: " ++ assertionText n) :: notes
      let title := s!"error[flow]: assertion failed for {Diagnostic.quantity g.size "case"}"
      throw <| IO.userError (Diagnostic.render (Diagnostic.source file source) title n.line "" "" notes)
  let scope := (doc.all "inlet").map fun n => n.word 0 ++ " " ++ String.join (n.parts.toList.tail!.map Node.text)
  return ⟨graphs,doc.word 1,source,reports,scope⟩

def analyze (dir : System.FilePath) (source : String) : IO Verification :=
  analyzeFile dir source ""

def Analysis.indexed (v : Analysis) : Indexed :=
  v.graphs.map fun g => (g.size,g.nodes.toList,g.edges)

def Analysis.data (v : Analysis) := suite v.model v.indexed v.checks

def bindTrees (trees : List Node) : Check (Model × Claims) := do
  let doc :: deps := trees | throw "missing flow"
  let mut units := []
  let mut libs := []
  for n in deps do
    if n.kind == "library" then libs := n :: libs
    else
      ensure n (n.kind == "unit") "expected participant source"
      units ← insert n units (n.arg 1).text n
  bindFlow doc (units.map fun (k,unit) => (k,⟨unit,libs⟩))

def modelData (m : Model) :=
  (m.roles.map (fun (k,r) => (k,Source.core r.program,r.origins,r.finish,r.journal)),
   m.links,m.accepts,m.offers,m.edits,m.avoid,m.capacities)

def reconstruct (source : String) (files : List String) : Check Analysis := do
  let (m,as) ← bindTrees (← (source :: files).mapM Parser.parse)
  discover m as

def Verification.files (v : Verification) :=
  (v.participants.flatMap fun (_,r) => r.snapshot.source :: r.snapshot.libraries).eraseDups

def options := "set_option maxHeartbeats 4000000\nset_option maxRecDepth 32768\nset_option synthInstance.maxSize 65536"

/-- A library can supply the same elaborated flow model used by the proof. -/
def Verification.certificate (v : Verification) (application : Option (String × String) := none) : String :=
  let files := v.files
  let input := String.intercalate " " ((v.source :: files).map reprStr)
  let header := match application with
    | none => "import Fox.Flow\n" ++ options ++ "\nfox_flow " ++ input
    | some (name,text) => Proof.includeApplication name text
  let lines := [header,
    Embedding.witness (v.source :: files.eraseDups),
    s!"def evidence : List (Fox.CTL.Graph × List Fox.CTL.Formula) := {repr v.data}",
    Proof.sourceDerivation,
    "theorem flowBound : (Fox.Flow.bindTrees parsed).toOption.map (fun x => (Fox.Flow.modelData x.1,x.2)) = some (Fox.Flow.modelData boundModel,claims) := by decide +kernel",
    "theorem populations : indexed.map Prod.fst = Fox.Flow.sizes claims := by decide +kernel",
    "theorem translated : Fox.Flow.suite boundModel indexed claims = fromText := by decide +kernel",
    "theorem sameGraphs : indexed.map (fun x => x.2.2) = fromText.map Prod.fst := rfl",
    "theorem keyCoverage : Fox.Flow.Representatives boundModel := Fox.Flow.representatives boundModel",
    "theorem payloadCoverage : Fox.Flow.Host.PayloadCoverage boundModel := Fox.Flow.Host.payloadCoverage boundModel",
    "theorem clockCoverage : Fox.Flow.ClockCoverage boundModel := Fox.Flow.clockCoverage boundModel",
    "theorem schedulerExact (c : Fox.Flow.Case) (dt : Nat) : Fox.Flow.firstDue boundModel (Fox.Flow.Host.advance boundModel c dt) = Fox.Flow.firstDue boundModel (Fox.Flow.Host.atDelay boundModel c dt) := Fox.Flow.Host.firstDue_delay boundModel c dt",
    "theorem graphChecked : Fox.Flow.checkGraphs boundModel indexed = true := by decide +kernel",
    "theorem graphExact : Fox.Flow.Exact boundModel indexed := Fox.Flow.graphs_sound graphChecked",
    "theorem hostExact : ∀ k ns g, (k,ns,g) ∈ indexed → Fox.Flow.Host.Exact boundModel k ns g := fun k ns g h => Fox.Flow.Host.exact_of_graph (graphExact k ns g h)",
    "theorem flowCorrespondence : fromText = evidence := rfl",
    "theorem flowChecked : Fox.CTL.check fromText = true := by decide +kernel",
    "theorem flowVerified : Fox.CTL.Verified fromText := Fox.CTL.check_sound flowChecked",
    "theorem assertionsVerified : Fox.Flow.Verified boundModel indexed claims := Fox.Flow.assertions_sound populations (translated.symm ▸ flowVerified)",
    "theorem hostVerified : Fox.Flow.HostVerified boundModel claims := Fox.Flow.host_sound hostExact assertionsVerified"]
  String.intercalate "\n\n" lines ++ "\n"

def Verification.write (v : Verification) (dir : System.FilePath) (prove : Bool) : IO Unit := do
  let path := dir / (v.name ++ "-Flow.lean")
  if ← path.pathExists then IO.FS.removeFile path
  for (_,r) in v.participants do r.write dir prove
  if !prove then return
  let cert := v.certificate
  IO.FS.withTempDir fun tmp => do
    let candidate := tmp / (v.name ++ "-Flow.lean")
    IO.FS.writeFile candidate cert
    kernelCheck candidate
  IO.FS.writeFile path cert

def checkGraphs (m : Model) (xs : Indexed) :=
  xs.all fun (size,nodes,g) => Graph.check (initial m size) (successors m) nodes g

def Exact (m : Model) (xs : Indexed) :=
  ∀ size nodes g, (size,nodes,g) ∈ xs → Graph.Exact (initial m size) (successors m) nodes g

theorem graphs_sound {m xs} (h : checkGraphs m xs) : Exact m xs :=
  fun size nodes g mem => Graph.check_sound (List.all_eq_true.mp h (size,nodes,g) mem)

end Fox.Flow

open Lean Elab Command in
elab "fox_flow " raw:str files:str* : command => do
  let result := Fox.Flow.reconstruct raw.getString (files.toList.map (·.getString))
  match result with
  | .error msg => throwError "{msg}"
  | .ok v =>
    let .ok inputs := Fox.Source.inputDeclarations (raw.getString :: files.toList.map (·.getString))
      | throwError "could not reconstruct flow inputs"
    let roles := v.model.roles.map fun (a,r) =>
      (a,{r with program := {r.program with annotations := []}})
    let model := {v.model with roles}
    for cmd in inputs ++ ["def claims : Fox.Flow.Claims := " ++ (repr v.checks).pretty 10000000,
        "def fromText : Fox.CTL.Suite := " ++ (repr v.data).pretty 10000000,
        "def indexed : Fox.Flow.Indexed := " ++ (repr v.indexed).pretty 10000000,
        "def boundModel : Fox.Flow.Model := " ++ (repr model).pretty 10000000] do
      match Lean.Parser.runParserCategory (← getEnv) `command cmd with
      | .error msg => throwError "{msg}"
      | .ok cmd => elabCommand cmd
