import Fox.Flow.Builder
import Fox.Flow.Nested
import Fox.Flow.Numeric.Generate
import Fox.Flow.Runtime
import Fox.Flow.Zone.Trace
import Fox.Flow.Zone.Cutoff
import Fox.Check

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
  ensure doc (doc.has "inlet") "the flow has no open input"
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

private def explore (m : Model) (size : Nat) : SearchResult Reach := do
  if size == 0 then throw {message := "empty population"}
  populationBudget m size
  let mut nodes := #[initial m size]
  let mut paths := #["fresh"]
  let mut edges := #[]
  let mut count := 0
  while edges.size < nodes.size do
    let j := edges.size
    let (attempts,results) ← (exploreRow m nodes[j]!).mapError (·.note paths[j]!)
    count := count + attempts
    if count > 100000 then
      throw <| SearchError.exhausted s!"batch exploration budget, {count} attempts (limit 100000), {nodes.size} configurations\n  {paths[j]!}"
        {resource := .attempts, count, limit := 100000}
    let mut succ := []
    for (pop,label) in results do
      let dest := nodes.idxOf pop
      if dest == nodes.size then
        if nodes.size ≥ 2000 then
          throw <| SearchError.exhausted s!"reachable population budget, {nodes.size+1} configurations (limit 2000)\n  {paths[j]!} -> {label}"
            {resource := .configurations, count := nodes.size+1, limit := 2000}
        if (nodes.size+1) * size > 128000 then
          throw <| SearchError.exhausted s!"reachable population budget, {nodes.size+1} configurations of {size} cases exceed 128000 slots"
            {resource := .configurationSlots, count := (nodes.size+1)*size, limit := 128000}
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

-- Keep source claims intact for extraction, the running application and
-- the final theorem. Both search engines consume the same smaller queries.
def queries (m : Model) (as : Claims) := as.map (Zone.Cutoff.reduce m)

theorem queries_verified {m as} (ok : HostVerified m (queries m as)) : HostVerified m as := by
  intro n a mem
  have reduced := List.mem_map_of_mem (f := Zone.Cutoff.reduce m) mem
  exact (Zone.Cutoff.reduce_sound m n a).2.mpr (ok _ _ reduced)

theorem queries_total {m as} (ok : ∀ k ∈ sizes (queries m as), Zone.Cutoff.Safe m k) :
    ∀ n ∈ sizes as, Zone.Cutoff.Safe m n := by
  intro n hn
  by_cases empty : as = []
  · subst as
    exact ok n hn
  simp [sizes,empty] at hn
  obtain ⟨a,mem⟩ := hn
  apply (Zone.Cutoff.reduce_sound m n a).1
  apply ok
  have reduced : Zone.Cutoff.reduce m (n,a) ∈ queries m as := List.mem_map_of_mem mem
  simp only [sizes,List.isEmpty_iff,List.ne_nil_of_mem reduced,ite_false,List.mem_eraseDups]
  exact List.mem_map_of_mem reduced

theorem graph_total {m} {xs : Indexed} {as}
    (covered : xs.map Prod.fst = sizes as)
    (exact : ∀ k ns g, (k,ns,g) ∈ xs → Host.Exact m k ns g) :
    ∀ n ∈ sizes as, Zone.Cutoff.Safe m n := by
  intro n hn p hp
  rw [← covered] at hn
  obtain ⟨⟨k,ns,g⟩,mem,eq⟩ := List.mem_map.mp hn
  change k = n at eq
  subst k
  have h := exact n ns g mem
  exact h.total _ ((h.reachable _).mp hp)

abbrev Zone.Tables := List (Nat × Array Zone.Control)

theorem numeric_sound {m as ns g R}
    (covered : sizes as = [1])
    (cert : Numeric.Certificate m ns g R)
    (ok : Verified m [(1,ns,g)] as) :
    (∀ n ∈ sizes as, Zone.Cutoff.Safe m n) ∧ HostVerified m as := by
  constructor
  · intro n hn
    rw [covered,List.mem_singleton] at hn
    subst n
    exact cert.total
  · intro k a mem
    obtain ⟨_,_,hi,holds⟩ := ok k a mem
    simp only [List.mem_singleton,Prod.mk.injEq] at hi
    obtain ⟨rfl,rfl,rfl⟩ := hi
    exact (cert.bisim.transfer _ cert.initial).mp holds

def Zone.factored (m : Model) (k : Nat) := k > 1 && m.capacities.isEmpty

def Zone.width (m : Model) (k : Nat) := if Zone.factored m k then 1 else k

def Zone.widths (m : Model) (as : Claims) := ((sizes as).map (Zone.width m)).eraseDups

def Zone.answer (s : Zone.System) (k : Nat) (a : Assertion) :=
  if Zone.factored s.model k then Zone.Independent.evaluate s k a else Zone.evaluate s a

-- All assertions for one population share a control table. Collect their
-- indices together, including observations inside nested path formulas.
def Zone.pinned (as : Claims) (k : Nat) :=
  (((as.filter (·.1 == k)).flatMap fun (_,a) => Solver.observations a).flatMap Orbit.references).eraseDups

def Zone.symmetry (as : Claims) (k : Nat) : Zone.Plan :=
  if k ≤ 1 then none else
    let pins := Zone.pinned as k
    if pins.length + 1 < k then some pins else none

@[simp] theorem Zone.symmetry_one (as : Claims) : Zone.symmetry as 1 = none := rfl

theorem Zone.kept {as : Claims} {k a pins} (mem : (k,a) ∈ as) (eq : Zone.symmetry as k = some pins) :
    ∀ o ∈ Solver.observations a, ∀ i ∈ Orbit.references o, i ∈ pins := by
  simp [Zone.symmetry] at eq
  obtain ⟨_,_,rfl⟩ := eq
  intro o obs i hi
  apply List.mem_eraseDups.mpr
  exact List.mem_flatMap.mpr ⟨o,List.mem_flatMap.mpr ⟨(k,a),List.mem_filter.mpr ⟨mem,by simp⟩,obs⟩,hi⟩

def Zone.validate (m : Model) (as : Claims) (tables : Zone.Tables) :=
  tables.all fun (k,cs) => Zone.valid m cs k (Zone.symmetry as k)

def Zone.safe (m : Model) (tables : Zone.Tables) :=
  tables.all fun (k,cs) => (Zone.system m cs k).safe == some true

theorem Zone.batches_total {m as} {tables : Zone.Tables}
    (sizesChecked : tables.map Prod.fst = Zone.widths m as)
    (valid : Zone.validate m as tables) (safe : Zone.safe m tables) :
    ∀ k ∈ sizes as, ∀ p, Host.Reachable m k p → Host.Total m p := by
  simp only [Zone.validate,Zone.safe,List.all_eq_true,Prod.forall,beq_iff_eq] at valid safe
  intro k hk p hp
  have width : Zone.width m k ∈ tables.map Prod.fst := by
    rw [sizesChecked]
    exact List.mem_eraseDups.mpr (List.mem_map_of_mem hk)
  obtain ⟨⟨j,cs⟩,mem,eq⟩ := List.mem_map.mp width
  change j = Zone.width m k at eq
  subst j
  have hv := valid _ cs mem
  have hs := safe _ cs mem
  unfold Zone.width at hv hs
  by_cases active : Zone.factored m k
  · rw [ite_eq_left active,Zone.symmetry_one] at hv
    rw [ite_eq_left active] at hs
    have sep : Zone.Independent.Local m :=
      ⟨(Zone.valid_parts hv).1, (Bool.and_eq_true_iff.mp active).2⟩
    exact Zone.Independent.total sep (fun _ h => Zone.total hv hs h) hp
  · rw [ite_eq_right active] at hv hs
    cases eq : Zone.symmetry as k with
    | none => rw [eq] at hv; exact Zone.total hv hs hp
    | some pins => rw [eq] at hv; exact Zone.Orbit.total hv hs hp

def Zone.check (m : Model) (tables : Zone.Tables) (as : Claims) :=
  as.all fun (k,a) => tables.any fun (n,cs) =>
    Zone.width m k == n && Zone.answer (Zone.system m cs n) k a == some true

theorem Zone.evaluate_sound {s : Zone.System} (ok : s.Adequate) (a : Assertion)
    (yes : Zone.evaluate s a = some true) : Host.Holds s.model a (initial s.model s.count) := by
  have same := Zone.evaluate_iff (s := s) ok.sound.logic
    (fun hx => (s.contains_iff ..).trans (hx _ .initial))
    a (fun o _ v hv => ok.atom v hv o) yes
  exact same.mp rfl

theorem Zone.verified {m tables as} (valid : Zone.validate m as tables) (ok : Zone.check m tables as) :
    HostVerified m as := by
  intro k a mem
  simp only [Zone.validate,List.all_eq_true,Prod.forall] at valid
  simp only [Zone.check,List.all_eq_true,Prod.forall,List.any_eq_true,Prod.exists,
    Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨j,cs,present,eq,h⟩ := ok k a mem
  subst j
  have hv := valid _ cs present
  by_cases factored : Zone.factored m k
  · simp only [Zone.answer,Zone.width,Zone.system,factored,↓reduceIte,Zone.symmetry_one] at hv h
    have sep : Zone.Independent.Local m :=
      ⟨(Zone.valid_parts hv).1,(Bool.and_eq_true_iff.mp factored).2⟩
    have lt := of_decide_eq_true (Bool.and_eq_true_iff.mp factored).1
    exact Zone.Independent.evaluate_sound sep hv (by omega) a h
  · simp only [Zone.answer,Zone.width,Zone.system,factored,Bool.false_eq_true,ite_false] at hv h
    cases eq : Zone.symmetry as k with
    | none =>
      rw [eq] at hv
      exact Zone.evaluate_sound (Zone.adequate hv) a h
    | some pins =>
      rw [eq] at hv
      exact (Zone.Orbit.check_iff hv (Zone.kept mem eq) (b := true) h).mp rfl

structure Analysis where
  model : Model
  graphs : List Reach
  checks : Claims
  zones : Option Zone.Tables := none
  numeric : Option Numeric.Plan := none

abbrev Sources := Table (Node × List Node)

private def bindFlow (doc : Node) (sources : Sources) : Check (Model × Claims) := do
  ensure doc (doc.kind == "flow") "expected flow"
  let m ← resolve doc sources
  let checks ← (doc.all "assertion").mapM fun n => do
    let k := if n.has "cases" then (numeral (n.word 1)).get! else 1
    let p := n.one "proposition"
    return (k,← formula m k p.depth p)
  return (m,checks)

-- Use the same eligibility check in search and in the explanation of
-- an exhausted payload budget. The numeric plan can have further limits.
private def numericBlocker (m : Model) (as : Claims) : Option String := Id.run do
  if sizes as != [1] then return some "numeric partitioning requires one case after cutoff"
  if !m.edits.isEmpty then return some "numeric partitioning excludes undo and journal edits"
  if Zone.dense m then return some "numeric partitioning requires a finite clock plan without clock zones"
  unless m.accepts.any (fun ep => (Host.schema m ep).any fun (_,d) =>
      match d with | .number .. => true | _ => false) do
    return some "numeric partitioning needs a bounded numeric input"
  return none

-- Report the stop recorded by the search. Recomputing the product from
-- the initial case would miss live keys and could blame a closed port.
private def budgetIssue? (m : Model) (claims : Claims) (doc : Node) (file source : String)
    (err : SearchError) : Option Diagnostic.Issue := do
  let b ← err.budget
  let mut line := doc.line
  let mut focus := ""
  let mut fields := [("search",Lean.toJson b.search),("resource",Lean.toJson b.resource),
                     ("count",Lean.toJson b.count),("limit",Lean.toJson b.limit)]
  let mut notes := ((err.message.splitOn "\n").drop 1).map (·.trimAscii.toString)
  if let some ep := b.endpoint then
    focus := ep.1 ++ "." ++ ep.2
    fields := ("endpoint",Lean.toJson focus) :: fields
    if let some field := b.field then fields := ("field",Lean.toJson field) :: fields
    if let some inlet := (doc.all "inlet").find? fun n =>
        if n.has "endpoint" then
          let a := n.one "endpoint"
          n.has "accept" && (a.word 0,(a.one "port").text) == ep
        else !n.has "request" && (n.word 1,n.word 3) == ep then
      line := inlet.line
    unless b.factors.isEmpty do
      let factors := b.factors.map fun (name,n) => (name,Lean.toJson n)
      fields := ("factors",Lean.Json.mkObj factors) :: fields
      let terms := b.factors.map fun (name,n) => s!"{name} ({n})"
      notes := ("combinations through this field: " ++ String.intercalate " × " terms) :: notes
  else if let some width := err.width then
    fields := ("slots",Lean.toJson width) :: fields
    for n in doc.all "assertion", (k,_) in queries m claims do
      let slots := if b.search == .zones && b.resource != .predecessorSlots then Zone.width m k else k
      if slots == width then
        line := n.line
        focus := "check"
        break
  let title := (err.message.splitOn "\n").headD ""
  let headline := "inconclusive[budget]: " ++ (title.dropPrefix "inconclusive: ").toString
  return Diagnostic.render (Diagnostic.source file source) headline line focus "" notes
    [("budget",Lean.Json.mkObj fields)]

-- The fixed point solver returns none for either bound. Report both
-- limits without inferring which one it reached.
private def clockIssue (file source : String) (line slots controls : Nat)
    (phase title : String) (notes : List String) : Diagnostic.Issue :=
  let budget := Lean.Json.mkObj [("search",Lean.toJson "zones"),("resource",Lean.toJson phase),
    ("slots",Lean.toJson slots),("controls",Lean.toJson controls),
    ("roundLimit",Lean.toJson 64),("extraLimit",Lean.toJson 4096)]
  Diagnostic.render (Diagnostic.source file source) ("inconclusive[budget]: " ++ title) line "" ""
    (notes ++ ["limit of 64 rounds and 4096 additional zones or case combinations"]) [("budget",budget)]

private def discover (m : Model) (claims : Claims) (doc : Node) : SearchResult Analysis := do
  let as := queries m claims
  -- A failed batch has its own witness. Its slots need not be the
  -- named cases from the assertion that requested this population.
  let context := fun (k : Nat) (msg : String) =>
    let ns := ((claims.zip as).filterMap fun ((n,_),(j,_)) =>
      if k == j && k < n then some (toString n) else none).eraseDups
    if ns.isEmpty then msg else
      msg ++ "\n  checking " ++ String.intercalate ", " ns ++ s!" cases with {k} representative slots"
  let atWidth := fun (k : Nat) (e : SearchError) => {e with width := some k, message := context k e.message}
  match (sizes as).mapM (fun k => (explore m k).mapError (atWidth k)) with
  | .ok graphs => return ⟨m,graphs,claims,none,none⟩
  | .error err =>
    let some budget := err.budget | throw err
    let graphLimit := match budget.resource with
      | .configurations | .configurationSlots | .attempts | .rowAttempts | .candidateSlots => true
      | _ => false
    let payload := budget.resource == .payloads || budget.resource == .fieldValues
    let blocked := numericBlocker m as
    if blocked.isNone && (graphLimit || payload) then
      let plan ← (Numeric.discover m).mapError fun why =>
        if why.startsWith "inconclusive: " then err.note (why.dropPrefix "inconclusive: ").toString
        else {message := why}
      let graph : Reach := ⟨1,plan.nodes.map (·.sample),(plan.rows.map (·.edges)).toList,plan.nodes.map (·.path)⟩
      return ⟨m,[graph],claims,none,some plan⟩
    if Zone.dense m && (graphLimit || budget.resource == .horizonMs) then
      for k in sizes as do
        -- Independent products can need one predecessor per case, each
        -- containing a column for every case.
        if Zone.factored m k && k*k > 262144 then
          throw <| atWidth k <| SearchError.exhausted s!"clock zone product budget, {k} cases require {k*k} predecessor slots (limit 262144)"
            {search := .zones, resource := .predecessorSlots, count := k*k, limit := 262144}
      let tables ← (Zone.widths m as).mapM fun width => do
        let plan := Zone.symmetry as width
        let cs ← (Zone.searchControls m width plan).mapError fun e =>
          atWidth width {e with budget := e.budget.map fun b => {b with search := .zones}}
        let s := Zone.system m cs width
        let some safe := s.safe |
          throw <| atWidth width {message := s!"inconclusive: clock zone budget checking batch failures for population {width}",
                                  safetyControls := some cs.size}
        unless safe do
          let showRecord := Zone.Trace.labels m doc
          if let some (reason,path) := Zone.Trace.fault s plan showRecord then
            let msg := context width s!"{reason} in population {width}"
            throw {message := String.intercalate "\n  " (msg :: path.lines showRecord)}
          let label := if plan.isSome then " (indices in a representative ordering)" else ""
          let msg := context width s!"{s.explain} in population {width}{label}"
          throw {message := msg ++ "\n  no concrete failure trace within the diagnostic budget"}
        return (width,cs)
      return ⟨m,[],claims,some tables,none⟩
    if payload || graphLimit then
      if let some why := blocked then throw (err.note why)
    throw err

private def prepareGraphs (doc : Node) (sources : Table Snapshot) : Check (Model × Claims) := do
  let trees ← sources.mapM fun (key,s) => do return (key,← s.trees)
  bindFlow doc trees

private def graphError (doc : Node) (msg : String) : String :=
  let lines := (doc.all "inlet" ++ doc.all "assertion").map (fun n => toString n.line)
  msg ++ "\n  flow " ++ doc.word 1 ++ ", input and assertion lines " ++ String.intercalate ", " lines

def analyzeGraphs (doc : Node) (sources : Table Snapshot) : Check Analysis := do
  let (m,as) ← prepareGraphs doc sources
  (discover m as doc).mapError fun e => graphError doc e.message

structure Verification extends Analysis where
  name : String
  source : String
  participants : Table Report
  inlets : List String
  nested : Nested.Unfolded
  flows : Table (Node × String)

def populationView (pop : Population) (showRecord : Zone.Trace.Labels := fun _ => concreteRecord) :=
  String.intercalate " / " (pop.toList.zipIdx.map fun (c,i) =>
    let states := c.map fun (role,slot) =>
      let age := if slot.age == 0 then "" else s!" at {slot.age} ms"
      let undo := if slot.stack.isEmpty then "" else s!" undo [{String.intercalate ", " (slot.stack.map concreteRecord)}]"
      let credits := if slot.credits.isEmpty then "" else s!" credits {slot.credits}"
      role ++ "." ++ showRecord role slot.state ++ age ++ undo ++ credits
    s!"[{i+1}] " ++ String.intercalate ", " states)

def assertionText (n : Node) : String := Id.run do
  let assertion := (n.one "proposition").fold fun op _ children =>
    if children.isEmpty then op else String.intercalate " " children
  let assertion := assertion.replace " . " "." |>.replace "( " "(" |>.replace " )" ")"
    |>.replace " [ " "[" |>.replace " ]" "]"
  return assertion

def inletText (n : Node) : String :=
  n.word 0 ++ " " ++ String.join (n.parts.toList.tail!.map Node.text)

/-- The inputs every inner flow leaves open, with its alias and its name. -/
def Verification.openInputs (v : Verification) : List (String × String × List String) :=
  v.nested.uses.filterMap fun (name,use,brought) =>
    if use.has "tags" then none
    else some (name,(use.one "path").text,(brought.filter (·.kind == "inlet")).map inletText)

/-- All assertions actually copied under each direct alias, including
    qualified assertions from deeper children. Preserve population bounds. -/
def Verification.inheritedChecks (v : Verification) : Table (List String) :=
  v.nested.uses.filterMap fun (name,use,brought) =>
    if use.has "tags" then none else
    some (name,(brought.filter (·.kind == "assertion")).map fun n =>
      (if n.has "cases" then n.word 1 ++ " cases " else "") ++ assertionText n)

/-- The checks that stay behind in each inner flow. -/
def Verification.leftOut (v : Verification) : Table (List String) :=
  v.flows.filterMap fun (name,tree,_) =>
    let checks := (Nested.skipped tree).map fun n =>
      (if n.has "cases" then n.word 1 ++ " cases " else "") ++ assertionText n
    if checks.isEmpty then none else some (name,checks)

def cutoffSummary (a : Assertion) (n k : Nat) : String :=
  let slots := (Zone.Cutoff.indices a).zipIdx.map fun (i,j) => s!"[{j+1}] = case {i+1}"
  let count := if k == 1 then "1 slot" else s!"{k} slots"
  let mapping := if slots.isEmpty then "" else s!" ({String.intercalate ", " slots})"
  s!"{n} cases checked with {count}{mapping}"

def analyzeFile (dir : System.FilePath) (source file : String)
    (evidenceDir : Option System.FilePath := none) (sink : Diagnostic.Sink := none) : IO Verification := do
  let doc ← IO.ofExcept (Parser.parse source)
  let mut pending := doc.all "participant"
  let mut sources := []
  let mut flows := []
  while !pending.isEmpty do
    let (processes,inner) := pending.partition (·.has "tags")
    pending := []
    let names := (processes.map fun n => (n.one "path").text).filter fun name => (sources.lookup name).isNone
    sources := sources ++ (← dependencies dir names)
    let names := (inner.map fun n => (n.one "path").text).filter fun name => (flows.lookup name).isNone
    for (name,_,src) in ← dependencies dir names ["flow"] do
      let tree ← IO.ofExcept (Parser.parse src)
      flows := flows ++ [(name,tree,src)]
      pending := pending ++ tree.all "participant"
  let nested ← IO.ofExcept (Nested.unfold (flows.map fun (name,tree,_) => (name,tree)) doc)
  let doc := nested.flat
  let mut reports := []
  for (name,path,src) in sources.mergeSort (fun a b => a.1 ≤ b.1) do
    let participant := if file.isEmpty then "" else path.toString
    let r ← Diagnostic.withSource participant src (sink := sink) do
      let saved := evidenceDir.map fun d => d / (name.replace "." "_" ++ ".lean")
      analyzeSnapshot (← loadSnapshot dir src) participant saved sink
    reports := (name,r) :: reports
  let (m,as) ← IO.ofExcept (prepareGraphs doc (reports.map fun (name,r) => (name,r.snapshot)))
  let graphs ← match discover m as doc with
    | .ok g => pure g
    | .error err => do
      if !file.isEmpty then
        if let some issue := budgetIssue? m as doc file source err then Diagnostic.fail sink issue
        if let some controls := err.safetyControls then
          let parts := err.message.splitOn "\n"
          let title := ((parts.headD "").dropPrefix "inconclusive: ").toString
          Diagnostic.fail sink <| clockIssue file source doc.line (err.width.getD 1) controls "batchSafety"
            title ((parts.drop 1).map (·.trimAscii.toString))
      throw <| IO.userError (graphError doc err.message)
  let symbolic := graphs.zones.map fun tables => tables.map fun (width,cs) =>
    Zone.system graphs.model cs width
  for n in doc.all "assertion", (size,claim) in graphs.checks do
    let (k,a) := Zone.Cutoff.reduce graphs.model (size,claim)
    let mut notes := if k == size then [] else [cutoffSummary claim size k]
    if let some systems := symbolic then
      let some s := systems.find? (·.count == Zone.width graphs.model k) |
        throw <| IO.userError s!"inconclusive: missing clock controls for population {k}"
      let some result := Zone.answer s k a | do
        let title := s!"clock zone budget for {assertionText n}"
        if file.isEmpty then throw <| IO.userError s!"inconclusive: line {n.line}: {title} (64 rounds, 4096 additional zones or case combinations)"
        Diagnostic.fail sink <| clockIssue file source n.line k s.cs.size "assertion" title notes
      if result then continue
      let plan := Zone.symmetry (queries graphs.model graphs.checks) k
      let path := if k > 64 || s.cs.size > 4096 then none
        else if Zone.factored graphs.model k then
          Zone.Trace.counterexample (Zone.Trace.separate s k) a
        else Zone.Trace.counterexample (Zone.Trace.joint s plan) a
      if let some trace := path then
        let showRecord := Zone.Trace.labels graphs.model doc
        notes := notes ++ trace.lines showRecord ++ ((populationView trace.last showRecord).splitOn " / ").map ("reached: " ++ ·)
      else if let .eventually false _ := a then
        notes := notes ++ ["no reachable state satisfies this goal under the declared inputs"]
      else
        notes := notes ++ ["no single concrete path reconstructed for this assertion"]
    else
      let g := (graphs.graphs.find? (·.size == k)).get!
      let p := a.lower g.edges (observe graphs.model g.nodes.toList g.edges)
      if (CTL.eval g.edges p).contains 0 then continue
      if let .neg (.untilOp false _ (.neg cond)) := p then
        let ok := CTL.eval g.edges cond
        if let some j := (List.range g.nodes.size).find? (!ok.contains ·) then
          let steps := (g.paths[j]!.splitOn " -> ").drop 1
          notes := notes ++ steps.zipIdx.map fun (step,i) => s!"step {i+1}: {step}"
          let cases := (populationView g.nodes[j]!).splitOn " / "
          notes := notes ++ cases.map ("reached: " ++ ·)
    if file.isEmpty then
      throw <| IO.userError s!"line {n.line}: failed {size} case assertion {assertionText n}\n{String.intercalate "\n" notes}"
    if n.fold (fun _ line children => line > n.line || children.any id) then
      notes := ("assertion: " ++ assertionText n) :: notes
    let title := s!"error[flow]: assertion failed for {Diagnostic.quantity size "case"}"
    Diagnostic.fail sink (Diagnostic.render (Diagnostic.source file source) title n.line "" "" notes
      [("cases",Lean.toJson size),("assertion",Lean.toJson (assertionText n)),
       ("trace",Lean.toJson (notes.filter (·.startsWith "step ")))])
  return ⟨graphs,doc.word 1,source,reports,(doc.all "inlet").map inletText,nested,flows⟩

def analyze (dir : System.FilePath) (source : String) : IO Verification :=
  analyzeFile dir source ""

def Analysis.indexed (v : Analysis) : Indexed :=
  v.graphs.map fun g => (g.size,g.nodes.toList,g.edges)

def Analysis.data (v : Analysis) := suite v.model v.indexed (queries v.model v.checks)

def unfoldTrees (trees : List Node) : Check Nested.Unfolded := do
  let doc :: deps := trees | throw "missing flow"
  let mut flows := []
  for n in deps.filter (·.kind == "flow") do flows ← insert n flows (n.word 1) n
  Nested.unfold flows doc

def bindTrees (trees : List Node) : Check (Model × Claims) := do
  let doc ← unfoldTrees trees
  let mut units := []
  let mut libs := []
  for n in trees.filter (·.kind != "flow") do
    if n.kind == "library" then libs := n :: libs
    else
      ensure n (n.kind == "unit") "expected participant source"
      units ← insert n units (n.arg 1).text n
  bindFlow doc.flat (units.map fun (k,unit) => (k,⟨unit,libs⟩))

def modelData (m : Model) :=
  (m.roles.map (fun (k,r) => (k,Source.core r.program,r.origins,r.finish,r.journal)),
   m.links,m.accepts,m.offers,m.edits,m.avoid,m.capacities)

def reconstruct (source : String) (files : List String) : Check Analysis := do
  let doc ← Parser.parse source
  let (m,as) ← bindTrees (doc :: (← files.mapM Parser.parse))
  (discover m as doc).mapError (·.message)

def Verification.files (v : Verification) :=
  (v.flows.map (·.2.2) ++ v.participants.flatMap fun (_,r) => r.snapshot.source :: r.snapshot.libraries).eraseDups

def options := Proof.tacticOptions ++
  "set_option maxHeartbeats 4000000\nset_option maxRecDepth 32768\nset_option synthInstance.maxSize 65536"

/-- A library can supply the same elaborated flow model used by the proof. -/
def Verification.certificate (v : Verification) (application : Option (String × String) := none) : String :=
  let files := v.files
  let input := String.intercalate " " ((v.source :: files).map reprStr)
  let header := match application with
    | none => "import Fox.Flow\nimport Fox.Portable.DecisionProof\n" ++ options ++ "\nfox_flow " ++ input
    | some (name,text) => Proof.includeApplication name text ++ "\nfox_evidence " ++ input
  let common := [header,
    Embedding.witness (v.source :: files.eraseDups),
    Proof.sourceDerivation,
    "theorem flowBound : (Fox.Flow.bindTrees parsed).toOption.map (fun x => (Fox.Flow.modelData x.1,x.2)) = some (Fox.Flow.modelData boundModel,claims) := by decide +kernel",
    "def searchClaims := Fox.Flow.queries boundModel claims",
    "theorem keyCoverage : Fox.Flow.Representatives boundModel := Fox.Flow.representatives boundModel",
    "theorem payloadCoverage : Fox.Flow.Host.PayloadCoverage boundModel := Fox.Flow.Host.payloadCoverage boundModel",
    "theorem clockCoverage : Fox.Flow.ClockCoverage boundModel := Fox.Flow.clockCoverage boundModel",
    "theorem schedulerExact (c : Fox.Flow.Case) (dt : Nat) : Fox.Flow.firstDue boundModel (Fox.Flow.Host.advance boundModel c dt) = Fox.Flow.firstDue boundModel (Fox.Flow.Host.atDelay boundModel c dt) := Fox.Flow.Host.firstDue_delay boundModel c dt"]
  let lines := if v.zones.isSome then common ++ [
    "theorem populations : zoneControls.map Prod.fst = Fox.Flow.Zone.widths boundModel searchClaims := by decide +kernel",
    "theorem controlsChecked : Fox.Flow.Zone.validate boundModel searchClaims zoneControls = true := by decide +kernel",
    "theorem batchesChecked : Fox.Flow.Zone.safe boundModel zoneControls = true := by decide +kernel",
    "theorem searchTotal : ∀ k ∈ Fox.Flow.sizes searchClaims, ∀ p, Fox.Flow.Host.Reachable boundModel k p → Fox.Flow.Host.Total boundModel p := Fox.Flow.Zone.batches_total populations controlsChecked batchesChecked",
    "theorem zonesChecked : Fox.Flow.Zone.check boundModel zoneControls searchClaims = true := by decide +kernel",
    "theorem searchVerified : Fox.Flow.HostVerified boundModel searchClaims := Fox.Flow.Zone.verified controlsChecked zonesChecked"]
  else common ++ [
    s!"def evidence : List (Fox.CTL.Graph × List Fox.CTL.Formula) := {repr v.data}",
    "theorem populations : indexed.map Prod.fst = Fox.Flow.sizes searchClaims := by decide +kernel",
    "theorem translated : Fox.Flow.suite boundModel indexed searchClaims = fromText := by decide +kernel",
    "theorem sameGraphs : indexed.map (fun x => x.2.2) = fromText.map Prod.fst := rfl"] ++
    (if let some plan := v.numeric then [plan.evidence v.model] else [
    "theorem graphChecked : Fox.Flow.checkGraphs boundModel indexed = true := by decide +kernel",
    "theorem graphExact : Fox.Flow.Exact boundModel indexed := Fox.Flow.graphs_sound graphChecked",
    "theorem hostExact : ∀ k ns g, (k,ns,g) ∈ indexed → Fox.Flow.Host.Exact boundModel k ns g := fun k ns g h => Fox.Flow.Host.exact_of_graph (graphExact k ns g h)",
    "theorem searchTotal : ∀ k ∈ Fox.Flow.sizes searchClaims, Fox.Flow.Zone.Cutoff.Safe boundModel k := Fox.Flow.graph_total populations hostExact"]) ++ [
    "theorem flowCorrespondence : fromText = evidence := rfl",
    "theorem flowChecked : Fox.CTL.check fromText = true := by decide +kernel",
    "theorem flowVerified : Fox.CTL.Verified fromText := Fox.CTL.check_sound flowChecked",
    "theorem assertionsVerified : Fox.Flow.Verified boundModel indexed searchClaims := Fox.Flow.assertions_sound populations (translated.symm ▸ flowVerified)"] ++
    (if v.numeric.isSome then [
      "theorem numericVerified : (∀ k ∈ Fox.Flow.sizes searchClaims, Fox.Flow.Zone.Cutoff.Safe boundModel k) ∧ Fox.Flow.HostVerified boundModel searchClaims := Fox.Flow.numeric_sound (by decide +kernel) NumericGraph.certified assertionsVerified",
      "theorem searchTotal : ∀ k ∈ Fox.Flow.sizes searchClaims, Fox.Flow.Zone.Cutoff.Safe boundModel k := numericVerified.1",
      "theorem searchVerified : Fox.Flow.HostVerified boundModel searchClaims := numericVerified.2"]
    else [
    "theorem searchVerified : Fox.Flow.HostVerified boundModel searchClaims := Fox.Flow.host_sound hostExact assertionsVerified"])
  let lines := lines ++ [
    "theorem batchesTotal : ∀ k ∈ Fox.Flow.sizes claims, ∀ p, Fox.Flow.Host.Reachable boundModel k p → Fox.Flow.Host.Total boundModel p := Fox.Flow.queries_total searchTotal",
    "theorem hostVerified : Fox.Flow.HostVerified boundModel claims := Fox.Flow.queries_verified searchVerified"]
  let lines := if application.isSome || v.checks.isEmpty then lines else lines ++ [
    "theorem flowLoaded : (Fox.Flow.bindTrees parsed).toOption = some (boundModel,claims) := by numeric_rfl",
    "theorem executableDecisions : Fox.Portable.Implements parsed :=\n  Fox.Portable.implementsFlow (by decide +kernel) flowLoaded hostVerified",
    "theorem executablePolicy : Fox.Portable.Executable parsed :=\n  executableDecisions.executable (by decide +kernel)"]
  String.intercalate "\n\n" lines ++ "\n"

def Verification.writeParticipants (v : Verification) (dir : System.FilePath) (reviews : Bool) : IO Unit := do
  for (_,r) in v.participants do
    if reviews then r.write dir true else discard <| r.writeProof dir

def Verification.write (v : Verification) (dir : System.FilePath) (prove : Bool) (reviews := true) : IO Unit := do
  let path := dir / (v.name ++ "-Flow.lean")
  if ← path.pathExists then IO.FS.removeFile path
  if !prove then
    for (_,r) in v.participants do r.write dir false
    return
  v.writeParticipants dir reviews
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
