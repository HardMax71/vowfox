import Fox.Flow.Numeric.Search

/- Search proposes the graph. The emitted certificate independently
   checks the permitted attempts, branch selection, resulting populations
   and witnesses for all edges against the source-bound host. -/
namespace Fox.Flow.Numeric

private def term [Repr α] (v : α) := (repr v).pretty 10000000

private def conditions (xs : List String) :=
  if xs.isEmpty then "False" else String.intercalate " ∨ " xs

private def choose (i count : Nat) (v : String) : String := Id.run do
  let mut out := if i+1 == count then v else "Or.inl (" ++ v ++ ")"
  for _ in [:i] do out := "Or.inr (" ++ out ++ ")"
  return out

private def Interval.predicate (b : Interval) (v : String) :=
  s!"({b.lo} ≤ {v} ∧ {v} ≤ {b.hi})"

private def Cell.predicate (x : String) (c : Cell) :=
  let test := match c.test with
    | .any => ""
    | .same => s!" ∧ {x} = y"
    | .different => s!" ∧ {x} ≠ y"
  "(" ++ c.range.predicate "y" ++ test ++ ")"

private def Shape.args (s : Shape) (key : Int) (v : String) :=
  let xs := s.fields.map fun (name,d) =>
    let value := if d == .key then s!"({key})" else s!"(Int.ofNat {v})"
    s!"({reprStr name},Fox.Expr.num {value})"
  "[" ++ String.intercalate "," xs ++ "]"

private def Shape.record (s : Shape) (key : Int) (v : String) :=
  s!"(Fox.Record.mk {reprStr s.tag} {s.args key v})"

private def Cell.output (c : Cell) (x v : String) :=
  match c.value with
  | .saved => x
  | .incoming => v
  | .literal k => toString k

private def Cell.witness (c : Cell) (x : String) :=
  match c.test with
  | .same => x
  | .different => s!"(if {x} = {c.range.lo} then {c.range.hi} else {c.range.lo})"
  | .any => toString c.range.lo

private def byArithmetic := "by first | omega | (split <;> omega)"

private def arithmetic :=
  "simp [Fox.Expr.holds,Fox.Expr.val,Fox.Record.assignment,List.lookup] <;> first | omega | grind"

-- Each lemma works for all saved and incoming values in a cell. It
-- reduces the original route, including the check for a unique answer.
private def decision (m : Model) (part : Component) (e : Input) (c : Cell)
    (selected : Nat) (id : String) : String := Id.run do
  let r := (m.roles[e.role]!.2.program.route part.shape.tag e.shape.tag).toOption.get!
  let rule := r.rules[selected]!
  let prior := part.shape.record part.key "x"
  let input := e.shape.record e.key "y"
  let role := s!"(boundModel.roles[{e.role}]!.2)"
  let env := s!"({prior}.assignment \"state\" ++ {input}.assignment \"event\")"
  let mut s := s!"theorem {id} (x y : Nat) (hx : {part.range.predicate "x"}) (hy : {c.predicate "x"}) :
    decideStep {role}.program {prior} {input} =
      .ok (evaluateAnswer {env} ({term rule.result} : Answer)) := by
    let rt := ({role}.program.route {reprStr r.state} {reprStr r.event}).toOption.get!
    refine Numeric.selected (r := rt) (b := ({term rule} : Rule)) rfl ?_ ?_
    · change ({term r.domain} : Fox.Expr).holds {env} = true
      {arithmetic}
    · change ({term r.rules} : List Rule).filter _ = _
      simp only [List.filter_cons,List.filter_nil]\n"
  for b in r.rules, j in [:r.rules.length] do
    let flag := if selected == j then "true" else "false"
    s := s ++ s!"      have h{j} : ({term b.enabled} : Fox.Expr).holds {env} = {flag} := by
        {arithmetic}\n"
  let hs := (List.range r.rules.length).map fun j => s!"h{j}"
  s := s ++ "      simp only [" ++ String.intercalate "," hs ++ ",Bool.false_eq_true,ite_false,ite_true]\n"
  return s

-- The saved amounts are independent universally quantified naturals.
-- Each turn reads one component. The host still checks the entire batch.
private def vars (n : Node) := (List.range n.parts.size).map fun i => s!"x{i}"

private def bounds (n : Node) := (n.parts.toList.zipIdx.map fun (p,i) =>
  s!"(h{i} : {p.range.predicate s!"x{i}"})")

private def arguments (n : Node) (e : Input) (c : Cell) (v : String) :=
  String.intercalate " " ((vars n).set e.role (c.output s!"x{e.role}" v))

-- Keep the disjunction in the same order as choices. A numeric field
-- before a key binds the number outside the key alternatives.
private def alternatives (row : RowData) (props eqs : List String) : String := Id.run do
  let mut nested := #[]
  for d in (row.groups.map (·.1.delay)).eraseDups do
    let mut ports := #[]
    let inputs := (row.groups.map Prod.fst).filter (·.delay == d)
    for (role,tag) in (inputs.map fun e => (e.role,e.shape.tag)).eraseDups do
      let matchesPort := fun e : Input => e.delay == d && e.role == role && e.shape.tag == tag
      let entries := fun xs : List String => (row.groups.zip xs).filterMap fun ((e,_),prop) =>
        if matchesPort e then some prop else none
      let e := (inputs.find? matchesPort).get!
      let group := entries props
      if group.length > 1 && e.shape.fields.head!.2 != .key then
        let .number lo hi := e.shape.fields.head!.2 | unreachable!
        ports := ports.push s!"(∃ y : Nat, ({lo} ≤ y ∧ y ≤ {hi}) ∧ ({conditions (entries eqs)}))"
      else ports := ports.push ("(" ++ conditions group ++ ")")
    nested := nested.push ("(" ++ conditions ports.toList ++ ")")
  return conditions nested.toList

-- Reuse each guard proof across rows with the same local state, input
-- and interval. A mistake in the cache still has to typecheck in Lean.
private abbrev Cache := Std.HashMap String String

private def rowProof (m : Model) (i : Nat) (n : Node) (row : RowData) (known : Cache) :
    String × Cache := Id.run do
  let mut cache := known
  let mut s := ""
  let mut groupProps := #[]
  let mut equalities := #[]
  let mut cover := ""
  let mut lifts : Array (Nat × String) := #[]
  let xs := String.intercalate " " (vars n)
  let binders := s!"({xs} : Nat)"
  let hx := String.intercalate " " (bounds n)
  let hs := String.intercalate " " ((List.range n.parts.size).map fun k => s!"h{k}")
  let args := fun arg => String.intercalate " " (List.replicate n.parts.size arg)
  for (e,cells) in row.groups, j in [:row.groups.length] do
    let part := n.parts[e.role]!
    let x := s!"x{e.role}"
    let event := s!"input{i}_{j}"
    s := s ++ s!"def {event} {binders} (y : Nat) : Host.Attempt :=
  ⟨0,Host.advance boundModel (pop{i} {xs})[0]! {e.delay},({reprStr part.name},{e.shape.record e.key "y"})⟩\n"
    let range := match e.shape.fields.find? (·.2 != .key) with
      | some (_,.number lo hi) => Interval.mk lo hi
      | _ => {}
    equalities := equalities.push s!"a = {event} {xs} y"
    groupProps := groupProps.push (if e.shape.scalar then
      s!"(∃ y : Nat, {range.predicate "y"} ∧ a = {event} {xs} y)" else s!"a = {event} {xs} 0")
    cover := cover ++ (if e.shape.scalar then "    · obtain ⟨y,hy,rfl⟩ := h\n"
      else "    · subst a\n      let y : Nat := 0\n")
    cover := cover ++ s!"      have casesY : {conditions (cells.map (Cell.predicate x))} := by omega\n"
    if cells.length > 1 then
      cover := cover ++ "      rcases casesY with " ++ String.intercalate " | " (cells.map fun _ => "hcell") ++ "\n"
    else cover := cover ++ "      have hcell := casesY\n"
    for c in cells, k in [:cells.length] do
      let id := s!"step{i}_{j}_{k}"
      let target := match c.dest with
        | none => "none"
        | some dest => s!"(some (pop{dest} {arguments n e c "y"}))"
      let selected := c.selected
      let key := term (e.role,part.shape.tag,part.key,part.range.lo,part.range.hi,
        e.shape.tag,e.key,c.predicate "x",selected)
      let lemmaName := cache.getD key s!"localDecision{cache.size}"
      if !cache.contains key then
        s := s ++ decision m part e c selected lemmaName
        cache := cache.insert key lemmaName
      let proof := s!"  have turn := Numeric.plain (s := ({event} {xs} y).sampled[{e.role}]!.2)
    (r := boundModel.roles[{e.role}]!.2) (e := {e.shape.record e.key "y"}) rfl rfl
    ({lemmaName} {x} y h{e.role} hy)
  rw [run_open (m := boundModel) (a := {event} {xs} y) (by rfl) (by rfl) turn]\n"
      s := s ++ s!"theorem {id} {binders} (y : Nat) {hx} (hy : {c.predicate x}) :
    run boundModel (pop{i} {xs}) ({event} {xs} y) = .ok {target} := by
{proof}  numeric_rfl\n"
      cover := cover ++ s!"      · rw [{id} {xs} y {hs} hcell]\n"
      if let some dest := c.dest then
        cover := cover ++ s!"        exact .inr ⟨{dest},by decide,_,Rel.n{dest} {arguments n e c "y"} {args "(by omega)"},rfl⟩\n"
        if !lifts.any (·.1 == dest) then
          let y := c.witness x
          let v := if e.shape.scalar then s!"⟨{y},{byArithmetic},rfl⟩" else "rfl"
          let allow := choose j row.groups.length v
          lifts := lifts.push (dest,s!"    · refine ⟨{event} {xs} {y},?_,_,Rel.n{dest} {arguments n e c y} {args ("(" ++ byArithmetic ++ ")")},{id} {xs} {y} {hs} ({byArithmetic})⟩
      apply (permitted{i} {xs} _).mpr
      exact {allow}\n")
      else cover := cover ++ "        exact .inl rfl\n"
  let split := if row.groups.isEmpty then "contradiction" else
    "rcases h with " ++ String.intercalate " | " (row.groups.map fun _ => "h")
  s := s ++ s!"theorem permitted{i} {binders} (a : Host.Attempt) :
    Active boundModel (pop{i} {xs}) a ↔ {conditions groupProps.toList} := by\n"
  if let some name := firstDue m n.sample[0]! then
    s := s ++ s!"  apply Iff.trans (forced_iff (m := boundModel) (c := (pop{i} {xs})[0]!) (a := a)
    (name := {reprStr name}) (by numeric_rfl) (by numeric_rfl))
  exact iff_of_eq (by numeric_rfl)\n"
  else
    s := s ++ s!"  apply Iff.trans (choices_iff (m := boundModel) (c := (pop{i} {xs})[0]!) (a := a)
    (by numeric_rfl) rfl).symm
  refine Iff.trans (b := {alternatives row groupProps.toList equalities.toList}) (iff_of_eq ?_) ?_
  · numeric_rfl
  · first | rfl | simp only [or_assoc,and_or_left,exists_or]\n"
  s := s ++ s!"theorem row{i} {binders} {hx} : Row boundModel Rel (pop{i} {xs}) {term row.edges} := by
  apply Row.ofActive
  · intro a h
    rw [permitted{i}] at h
    {split}
{cover}  · intro j hj\n"
  if row.edges.isEmpty then s := s ++ "    contradiction\n"
  else
    s := s ++ "    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj\n    rcases hj with " ++
      String.intercalate " | " (row.edges.map fun _ => "rfl") ++ "\n"
    for dest in row.edges do s := s ++ (lifts.find? (·.1 == dest)).get!.2
  return (s,cache)

def Plan.evidence (plan : Plan) (m : Model) : String := Id.run do
  let mut s := "open Fox Fox.Flow Fox.Flow.Numeric\nnamespace NumericGraph\nset_option linter.unusedVariables false\nset_option linter.unusedSimpArgs false\n"
  let mut rel := "inductive Rel : Nat → Population → Prop where\n"
  let mut views := ""
  let mut cases := ""
  for n in plan.nodes, i in [:plan.nodes.size] do
    let xs := String.intercalate " " (vars n)
    let hs := String.intercalate " " ((List.range n.parts.size).map fun k => s!"h{k}")
    let parts := n.parts.toList.zipIdx.map fun (p,j) =>
      s!"({reprStr p.name},Slot.mk {p.shape.record p.key s!"x{j}"} {p.age} [] [])"
    s := s ++ s!"def pop{i} ({xs} : Nat) : Population := #[[{String.intercalate "," parts}]]\n"
    rel := rel ++ s!"  | n{i} ({xs} : Nat) {String.intercalate " " (bounds n)} : Rel {i} (pop{i} {xs})\n"
    views := views ++ s!"    | n{i} {xs} {hs} => exact ⟨by decide,sameView boundModel (indexed.head!.2.1[{i}]![0]!) (pop{i} {xs})[0]! (by numeric_rfl)⟩\n"
    cases := cases ++ s!"    | n{i} {xs} {hs} => exact row{i} {xs} {hs}\n"
  s := s ++ rel
  let mut cache := {}
  for n in plan.nodes, r in plan.rows, i in [:plan.nodes.size] do
    let (code,next) := rowProof m i n r cache
    cache := next
    s := s ++ code
  let zeros := String.intercalate " " (List.replicate m.roles.length "0")
  let valid := String.intercalate " " (List.replicate m.roles.length "(by decide)")
  return s ++ "theorem certified : Numeric.Certificate boundModel indexed.head!.2.1 indexed.head!.2.2 Rel := by
  constructor
  · exact Rel.n0 " ++ zeros ++ " " ++ valid ++ "
  · intro i p h
    cases h with
" ++ views ++ "  · intro i p h
    cases h with
" ++ cases ++ "end NumericGraph\n"

end Fox.Flow.Numeric
