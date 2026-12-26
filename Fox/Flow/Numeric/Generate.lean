import Fox.Flow.Numeric.Search

/- Search proposes the graph. The emitted certificate independently
   checks the permitted attempts, branch selection, resulting populations
   and witnesses for all edges against the source-bound host. -/
namespace Fox.Flow.Numeric

private def term [Repr α] (v : α) := (repr v).pretty 10000000

private def conditions (xs : List String) := String.intercalate " ∨ " xs

private def choose (i count : Nat) (v : String) : String := Id.run do
  let mut out := if i+1 == count then v else "Or.inl (" ++ v ++ ")"
  for _ in [:i] do out := "Or.inr (" ++ out ++ ")"
  return out

private def Interval.predicate (b : Interval) (v : String) :=
  s!"({b.lo} ≤ {v} ∧ {v} ≤ {b.hi})"

private def Cell.predicate (c : Cell) :=
  let test := match c.test with
    | .any => ""
    | .same => " ∧ x = y"
    | .different => " ∧ x ≠ y"
  "(" ++ c.range.predicate "y" ++ test ++ ")"

private def Shape.args (s : Shape) (key : Int) (v : String) :=
  let xs := s.fields.map fun (name,d) =>
    let value := if d == .key then s!"({key})" else s!"(Int.ofNat {v})"
    s!"({reprStr name},Fox.Expr.num {value})"
  "[" ++ String.intercalate "," xs ++ "]"

private def Shape.record (s : Shape) (key : Int) (v : String) :=
  s!"(Fox.Record.mk {reprStr s.tag} {s.args key v})"

private def Cell.output (c : Cell) (v := "y") :=
  match c.value with
  | .saved => "x"
  | .incoming => v
  | .literal k => toString k

private def Cell.witness (c : Cell) :=
  match c.test with
  | .same => "x"
  | .different => s!"(if x = {c.range.lo} then {c.range.hi} else {c.range.lo})"
  | .any => toString c.range.lo

private def byArithmetic := "by first | omega | (split <;> omega)"

private def arithmetic :=
  "simp [Fox.Expr.holds,Fox.Expr.val,Fox.Record.assignment,List.lookup] <;> first | omega | grind"

-- Each lemma works for all saved and incoming values in a cell. It
-- reduces the original route, including the check for a unique answer.
private def decision (m : Model) (n : Node) (i : Nat) (e : Input) (c : Cell)
    (id event : String) : String := Id.run do
  let dest := match c.dest with
    | none => "none"
    | some j => s!"(some (pop{j} {c.output}))"
  let mut s := s!"theorem {id} (x y : Nat) (hx : {n.range.predicate "x"}) (hy : {c.predicate}) :
    run boundModel (pop{i} x) ({event} x y) = .ok {dest} := by\n"
  let some selected := c.selected | return s ++ "  numeric_rfl\n"
  let r := (m.roles.head!.2.program.route n.shape.tag e.shape.tag).toOption.get!
  let rule := r.rules[selected]!
  let prior := n.shape.record (-1) "x"
  let input := e.shape.record e.key "y"
  let env := s!"({prior}.assignment \"state\" ++ {input}.assignment \"event\")"
  s := s ++ s!"  let rt := (boundModel.roles.head!.2.program.route {reprStr r.state} {reprStr r.event}).toOption.get!
  have sel : decideStep boundModel.roles.head!.2.program {prior} {input} =
      .ok (evaluateAnswer {env} ({term rule.result} : Answer)) := by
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
  s := s ++ "      simp only [" ++ String.intercalate "," hs ++ ",Bool.false_eq_true,if_false,if_true]\n"
  s := s ++ s!"  have turn := Numeric.plain (s := ({event} x y).sampled.head!.2)
    (r := boundModel.roles.head!.2) (e := {input}) rfl rfl sel
  rw [run_open (m := boundModel) (a := {event} x y) (by rfl) (by rfl) turn]
  numeric_rfl\n"
  return s

private def rowProof (m : Model) (i : Nat) (n : Node) (row : RowData) (name : String) : String := Id.run do
  let mut s := ""
  let mut groupProps := #[]
  let mut equalities := #[]
  let mut cover := ""
  let mut lifts : Array (Nat × String) := #[]
  let hx := n.range.predicate "x"
  for (e,cells) in row.groups, j in [:row.groups.length] do
    let event := s!"input{i}_{j}"
    s := s ++ s!"def {event} (x y : Nat) : Host.Attempt :=
  ⟨0,Host.advance boundModel (pop{i} x)[0]! {e.delay},({reprStr name},{e.shape.record e.key "y"})⟩\n"
    let range := match e.shape.fields.find? (·.2 != .key) with
      | some (_,.number lo hi) => Interval.mk lo hi
      | _ => {}
    equalities := equalities.push s!"a = {event} x y"
    groupProps := groupProps.push (if e.shape.scalar then
      s!"(∃ y : Nat, {range.predicate "y"} ∧ a = {event} x y)" else s!"a = {event} x 0")
    cover := cover ++ (if e.shape.scalar then "    · obtain ⟨y,hy,rfl⟩ := h\n"
      else "    · subst a\n      let y : Nat := 0\n")
    cover := cover ++ s!"      have casesY : {conditions (cells.map Cell.predicate)} := by omega\n"
    if cells.length > 1 then
      cover := cover ++ "      rcases casesY with " ++ String.intercalate " | " (cells.map fun _ => "hcell") ++ "\n"
    else cover := cover ++ "      have hcell := casesY\n"
    for c in cells, k in [:cells.length] do
      let id := s!"step{i}_{j}_{k}"
      s := s ++ decision m n i e c id event
      cover := cover ++ s!"      · rw [{id} x y hx hcell]\n"
      if let some dest := c.dest then
        cover := cover ++ s!"        exact .inr ⟨{dest},by decide,_,Rel.n{dest} {c.output} (by omega),rfl⟩\n"
        if !lifts.any (·.1 == dest) then
          let y := c.witness
          let v := if e.shape.scalar then s!"⟨{y},{byArithmetic},rfl⟩" else "rfl"
          let allow := choose j row.groups.length v
          lifts := lifts.push (dest,s!"    · refine ⟨{event} x {y},?_,_,Rel.n{dest} {c.output y} ({byArithmetic}),{id} x {y} hx ({byArithmetic})⟩
      rw [permitted{i}]
      exact {allow}\n")
      else cover := cover ++ "        exact .inl rfl\n"
  let groups := row.groups.map fun _ => "h"
  -- choices nests disjunctions by offset, port and then key. Flatten
  -- only after checking that exact tree against the host.
  let mut nested := #[]
  for d in (row.groups.map (·.1.delay)).eraseDups do
    let mut ports := #[]
    for tag in (row.groups.map (·.1.shape.tag)).eraseDups do
      let entries := (row.groups.zip groupProps.toList).filterMap fun ((e,_),prop) =>
        if e.delay == d && e.shape.tag == tag then some prop else none
      if !entries.isEmpty then
        let e := (row.groups.find? fun (e,_) => e.shape.tag == tag).get!.1
        if entries.length > 1 && e.shape.fields.head!.2 != .key then
          let .number lo hi := e.shape.fields.head!.2 | unreachable!
          let body := (row.groups.zip equalities.toList).filterMap fun ((e,_),eq) =>
            if e.delay == d && e.shape.tag == tag then some eq else none
          ports := ports.push s!"(∃ y : Nat, ({lo} ≤ y ∧ y ≤ {hi}) ∧ ({conditions body}))"
        else ports := ports.push ("(" ++ conditions entries ++ ")")
    nested := nested.push ("(" ++ conditions ports.toList ++ ")")
  s := s ++ s!"theorem permitted{i} (x : Nat) (a : Host.Attempt) :
    Host.Permitted boundModel (pop{i} x) a ↔ {conditions groupProps.toList} := by
  apply Iff.trans (choices_iff (m := boundModel) (c := (pop{i} x)[0]!) (a := a)
    (by numeric_rfl) rfl).symm
  refine Iff.trans (b := {conditions nested.toList}) (iff_of_eq ?_) ?_
  · numeric_rfl
  · first | rfl | simp only [or_assoc,and_or_left,exists_or]

theorem row{i} (x : Nat) (hx : {hx}) : Row boundModel Rel (pop{i} x) {term row.edges} := by
  constructor
  · intro a h
    rw [permitted{i}] at h
    rcases h with {String.intercalate " | " groups}
{cover}  · intro j hj\n"
  if row.edges.isEmpty then s := s ++ "    contradiction\n"
  else
    s := s ++ "    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj\n    rcases hj with " ++
      String.intercalate " | " (row.edges.map fun _ => "rfl") ++ "\n"
    for dest in row.edges do s := s ++ (lifts.find? (·.1 == dest)).get!.2
  return s

def Plan.evidence (plan : Plan) (m : Model) : String := Id.run do
  let mut s := "open Fox Fox.Flow Fox.Flow.Numeric\nnamespace NumericGraph\nset_option linter.unusedVariables false\nset_option linter.unusedSimpArgs false\n"
  let mut rel := "inductive Rel : Nat → Population → Prop where\n"
  let mut views := ""
  let mut cases := ""
  for n in plan.nodes, i in [:plan.nodes.size] do
    s := s ++ s!"def pop{i} (x : Nat) : Population := #[[({reprStr plan.name},Slot.mk {n.shape.record (-1) "x"} 0 [] [])]]\n"
    rel := rel ++ s!"  | n{i} (x : Nat) (hx : {n.range.predicate "x"}) : Rel {i} (pop{i} x)\n"
    let fs := n.sample[0]!.head!.2.state.fields
    views := views ++ s!"    | n{i} x _ => exact ⟨by decide,sameView boundModel {reprStr plan.name} {reprStr n.shape.tag} {term fs} {n.shape.args (-1) "x"}⟩\n"
    cases := cases ++ s!"    | n{i} x hx => exact row{i} x hx\n"
  s := s ++ rel
  for n in plan.nodes, r in plan.rows, i in [:plan.nodes.size] do
    s := s ++ rowProof m i n r plan.name
  return s ++ "theorem certified : Numeric.Certificate boundModel indexed.head!.2.1 indexed.head!.2.2 Rel := by
  constructor
  · exact Rel.n0 0 (by decide)
  · intro i p h
    cases h with
" ++ views ++ "  · intro i p h
    cases h with
" ++ cases ++ "end NumericGraph\n"

end Fox.Flow.Numeric
