import Fox.Equivalence.Outputs
import Fox.Equivalence.Aligned

namespace Fox.Equivalence.Symbolic
open Guards
local instance : BEq Expr := instBEqOfDecidableEq

abbrev Arms := List (Expr × Answer)

def arms (r : Route) : Arms := r.rules.map fun x => (x.enabled,x.result)

def select (rules : Arms) (v : Valuation) :=
  (rules.filter fun x => (Guards.lower x.1).eval v).map Prod.snd

def atoms (rules : Arms) := rules.flatMap fun x => (Guards.lower x.1).atoms

-- Cap the product before constructing it. Thirty-two ordered thresholds
-- need only 33 rows, while eleven independent bits already need 2048.
def atomLimit := 32
def cellLimit := 1024

def keys (a b : Arms) := (atoms a ++ atoms b).eraseDups

private def retained (ks : List Expr) (domain : Test) (gs : Arithmetic.Groups) :=
  (Arithmetic.product gs).filter (Relations.possible ks domain)

structure Stats where
  booleanCells : Nat
  cells : Nat
  outputCells : Nat

-- If a source comparison moved a term across an inequality, give the
-- corresponding guard one shared atom before enumerating truth cells.
def align : Arms → Arms → Arms
  | (x,_)::xs,(y,r)::ys => (if Aligned.equal x y then x else y,r) :: align xs ys
  | _,ys => ys

theorem align_select (a b : Arms) (ρ : Assignment) :
    select (align a b) (truth ρ) = select b (truth ρ) := by
  induction a generalizing b with
  | nil => rfl
  | cons p xs ih =>
    cases b with
    | nil => rfl
    | cons q ys =>
      obtain ⟨x,o⟩ := p
      obtain ⟨y,r⟩ := q
      have h : (if Aligned.equal x y then x else y).holds ρ = y.holds ρ := by
        split
        · rename_i ok; rw [Expr.holds,Aligned.sound ok,Expr.holds]
        · rfl
      simp only [select,Guards.correct] at ih
      simp only [align,select,List.filter_cons,Guards.correct,h]
      split <;> first | exact ih ys | exact congrArg (r :: ·) (ih ys)

private def rawStats (a b : Arms) (domain : Expr) : Stats :=
  if a = b then ⟨0,0,0⟩ else
  let ks := keys a b
  let gs := Arithmetic.groups ks (lower domain)
  let n := Arithmetic.size gs
  if n > cellLimit || ks.length > atomLimit then ⟨2 ^ ks.length,n,0⟩ else
  let rows := retained ks (lower domain) gs
  ⟨2 ^ ks.length,rows.length,rows.countP fun v => decide (select a v ≠ select b v)⟩

-- Representatives determine the enabled arms. The output comparison
-- must hold for every assignment in the cell.
private def cells (a b : Arms) (domain : Expr) : Bool :=
  if a = b then true else
    let ks := keys a b
    ks.length ≤ atomLimit &&
      let gs := Arithmetic.groups ks (lower domain)
      let n := Arithmetic.size gs
      0 < n && n ≤ cellLimit &&
        let rows := retained ks (lower domain) gs
        !rows.isEmpty && rows.all fun v =>
          (select a v).isEqv (select b v) (Outputs.answer (Relations.cell ks (lower domain) v))

-- Keep the original cells when they already discharge the comparison.
-- Rewriting one side can also erase a useful bound for an output.
def compareArms (a b : Arms) (domain : Expr := .yes) : Bool :=
  if a = b then true else cells a b domain ||
    let c := align a b
    decide (c ≠ b) && cells a c domain

def stats (a b : Arms) (domain : Expr := .yes) :=
  let c := align a b
  rawStats a (if c = b || cells a b domain then b else c) domain

def counts (a b : Arms) (domain : Expr := .yes) : Nat × Nat :=
  let s := stats a b domain
  (s.booleanCells,s.cells)

theorem congruent (xs : Arms) {u v : Valuation}
    (same : ∀ a ∈ atoms xs, u a = v a) : select xs u = select xs v := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [atoms,List.flatMap_cons] at same
    have test := (Guards.lower x.1).agree (u := u) (v := v)
      (fun a h => same a (List.mem_append_left _ h))
    have tail := ih (fun a h => same a (List.mem_append_right _ h))
    simp only [select,List.filter_cons,test]
    split <;> first | exact tail | exact congrArg (x.2 :: ·) tail

private theorem selectedCells {a b : Arms} {domain : Expr} (ok : cells a b domain)
    (ρ : Assignment) (valid : domain.holds ρ) :
    (select a (truth ρ)).map (evaluateAnswer ρ) =
      (select b (truth ρ)).map (evaluateAnswer ρ) := by
  unfold cells at ok
  split at ok
  · subst b; rfl
  have dom : (lower domain).eval (truth ρ) := by rw [Guards.correct]; exact valid
  obtain ⟨v,hv,agree⟩ := Arithmetic.covers (keys a b) (lower domain) ρ dom
  simp only [Bool.and_eq_true] at ok
  have both := Outputs.sound (Relations.holds_cell dom agree) (List.all_eq_true.mp ok.2.2.2 v
    (List.mem_filter.mpr ⟨hv,Relations.possible_of dom agree⟩))
  simp only [keys,List.mem_eraseDups,List.mem_append] at agree
  rw [congruent a (fun x h => agree x (Or.inl h)),
      congruent b (fun x h => agree x (Or.inr h))] at both
  exact both

theorem selected {a b : Arms} {domain : Expr} (ok : compareArms a b domain)
    (ρ : Assignment) (valid : domain.holds ρ) :
    (select a (truth ρ)).map (evaluateAnswer ρ) =
      (select b (truth ρ)).map (evaluateAnswer ρ) := by
  unfold compareArms at ok
  split at ok
  · subst b; rfl
  rcases Bool.or_eq_true_iff.mp ok with raw | normalized
  · exact selectedCells raw ρ valid
  · simpa only [align_select] using selectedCells (Bool.and_eq_true_iff.mp normalized).2 ρ valid

private theorem selected_rules (r : Route) (ρ : Assignment) :
    select (arms r) (truth ρ) =
      (r.rules.filter fun x => x.enabled.holds ρ).map Rule.result := by
  unfold select arms
  generalize r.rules = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [Guards.correct] at ih
    simp only [List.map_cons,List.filter_cons,Guards.correct]
    split <;> first | exact ih | exact congrArg (x.result :: ·) ih

def compatible (a b : Route) : Bool :=
  decide (a.state = b.state ∧ a.event = b.event ∧ a.domain = b.domain ∧ a.reversible = b.reversible) &&
    compareArms (arms a) (arms b) a.domain

def paired : List Route → List Route → Bool
  | [],[] => true
  | a::xs,b::ys => compatible a b && paired xs ys
  | _,_ => false

def check (a b : Program) : Bool :=
  decide (a.timers = b.timers ∧ a.runtime.canUndo = b.runtime.canUndo) && paired a.routes b.routes

private def lookup (xs : List Route) (s e : String) :=
  xs.find? fun r => r.state == s && r.event == e

private theorem matching {xs ys} (ok : paired xs ys) (s e : String) :
    (lookup xs s e = none ∧ lookup ys s e = none) ∨
    ∃ a b, lookup xs s e = some a ∧ lookup ys s e = some b ∧ compatible a b := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [paired,lookup]
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons b ys =>
      obtain ⟨both,rest⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨st,ev,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp both).1
      simp only [lookup,List.find?_cons,st,ev]
      split
      · exact Or.inr ⟨a,b,rfl,rfl,both⟩
      · exact ih rest

-- Linked participants propagate diagnostic errors and track undo through
-- the flow's edit ports. They need the full decision, not just its Option.
private def checkedAnswer (title : String) (ρ : Assignment) (xs : List Rule) : Check Answer := do
  let [arm] := xs | throw s!"no unique answer {title}"
  return evaluateAnswer ρ arm.result

private theorem sameChecked {xs ys : List Rule} (title : String) (ρ : Assignment)
    (h : (xs.map Rule.result).map (evaluateAnswer ρ) = (ys.map Rule.result).map (evaluateAnswer ρ)) :
    checkedAnswer title ρ xs = checkedAnswer title ρ ys := by
  let f := fun vs : List Answer => match vs with
    | [a] => Except.ok a
    | _ => Except.error s!"no unique answer {title}"
  have eq (rs : List Rule) : checkedAnswer title ρ rs =
      f ((rs.map Rule.result).map (evaluateAnswer ρ)) := by
    match rs with
    | [] | [_] | _::_::_ => rfl
  rw [eq,eq,h]

theorem decisions {a b : Program} (ok : paired a.routes b.routes) (s e : Record) :
    decideStep a s e = decideStep b s e := by
  rcases matching ok s.tag e.tag with ⟨x,y⟩ | ⟨p,q,x,y,h⟩
  · unfold lookup at x y
    simp only [decideStep,Program.route,x,y]
  obtain ⟨st,ev,dom,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  have title : p.title = q.title := by simp [Route.title,st,ev]
  unfold lookup at x y
  simp only [decideStep,Program.route,x,y,Bind.bind,Except.bind,Pure.pure,Except.pure,← dom,title]
  split
  · rename_i valid
    have equal := selected (Bool.and_eq_true_iff.mp h).2 _ valid
    rw [selected_rules,selected_rules] at equal
    exact sameChecked _ _ equal
  · rfl

theorem undoFlag {a b : Program} (ok : paired a.routes b.routes) (s e : String) :
    (a.route s e).toOption.any (·.reversible) = (b.route s e).toOption.any (·.reversible) := by
  rcases matching ok s e with ⟨x,y⟩ | ⟨p,q,x,y,h⟩
  · unfold lookup at x y
    simp only [Program.route,x,y]
  unfold lookup at x y
  simp only [Program.route,x,y]
  exact (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1).2.2.2

theorem paired_self (rs : List Route) : paired rs rs := by
  induction rs <;> simp_all [paired,compatible,compareArms]

theorem sound {a b : Program} (ok : check a b) : a.runtime = b.runtime := by
  obtain ⟨data,rs⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨clocks,undo⟩ := of_decide_eq_true data
  have act : a.runtime.run = b.runtime.run := by
    funext s e
    exact congrArg Except.toOption (decisions rs s e)
  have rev : a.runtime.reversible = b.runtime.reversible := by
    funext s e
    have eq (m : Program) : m.runtime.reversible s e =
        (m.route s.tag e.tag).toOption.any (·.reversible) := by
      simp only [Program.runtime]
      cases (m.route s.tag e.tag).toOption <;> rfl
    rw [eq,eq,undoFlag rs]
  have de : a.runtime.delay = b.runtime.delay := by simp [Program.runtime,clocks]
  have eq {p q : Runtime.Machine Record Record Record} (run : p.run = q.run) (rev : p.reversible = q.reversible)
      (undo : p.canUndo = q.canUndo) (delay : p.delay = q.delay)
      (stage : p.sameStage = q.sameStage) (internal : p.internal = q.internal)
      (expiry : p.expiry = q.expiry) : p = q := by
    cases p; cases q
    simp_all only [and_self]
  exact eq act rev undo de rfl rfl rfl

theorem prepared {a b : Program} (ok : check a b) : Prepared.machine a = Prepared.machine b := by
  rw [Prepared.correct,Prepared.correct,sound ok]

end Fox.Equivalence.Symbolic
