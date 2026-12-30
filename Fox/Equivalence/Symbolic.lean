import Fox.Equivalence.Guards

namespace Fox.Equivalence.Symbolic
open Guards
local instance : BEq Expr := instBEqOfDecidableEq

abbrev Arms := List (Expr × Answer)

def arms (r : Route) : Arms := r.rules.map fun x => (x.enabled,x.result)

def select (rules : Arms) (v : Valuation) :=
  (rules.filter fun x => (Guards.lower x.1).eval v).map Prod.snd

def atoms (rules : Arms) := rules.flatMap fun x => (Guards.lower x.1).atoms

def atomLimit := 10

-- Retain the output expressions themselves. A copied quantity can vary
-- within a cell, even when the branch never changes.
def cells (a b : Arms) :=
  if a = b then 0 else 2 ^ (atoms a ++ atoms b).eraseDups.length

def compareArms (a b : Arms) : Bool :=
  if a = b then true else
    let keys := (atoms a ++ atoms b).eraseDups
    keys.length ≤ atomLimit && (valuations keys).all fun v => decide (select a v = select b v)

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

theorem selected {a b : Arms} (ok : compareArms a b) (ρ : Assignment) :
    select a (truth ρ) = select b (truth ρ) := by
  unfold compareArms at ok
  split at ok
  · subst b; rfl
  obtain ⟨v,hv,agree⟩ := covers (atoms a ++ atoms b).eraseDups (truth ρ)
  have both := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 v hv)
  simp only [List.mem_eraseDups,List.mem_append] at agree
  exact (congruent a (fun x h => agree x (Or.inl h))).symm.trans
    (both.trans (congruent b (fun x h => agree x (Or.inr h))))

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
    compareArms (arms a) (arms b)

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

private def answer (ρ : Assignment) (rules : List Rule) : Option Answer :=
  match rules with
  | [arm] => some (evaluateAnswer ρ arm.result)
  | _ => none

private theorem sameAnswer {xs ys : List Rule}
    (h : xs.map Rule.result = ys.map Rule.result) (ρ : Assignment) :
    answer ρ xs = answer ρ ys := by
  let f : List Answer → Option Answer := fun xs => match xs with
    | [a] => some (evaluateAnswer ρ a)
    | _ => none
  have eq (rs : List Rule) : answer ρ rs = f (rs.map Rule.result) := by
    match rs with
    | [] | [_] | _::_::_ => rfl
  rw [eq,eq,h]

private theorem atRoute {m : Program} {s e : Record} {r : Route}
    (h : lookup m.routes s.tag e.tag = some r) :
    m.runtime.run s e =
      let ρ := s.assignment "state" ++ e.assignment "event"
      if r.domain.holds ρ then answer ρ (r.rules.filter (·.enabled.holds ρ)) else none := by
  unfold lookup at h
  simp only [Program.runtime,decideStep,Program.route,h]
  split <;> simp_all [Bind.bind,Except.bind,Pure.pure,Except.pure] <;> try rfl
  cases r.rules.filter (·.enabled.holds (s.assignment "state" ++ e.assignment "event")) with
  | nil => rfl
  | cons _ rest => cases rest <;> rfl

theorem sound {a b : Program} (ok : check a b) : a.runtime = b.runtime := by
  obtain ⟨data,rs⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨clocks,undo⟩ := of_decide_eq_true data
  have act : a.runtime.run = b.runtime.run := by
    funext s e
    rcases matching rs s.tag e.tag with ⟨x,y⟩ | ⟨p,q,x,y,h⟩
    · unfold lookup at x y
      simp [Program.runtime,decideStep,Program.route,x,y]
    obtain ⟨_,_,dom,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
    have equal := selected (Bool.and_eq_true_iff.mp h).2
      (s.assignment "state" ++ e.assignment "event")
    rw [selected_rules,selected_rules] at equal
    rw [atRoute x,atRoute y,dom]
    dsimp only
    rw [sameAnswer equal]
  have rev : a.runtime.reversible = b.runtime.reversible := by
    funext s e
    rcases matching rs s.tag e.tag with ⟨x,y⟩ | ⟨p,q,x,y,h⟩
    · unfold lookup at x y
      simp [Program.runtime,Program.route,x,y]
    unfold lookup at x y
    have same := (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1).2.2.2
    simp only [Program.runtime,Program.route,x,y]
    exact same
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
