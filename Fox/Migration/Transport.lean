import Fox.Migration.Coordinates
import Fox.Equivalence.Symbolic

/- Compare both programs over the same source assignment. Transport
   only the private successor. The event, ordered work and rejection
   codes are public observations. -/
namespace Fox.Migration.Transport
open Fox.Equivalence Coordinates RouteMap

private def pull (t : Record) : Answer → Answer
  | .reject c => .reject c
  | .commit s ws => .commit (put t true s) (ws.map (put t true))

private theorem pull_val {ρ tail} (h : Tail true ρ tail) (t : Record) (a : Answer) :
    evaluateAnswer ρ (pull t a) =
      evaluateAnswer ((t.evaluate ρ).assignment "state" ++ tail) a := by
  cases a <;> simp [pull,evaluateAnswer,put_val h,List.map_map,Function.comp_def]

private theorem push_val (f : Templates) (a : Answer) (ρ : Assignment) :
    evaluateAnswer ρ (Simulation.answer (convert f) a) =
      Simulation.answer (Coordinates.apply f) (evaluateAnswer ρ a) := by
  cases a <;> simp [Simulation.answer,evaluateAnswer,convert_val]

def pushRules (f : Templates) (r : Row) : Symbolic.Arms :=
  r.rules.map fun a => (a.enabled,Simulation.answer (convert f) a.result)

def pullRules (t : Record) (r : Row) : Symbolic.Arms :=
  r.rules.map fun a => (read t true a.enabled,pull t a.result)

private def results (r : Row) (ρ : Assignment) :=
  (r.rules.filter (·.enabled.holds ρ)).map (fun a => evaluateAnswer ρ a.result)

private theorem pushResults (f : Templates) (a : Row) (ρ : Assignment) :
    (Symbolic.select (pushRules f a) (Guards.truth ρ)).map (evaluateAnswer ρ) =
      (results a ρ).map (Simulation.answer (Coordinates.apply f)) := by
  simp [Symbolic.select,pushRules,List.filter_map,Function.comp_def,
    Guards.correct,List.map_map,push_val,results]

private theorem pullResults {ρ tail} (h : Tail true ρ tail) (t : Record) (b : Row) :
    (Symbolic.select (pullRules t b) (Guards.truth ρ)).map (evaluateAnswer ρ) =
      results b ((t.evaluate ρ).assignment "state" ++ tail) := by
  simp [Symbolic.select,pullRules,List.filter_map,Function.comp_def,
    Guards.correct,List.map_map,pull_val h,results,Expr.holds,read_val h]

private def unique : List Answer → Option Answer
  | [a] => some a
  | _ => none

private theorem selection (r : Row) (ρ : Assignment) :
    select ρ r = if r.domain.holds ρ then unique (results r ρ) else none := by
  unfold select results
  cases r.domain.holds ρ
  · rfl
  · simp only [ite_true]
    generalize r.rules.filter (·.enabled.holds ρ) = xs
    match xs with
    | [] | [_] | _::_::_ => rfl

-- A domain can use a field that the destination now stores in its
-- stage name. Compare membership under the persistent source guard.
private def equivalent (active x y : Expr) :=
  Aligned.equal x y || (decide (active ≠ .yes) &&
    Symbolic.compareArms [(x,.reject "")] [(y,.reject "")] active)

private theorem equivalent_sound {active x y} (ok : equivalent active x y) {ρ}
    (valid : active.Holds ρ) : x.holds ρ = y.holds ρ := by
  rcases Bool.or_eq_true_iff.mp ok with aligned | symbolic
  · exact congrArg (· == (1 : Int)) (Aligned.sound aligned ρ)
  have both := Symbolic.selected (Bool.and_eq_true_iff.mp symbolic).2 ρ (beq_iff_eq.mpr valid)
  cases l : x.holds ρ <;> cases r : y.holds ρ <;>
    simp [Symbolic.select,Guards.correct,l,r] at both ⊢

def compatibleOn (active : Expr) (f : Templates) (a b : Row) : Bool :=
  let t := f a.state
  decide (b.state = t.tag ∧ b.event = a.event ∧ b.reversible = a.reversible) &&
    privateOnly t && equivalent active a.domain (read t true b.domain) &&
    (decide (a.domain = .no) || Symbolic.compareArms (pushRules f a) (pullRules t b) (active.conj a.domain))

abbrev compatible := compatibleOn .yes

theorem rowOn {active f a b} (ok : compatibleOn active f a b) (s e : Record) (st : a.state = s.tag)
    (enabled : active.Holds (s.assignment "state" ++ e.assignment "event")) :
    select ((Coordinates.apply f s).assignment "state" ++ e.assignment "event") b =
      (select (s.assignment "state" ++ e.assignment "event") a).map
        (Simulation.answer (Coordinates.apply f)) := by
  simp only [compatibleOn,Bool.and_eq_true] at ok
  rw [selection,selection,Coordinates.apply,← st,← isolate ok.1.1.2 s e]
  have hh := equivalent_sound ok.1.2 enabled
  unfold Expr.holds at hh
  rw [read_val (events s e)] at hh
  rw [← show a.domain.holds (s.assignment "state" ++ e.assignment "event") =
      b.domain.holds (((f a.state).evaluate (s.assignment "state" ++ e.assignment "event")).assignment
        "state" ++ e.assignment "event") from hh]
  cases valid : a.domain.holds (s.assignment "state" ++ e.assignment "event") with
  | false => rfl
  | true =>
    simp only [ite_true]
    rcases Bool.or_eq_true_iff.mp ok.2 with empty | compared
    · simp [of_decide_eq_true empty, Expr.holds, Expr.no, Expr.val] at valid
    have eq := Symbolic.selected compared (s.assignment "state" ++ e.assignment "event")
      (beq_iff_eq.mpr ((Expr.conj_holds ..).mpr ⟨enabled,beq_iff_eq.mp valid⟩))
    rw [pushResults,pullResults (events s e)] at eq
    rw [← eq]
    match results a (s.assignment "state" ++ e.assignment "event") with
    | [] | [_] | _::_::_ => rfl

def paired (f : Templates) : List Row → List Row → Bool
  | [],[] => true
  | a::xs,b::ys => compatible f a b && paired f xs ys
  | _,_ => false

def tag (f : Templates) (x : String) := (f x).tag

def check (f : Templates) (m n : Program) :=
  decide (n.timers = m.timers.map (renameTimer (tag f)) ∧ n.runtime.canUndo = m.runtime.canUndo) &&
    paired f (m.routes.map project) (n.routes.map project)

private def lookup (xs : List Row) (s e : String) :=
  xs.find? fun r => r.state == s && r.event == e

variable {f : Templates} {m n : Program}

private theorem matchRows (inj : Function.Injective (tag f)) {xs ys} (ok : paired f xs ys)
    (s e : String) :
    (lookup xs s e = none ∧ lookup ys (tag f s) e = none) ∨
    ∃ a b, lookup xs s e = some a ∧ lookup ys (tag f s) e = some b ∧
      a.state = s ∧ compatible f a b := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [paired,lookup]
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons b ys =>
      obtain ⟨both,rest⟩ := Bool.and_eq_true_iff.mp ok
      have h := both
      simp only [compatible,compatibleOn,Bool.and_eq_true,decide_eq_true_eq] at h
      have st : b.state = tag f a.state := h.1.1.1.1
      simp only [lookup,List.find?_cons,st,h.1.1.1.2.1,eq_tag inj]
      split
      · rename_i hit
        exact Or.inr ⟨a,b,rfl,rfl,beq_iff_eq.mp (Bool.and_eq_true_iff.mp hit).1,both⟩
      · exact ih rest

theorem agrees (inj : Function.Injective (tag f)) (ok : check f m n) :
    Simulation.Agrees m.runtime n.runtime (Coordinates.apply f) id where
  run s e := by
    rw [execute,execute,← RouteMap.find,← RouteMap.find]
    change (lookup _ (tag f s.tag) e.tag).bind _ = ((lookup _ s.tag e.tag).bind _).map _
    rcases matchRows inj (Bool.and_eq_true_iff.mp ok).2 s.tag e.tag with ⟨x,y⟩ | ⟨a,b,x,y,st,h⟩
    · rw [x,y]; rfl
    · rw [x,y]; exact rowOn h s e st (Expr.yes_holds _)
  reversible s e := by
    rw [reverse_flag,reverse_flag,← RouteMap.find,← RouteMap.find]
    change ((lookup _ (tag f s.tag) e.tag).map Row.reversible).getD false =
      ((lookup _ s.tag e.tag).map Row.reversible).getD false
    rcases matchRows inj (Bool.and_eq_true_iff.mp ok).2 s.tag e.tag with ⟨x,y⟩ | ⟨a,b,x,y,_,h⟩
    · rw [x,y]
    · simp only [compatible,compatibleOn,Bool.and_eq_true,decide_eq_true_eq] at h
      rw [x,y]; exact h.1.1.1.2.2
  stage s t := eq_tag inj s.tag t.tag
  canUndo := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).2
  delay s := by
    change n.timers.lookup (tag f s.tag) = m.timers.lookup s.tag
    rw [(of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).1,clocks inj]
  internal _ := rfl
  expiry := rfl

end Fox.Migration.Transport
