import Fox.Equivalence.Ordinary
import Fox.Equivalence.Symbolic
import Fox.History.Cycle.Edits

/- Two programs can disagree on a well-typed record that neither can
   reach from a proposed root. Strengthen route domains for comparison
   only. Recheck how every commit establishes the new facts, even on
   routes where the programs already agree. -/
namespace Fox.Equivalence.Invariant
open Fox.History.Cycle

def limitRoute (I : String → Expr) (r : Route) : Route :=
  -- A stage excluded by an inductive restriction has no selected arm.
  -- Keep the flag used by reversible transitions and the lookup keys.
  {r with domain := if I r.state = .no then .no else Expr.conj (I r.state) r.domain}

def limit (I : String → Expr) (m : Program) : Program :=
  {m with routes := m.routes.map (limitRoute I)}

theorem route_eq (I : String → Expr) (m : Program) (s e : String) :
    (limit I m).route s e = (m.route s e).map (limitRoute I) := by
  simp only [Program.route, limit, List.find?_map, Function.comp_def,limitRoute]
  cases m.routes.find? (fun r => r.state == s && r.event == e) <;> rfl

private theorem route_state {m : Program} {s e : String} {r : Route}
    (h : m.route s e = .ok r) : r.state = s := by
  unfold Program.route at h
  split at h
  · rename_i _ hr
    cases h
    have found := List.find?_some hr
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp found).1
  · contradiction

theorem decision_eq (I : String → Expr) (m : Program) (s e : Record)
    (ok : (I s.tag).Holds (s.assignment "state" ++ e.assignment "event")) :
    decideStep (limit I m) s e = decideStep m s e := by
  simp only [decideStep, route_eq]
  cases h : m.route s.tag e.tag with
  | error msg => rfl
  | ok r =>
    have st := route_state h
    have d : ∀ (x : Expr) (ρ : Assignment), x.holds ρ ↔ x.Holds ρ := by
      simp [Expr.holds,Expr.Holds]
    have active : I r.state ≠ .no := by
      rw [st]
      intro impossible
      rw [impossible] at ok
      exact Expr.no_fails _ ok
    have same : ((limitRoute I r).domain.holds (s.assignment "state" ++ e.assignment "event")) =
        r.domain.holds (s.assignment "state" ++ e.assignment "event") := by
      apply Bool.eq_iff_iff.mpr
      simp only [limitRoute,ite_eq_right active]
      simp only [d,Expr.conj_holds,st,ok,true_and]
    simp only [Bind.bind, Except.bind, Except.map, same]
    rfl

-- A missing field must never borrow a value from the old assignment.
def checkEq (pre : Expr) (t : Record) (eq : Expr) : Bool :=
  closed t eq && match replaceFields "state" t.fields eq with
    | .op "==" a b => Outputs.value (Arithmetic.facts (Guards.lower pre)) a b
    | _ => false

theorem checkEq_sound {pre : Expr} {t : Record} {eq : Expr} {ρ : Assignment}
    (h : checkEq pre t eq) (ok : pre.Holds ρ) (tail : Assignment) :
    eq.Holds ((t.evaluate ρ).assignment "state" ++ tail) := by
  obtain ⟨cl, h⟩ := Bool.and_eq_true_iff.mp h
  have valid : Relations.Holds ρ (Arithmetic.facts (Guards.lower pre)) := by
    apply Arithmetic.required
    rw [Guards.correct]
    exact beq_iff_eq.mpr ok
  have he : (replaceFields "state" t.fields eq).Holds ρ := by
    split at h
    · rename_i x y hx
      rw [hx]
      simp [Expr.Holds,Expr.val,Outputs.value_sound valid h]
    · contradiction
  exact (suffix_independent cl tail ρ ρ).trans ((updated_fields "state" t eq ρ).mp he)

def check (I : String → List Expr) (m : Program) : Bool :=
  (commitsOf m).all fun a =>
    decide (Expr.every (I a.src) = .no) ||
    (I a.dst).all (checkEq (Expr.conj (Expr.every (I a.src)) a.guard) a.target)

def guardI (I : String → List Expr) (m : Program) : Program := limit (Expr.every ∘ I) m

def accepts (I : String → List Expr) (t : Record) : Bool :=
  (I t.tag).all fun e => closed t e && e.holds (t.assignment "state")

def Good (I : String → List Expr) (s : Record) :=
  ∀ tail, (Expr.every (I s.tag)).Holds (s.assignment "state" ++ tail)

theorem accepts_sound {I s} (ok : accepts I s) : Good I s := by
  intro tail
  apply (Expr.every_holds ..).mpr
  intro e he
  obtain ⟨cl,h⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ he)
  have ext := suffix_independent cl tail [] []
  have eq : (s.evaluate []).assignment "state" = s.assignment "state" := by
    simp [Record.evaluate,Record.assignment,List.map_map,Function.comp_def,Expr.val]
  rw [eq,List.append_nil] at ext
  exact ext.trans (beq_iff_eq.mp h)

theorem check_sound {I m} (ok : check I m) {a : Effect} (ha : a ∈ commitsOf m)
    {ρ} (pre : (Expr.every (I a.src)).Holds ρ) (en : a.guard.Holds ρ) :
    Good I (a.target.evaluate ρ) := by
  intro tail
  apply (Expr.every_holds ..).mpr
  intro e he
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp ok _ ha) with absent | proved
  · rw [of_decide_eq_true absent] at pre
    exact (Expr.no_fails ρ pre).elim
  exact checkEq_sound (List.all_eq_true.mp proved _ he)
    ((Expr.conj_holds ..).mpr ⟨pre,en⟩) tail

-- Expose the selected source update to checks that must relate the
-- previous stage to the committed one, including an expiry step.
theorem committed {m : Program} {s e t ws} (out : decideStep m s e = .ok (.commit t ws)) :
    ∃ a ∈ commitsOf m, a.src = s.tag ∧
      a.guard.Holds (s.assignment "state" ++ e.assignment "event") ∧
      a.target.evaluate (s.assignment "state" ++ e.assignment "event") = t := by
  cases h : m.route s.tag e.tag with
  | error msg => simp [decideStep,h,Bind.bind,Except.bind] at out
  | ok r =>
    have st := route_state h
    simp only [decideStep,h,Bind.bind,Except.bind,Pure.pure,Except.pure] at out
    split at out
    · rename_i dom
      split at out
      · rename_i rule selected
        have picked := List.mem_filter.mp (selected ▸ List.mem_cons_self (a := rule) (l := []))
        cases c : rule.result with
        | reject code => simp [c,evaluateAnswer] at out
        | commit t ws =>
          simp only [c,evaluateAnswer,Except.ok.injEq,Result.commit.injEq] at out
          let a := Effect.mk r.state r.event t ws (Expr.conj r.domain rule.enabled) r.reversible
          have ha : a ∈ commitsOf m := List.mem_flatMap.mpr
            ⟨r,route_mem h,List.mem_filterMap.mpr ⟨rule,picked.1,by simp [c,a]⟩⟩
          exact ⟨a,ha,st,(Expr.conj_holds ..).mpr ⟨beq_iff_eq.mp dom,beq_iff_eq.mp picked.2⟩,out.1⟩
      · contradiction
    · contradiction

theorem stable {I m} (ok : check I m) {s e : Record} {d : Answer} (hs : Good I s)
    (out : decideStep m s e = .ok d) : Good I (d.after s) := by
  cases d with
  | reject => exact hs
  | commit t ws =>
    obtain ⟨a,ha,st,en,rfl⟩ := committed out
    exact check_sound ok ha (by rw [st]; exact hs _) en

open Fox.Runtime

-- Undo may restore any saved record.
def GoodFrame (I : String → List Expr) (s : Ordinary.State) :=
  Good I s.current ∧ ∀ t ∈ s.stack, Good I t

variable {I : String → List Expr} {m n : Program}

theorem advance (ok : check I m) (t : Turn Record Record) (ht : GoodFrame I t.frame)
    (now : Nat) (e : Record) :
    step m.runtime t now e = step (guardI I m).runtime t now e ∧
    ∀ v, step m.runtime t now e = some v → GoodFrame I v.frame := by
  have act : m.runtime.run t.frame.current e = (guardI I m).runtime.run t.frame.current e :=
    congrArg Except.toOption (decision_eq (Expr.every ∘ I) m t.frame.current e (ht.1 _)).symm
  have rev : m.runtime.reversible t.frame.current e = (guardI I m).runtime.reversible t.frame.current e := by
    simp only [Program.runtime,guardI,route_eq]
    cases m.route t.frame.current.tag e.tag <;> rfl
  constructor
  · simp only [step,act,rev]
    rfl
  · intro v hv
    simp only [step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hv
    obtain ⟨d,out,rfl⟩ := hv
    have saved : decideStep m t.frame.current e = .ok d := by
      simp only [Program.runtime] at out
      cases h : decideStep m t.frame.current e <;> simp [h,Except.toOption] at out
      rw [out]
    have hd := stable ok ht.1 saved
    cases d with
    | reject code => exact ht
    | commit r ws =>
      refine ⟨hd,?_⟩
      cases m.runtime.reversible t.frame.current e <;> simp [applyResult,ht.1]
      exact ht.2

theorem turn_eq (ok : check I m) (s : Ordinary.State) (hs : GoodFrame I s)
    (now : Nat) (e : Ordinary.Event) :
    turn m.runtime {frame := s} now e = turn (guardI I m).runtime {frame := s} now e ∧
    ∀ t, turn m.runtime {frame := s} now e = some t → GoodFrame I t.frame := by
  have expireStep :
      expire m.runtime {frame := s} now = expire (guardI I m).runtime {frame := s} now ∧
      ∀ t, expire m.runtime {frame := s} now = some t → GoodFrame I t.frame := by
    unfold expire
    have delay : (guardI I m).runtime.delay = m.runtime.delay := rfl
    rw [delay]
    split
    · exact advance ok ⟨s,0,[]⟩ hs now {tag := "after"}
    · exact ⟨rfl,fun _ h => by cases h; exact hs⟩
  simp only [turn,← expireStep.1]
  cases h : expire m.runtime {frame := s} now with
  | none => exact ⟨rfl, by intros; contradiction⟩
  | some t =>
    have ht := expireStep.2 _ h
    cases e with
    | wake => exact ⟨rfl,fun _ h => by cases h; exact ht⟩
    | event x =>
      have internal : (guardI I m).runtime.internal = m.runtime.internal := rfl
      simp only [internal,Option.bind_eq_bind,Option.bind_some,guard]
      split
      · exact advance ok t ht now x
      · exact ⟨rfl, by intros; contradiction⟩
    | undo =>
      have hundo : GoodFrame I (Fox.undo t.frame) := by
        unfold Fox.undo
        split
        · exact ht
        · rename_i u us eq
          have valid := ht.2
          rw [eq,List.forall_mem_cons] at valid
          exact valid
      refine ⟨rfl,?_⟩
      simp only [guard,Option.bind_eq_bind,Option.bind_some]
      split
      · exact fun _ h => by cases h; exact hundo
      · intros; contradiction

private theorem guardedWords (ok : check I m) {s} (hs : GoodFrame I s)
    (xs : List (Nat × Ordinary.Event)) :
    run (Ordinary.call m.runtime) s xs = run (Ordinary.call (guardI I m).runtime) s xs := by
  apply continuationOn (P := GoodFrame I) _ hs xs
  intro u hu x
  have both := turn_eq ok u hu x.1 x.2
  refine ⟨congrArg (Option.map Ordinary.observe) both.1, ?_⟩
  intro o t h
  obtain ⟨v,hv,eq⟩ := Option.map_eq_some_iff.mp h
  rw [← show v.frame = t from (Prod.mk.inj eq).2]
  exact both.2 v hv

def verify (I : String → List Expr) (m n : Program) (s : Ordinary.State) :=
  check I m && check I n && Symbolic.check (guardI I m) (guardI I n) &&
  accepts I s.current && s.stack.all (accepts I)

theorem sound {s} (ok : verify I m n s) (xs : List (Nat × Ordinary.Event)) :
    run (Ordinary.call (Prepared.machine m)) s xs = run (Ordinary.call (Prepared.machine n)) s xs := by
  simp only [verify,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨a,b⟩,equal⟩,initial⟩,stack⟩ := ok
  have hs : GoodFrame I s := ⟨accepts_sound initial,fun _ h => accepts_sound (List.all_eq_true.mp stack _ h)⟩
  rw [Prepared.correct,Prepared.correct,guardedWords a hs,guardedWords b hs,Symbolic.sound equal]

theorem delay {s} (ok : verify I m n s) :
    (Prepared.machine m).delay = (Prepared.machine n).delay := by
  simp only [verify,Bool.and_eq_true] at ok
  rw [Prepared.correct,Prepared.correct]
  have eq := Symbolic.sound ok.1.1.2
  have clocks := congrArg (fun x : Ordinary.Model => x.delay) eq
  exact clocks

-- Discovery is outside the proof. Start with same-type field pairs,
-- drop unestablished equalities, then recheck the survivors together.
structure Pair where
  tag : String
  left : String
  right : String

def Pair.test (p : Pair) : Expr :=
  .op "==" (.var ("state_" ++ p.left)) (.var ("state_" ++ p.right))

def claims (ps : List Pair) (tag : String) : List Expr :=
  ps.filterMap fun p => if p.tag == tag then some p.test else none

private def pairs (tag : String) : Fields → List Pair
  | [] => []
  | (x,t) :: rest =>
    (rest.filterMap fun (y,u) => if t == u then some ⟨tag,x,y⟩ else none) ++ pairs tag rest

def pairLimit := 32

private def seeds (m : Program) : List Pair := Id.run do
  let mut ps := []
  for (tag,fs) in m.states do
    ps := ps ++ (pairs tag (fs.take 8)).take (pairLimit - ps.length)
    if ps.length == pairLimit then break
  return ps

def discover (m n : Program) (s : Ordinary.State) : List Pair := Id.run do
  let mut ps := (seeds m).filter fun p =>
    accepts (claims [p]) s.current && s.stack.all (accepts (claims [p]))
  let effects := commitsOf m ++ commitsOf n
  for _ in [:ps.length] do
    let facts := claims ps
    let next := ps.filter fun p => effects.all fun a =>
      a.dst != p.tag || checkEq (Expr.conj (Expr.every (facts a.src)) a.guard) a.target p.test
    if next.length == ps.length then break
    ps := next
  return ps

def Verified (m n : Program) (s : Ordinary.State) : Prop :=
  ∃ ps, verify (claims ps) m n s = true

def prove (m n : Program) (s : Ordinary.State) :
    Option {ps : List Pair // verify (claims ps) m n s = true} := do
  let ps := discover m n s
  guard (!ps.isEmpty)
  if ok : verify (claims ps) m n s then some ⟨ps,ok⟩ else none

end Fox.Equivalence.Invariant
