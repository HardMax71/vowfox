import Fox.Decision.Replay

namespace Fox.History
open Expr

-- Close an expression only when no future assignment can change it.
-- This keeps a numeric counter at one node even after thousands of updates.
def ground : Expr → Bool
  | .var _ => false
  | .op _ x y => ground x && ground y
  | .choose p x y => ground p && ground x && ground y
  | _ => true

theorem ground_val {x : Expr} (h : ground x) (ρ : Assignment) : x.val ρ = x.val [] := by
  induction x with
  | var => contradiction
  | num | truth => rfl
  | choose p x y a b c =>
    simp only [ground,Bool.and_eq_true] at h
    simp only [val,a h.1.1,b h.1.2,c h.2]
  | op op x y a b =>
    simp only [ground,Bool.and_eq_true] at h
    simp only [val,a h.1,b h.2]

-- A repeated doubling of a symbolic amount needs one coefficient.
-- Keeping both copies would double the size of every later guard.
private def twice : Expr → Expr
  | .op "*" x (.num k) => .op "*" x (.num (k+k))
  | x => .op "*" x (.num 2)

private theorem twice_val (x : Expr) (ρ : Assignment) :
    (twice x).val ρ = x.val ρ + x.val ρ := by
  unfold twice
  split
  · simp [val,Int.mul_add]
  · rw [show ∀ a : Expr, (op "*" a (.num 2)).val ρ = a.val ρ * 2 from fun a => rfl]
    omega

def compact (x : Expr) :=
  if ground x then num (x.val []) else
  match x with
  | .op "+" a b => if a = b then twice a else x
  | _ => x
def test (x : Expr) := if ground x then truth (x.holds []) else x

theorem compact_val (x : Expr) (ρ : Assignment) : (compact x).val ρ = x.val ρ := by
  unfold compact
  split
  · exact (ground_val (by assumption) ρ).symm
  · split
    · split
      · subst_vars
        exact twice_val ..
      · rfl
    · rfl

theorem test_holds (x : Expr) (ρ : Assignment) : (test x).Holds ρ ↔ x.Holds ρ := by
  unfold test
  split
  · rename_i h
    simp [Holds,holds,val,ground_val h ρ]
  · rfl

-- Charge actual expression growth instead of guessing it from the source
-- or ruling out a witness because it occurs after a fixed number of steps.
def nodes : Expr → Nat
  | .op _ x y => 1 + nodes x + nodes y
  | .choose p x y => 1 + nodes p + nodes x + nodes y
  | _ => 1

structure Path where
  state : Record := {tag := "fresh"}
  condition : Expr := yes
  work : List Record := []
  tags : List String := []
  events : List String := []
  ancestors : List Record := []
  deriving Inhabited, Repr

def expressionLimit := 4096

def Path.excess (p : Path) : Option (String × Nat) := Id.run do
  let size := nodes p.condition
  if size > expressionLimit then return some ("path condition",size)
  for (field,x) in p.state.fields do
    let size := nodes x
    if size > expressionLimit then return some (p.state.tag ++ "." ++ field,size)
  return none

def Path.revisited (p : Path) :=
  p.state.fields.all (fun (_,x) => ground x) && p.ancestors.contains p.state

private def differentFields : Values → Values → Expr
  | [], [] => no
  | (a,x)::xs, (b,y)::ys =>
    if a = b then disj (.op "!=" x y) (differentFields xs ys) else yes
  | _, _ => yes

def changed (s t : Record) :=
  if s.tag = t.tag then differentFields s.fields t.fields else yes

theorem changed_iff (s t : Record) (ρ : Assignment) :
    (changed s t).Holds ρ ↔ s.evaluate ρ ≠ t.evaluate ρ := by
  obtain ⟨a,xs⟩ := s
  obtain ⟨b,ys⟩ := t
  by_cases tags : a = b
  · subst b
    simp only [changed,ite_true,Record.evaluate,ne_eq,Record.mk.injEq,true_and]
    induction xs generalizing ys with
    | nil => cases ys <;> simp [differentFields]
    | cons x xs ih =>
      obtain ⟨k,x⟩ := x
      cases ys with
      | nil => simp [differentFields]
      | cons y ys =>
        obtain ⟨l,y⟩ := y
        have neq : (op "!=" x y).Holds ρ ↔ x.val ρ ≠ y.val ρ := by simp [Holds,val]
        by_cases h : k = l <;> simp [differentFields,h,neq,ih] <;> grind
  · simp [changed,tags,Record.evaluate]

structure Log where
  state : Record := {tag := "fresh"}
  work : List Record := []
  tags : List String := []
  events : List String := []
  deriving Inhabited

def Path.read (ρ : Assignment) (p : Path) : Log :=
  ⟨p.state.evaluate ρ,p.work.map (·.evaluate ρ),p.tags,p.events⟩

-- One assignment supplies the entire sequence of external inputs. Each
-- successful decision, including an expiry, advances the event index.
-- A unary slot prefix keeps disjointness of successive inputs structural.
def slot : Nat → String → String
  | 0, k => "v_" ++ k
  | n+1, k => "v" ++ slot n k

-- A saved field can appear in the next guard and several times in the
-- result. Name large values once at the step that produced them. Only
-- witness searches introduce these variables, never universal checks.
private def shared (depth : Nat) (k : String) (x : Expr) :=
  if nodes x ≥ 7 then var ("saved_" ++ slot depth k) else x

private def equation (depth : Nat) (field : String × Expr) :=
  let y := shared depth field.1 field.2
  if y = field.2 then yes else op "==" y field.2

def Path.share (p : Path) : Path :=
  let depth := p.events.length
  let fields := p.state.fields
  {p with
    state := {p.state with fields := fields.map fun (k,x) => (k,shared depth k x)}
    condition := conj p.condition (every (fields.map (equation depth)))}

theorem Path.share_sound {p : Path} {ρ : Assignment} (ok : p.share.condition.Holds ρ) :
    p.condition.Holds ρ ∧ p.share.read ρ = p.read ρ := by
  simp only [share,conj_holds,every_holds,List.forall_mem_map] at ok
  refine ⟨ok.1,?_⟩
  simp only [share,read,Record.evaluate,List.map_map,Function.comp_def]
  congr 2
  apply List.map_congr_left
  rintro ⟨k,x⟩ mem
  have h := ok.2 (k,x) mem
  simp only [equation] at h
  split at h
  · rename_i eq
    simp [eq]
  · simp [Holds,val] at h
    simp [h]

def payload (m : Program) (event : String) (index : Nat) : Values :=
  ((m.events.lookup event).getD []).map (fun (k,_) =>
    ("event_" ++ k, .var (slot index k)))

def input (m : Program) (ρ : Assignment) (l : Log) (event : String) : Assignment :=
  l.state.assignment "state" ++
    (payload m event l.events.length).map (fun (k,x) => (k,x.val ρ)) ++ ρ

-- The reference relation uses the denotation of the unexpanded handler.
-- It records every occurrence of outward work, in order.
inductive Step (m : Program) (ρ : Assignment) : Log → Log → Prop where
  | commit {l r t ws} : r ∈ m.routes → r.state = l.state.tag →
      r.domain.Holds (input m ρ l r.event) →
      r.handler.Answers (input m ρ l r.event) (.commit t ws) →
      Step m ρ l ⟨t,l.work ++ ws,l.state.tag :: l.tags,l.events ++ [r.event]⟩

inductive Reached (m : Program) (ρ : Assignment) : Log → Prop where
  | fresh : Reached m ρ {}
  | next {l l'} : Reached m ρ l → Step m ρ l l' → Reached m ρ l'

def bindings (m : Program) (p : Path) (e : String) : Values :=
  p.state.fields.map (fun (k,v) => ("state_" ++ k,v)) ++ payload m e p.events.length

def substitute (env : Values) (r : Record) : Record :=
  {r with fields := r.fields.map fun (k,v) => (k,compact (v.subst env))}

def advance (m : Program) (p : Path) (r : Route) (b : Rule) : Option Path :=
  match b.result with
  | .reject _ => none
  | .commit t ws =>
    let env := bindings m p r.event
    some ⟨substitute env t, conj p.condition (test ((conj r.domain b.enabled).subst env)),
      p.work ++ ws.map (substitute env), p.state.tag :: p.tags,p.events ++ [r.event],p.state :: p.ancestors⟩

def routes (m : Program) (p : Path) := m.routes.filter (·.state == p.state.tag)

def children (m : Program) (p : Path) : List Path :=
  (routes m p).flatMap fun r => r.rules.filterMap (advance m p r)

theorem binding_correct (m : Program) (ρ : Assignment) (p : Path) (e : String) (x : Expr) :
    (x.subst (bindings m p e)).Holds ρ ↔ x.Holds (input m ρ (p.read ρ) e) := by
  simp [Holds,subst_preserves_semantics,bindings,input,Path.read,Record.assignment,
    Record.evaluate,List.map_map,Function.comp_def,val]

theorem record_correct (m : Program) (ρ : Assignment) (p : Path) (e : String) (r : Record) :
    (substitute (bindings m p e) r).evaluate ρ = r.evaluate (input m ρ (p.read ρ) e) := by
  simp [substitute,Record.evaluate,compact_val,subst_preserves_semantics,bindings,input,Path.read,
    Record.assignment,List.map_map,Function.comp_def,val]

theorem child_step {m : Program} {ρ : Assignment} {p q : Path}
    (member : q ∈ children m p) (ok : q.condition.Holds ρ) :
    p.condition.Holds ρ ∧ Step m ρ (p.read ρ) (q.read ρ) := by
  obtain ⟨r,hr,hq⟩ := List.mem_flatMap.mp member
  obtain ⟨b,hb,h⟩ := List.mem_filterMap.mp hq
  obtain ⟨hr,tag⟩ := List.mem_filter.mp hr
  cases eq : b.result with
  | reject => simp [advance,eq] at h
  | commit t ws =>
    simp only [advance,eq,Option.some.injEq] at h
    subst q
    simp only [conj_holds,test_holds,binding_correct] at ok
    let env := input m ρ (p.read ρ) r.event
    have answer : r.handler.Answers env (.commit (t.evaluate env) (ws.map (·.evaluate env))) := by
      apply (Core.compilation_preserves_semantics ..).mp
      exact ⟨Rule.denote env b,List.mem_map.mpr ⟨b,hb,rfl⟩,ok.2.2,by simp [Rule.denote,eq,evaluateAnswer]⟩
    have step := Step.commit hr (show r.state = (p.read ρ).state.tag from beq_iff_eq.mp tag) ok.2.1 answer
    exact ⟨ok.1,by simpa [Path.read,List.map_map,Function.comp_def,record_correct,env,show (p.state.evaluate ρ).tag = p.state.tag from rfl] using step⟩

theorem step_child {m : Program} {ρ : Assignment} {p : Path} {l : Log}
    (ok : p.condition.Holds ρ) (step : Step m ρ (p.read ρ) l) :
    ∃ q ∈ children m p, q.condition.Holds ρ ∧ q.read ρ = l := by
  cases step with
  | @commit r t ws hr tag dom answer =>
    obtain ⟨a,mem,en,eq⟩ := (Core.compilation_preserves_semantics ..).mpr answer
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
    cases he : b.result with
    | reject => simp [Rule.denote,he,evaluateAnswer] at eq
    | commit t' ws' =>
      simp only [Rule.denote,he,evaluateAnswer,Result.commit.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      have route : r ∈ routes m p := List.mem_filter.mpr ⟨hr,beq_iff_eq.mpr tag⟩
      let env := bindings m p r.event
      let q : Path := ⟨substitute env t', conj p.condition (test ((conj r.domain b.enabled).subst env)),
        p.work ++ ws'.map (substitute env), p.state.tag :: p.tags,p.events ++ [r.event],p.state :: p.ancestors⟩
      refine ⟨q,List.mem_flatMap.mpr ⟨r,route,List.mem_filterMap.mpr ⟨b,hb,?_⟩⟩,?_⟩
      · simp only [advance,he]; rfl
      · simp only [q,env,conj_holds,test_holds,binding_correct]
        refine ⟨⟨ok,dom,en⟩,?_⟩
        simp [Path.read,List.map_map,Function.comp_def,record_correct]
        rfl

end Fox.History
