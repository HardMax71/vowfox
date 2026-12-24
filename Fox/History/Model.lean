import Fox.Decision.Replay

namespace Fox.History
open Expr

structure Path where
  state : Record := {tag := "fresh"}
  condition : Expr := yes
  work : List Record := []
  tags : List String := []
  events : List String := []
  deriving Inhabited, Repr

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
  {r with fields := r.fields.map fun (k,v) => (k,v.subst env)}

def advance (m : Program) (p : Path) (r : Route) (b : Rule) : Option Path :=
  match b.result with
  | .reject _ => none
  | .commit t ws =>
    let env := bindings m p r.event
    some ⟨substitute env t, conj p.condition ((conj r.domain b.enabled).subst env),
      p.work ++ ws.map (substitute env), p.state.tag :: p.tags,p.events ++ [r.event]⟩

def routes (m : Program) (p : Path) := m.routes.filter (·.state == p.state.tag)

def children (m : Program) (p : Path) : List Path :=
  (routes m p).flatMap fun r => r.rules.filterMap (advance m p r)

theorem binding_correct (m : Program) (ρ : Assignment) (p : Path) (e : String) (x : Expr) :
    (x.subst (bindings m p e)).Holds ρ ↔ x.Holds (input m ρ (p.read ρ) e) := by
  simp [Holds,subst_preserves_semantics,bindings,input,Path.read,Record.assignment,
    Record.evaluate,List.map_map,Function.comp_def,val]

theorem record_correct (m : Program) (ρ : Assignment) (p : Path) (e : String) (r : Record) :
    (substitute (bindings m p e) r).evaluate ρ = r.evaluate (input m ρ (p.read ρ) e) := by
  simp [substitute,Record.evaluate,subst_preserves_semantics,bindings,input,Path.read,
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
    simp only [conj_holds,binding_correct] at ok
    let env := input m ρ (p.read ρ) r.event
    have answer : r.handler.Answers env (.commit (t.evaluate env) (ws.map (·.evaluate env))) := by
      apply (Core.compilation_preserves_semantics ..).mp
      exact ⟨Rule.denote env b,List.mem_map.mpr ⟨b,hb,rfl⟩,ok.2.2,by simp [Rule.denote,eq,evaluateAnswer]⟩
    have step := Step.commit hr (show r.state = (p.read ρ).state.tag from beq_iff_eq.mp tag) ok.2.1 answer
    exact ⟨ok.1,by simpa [Path.read,List.map_map,Function.comp_def,record_correct,env] using step⟩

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
      let q : Path := ⟨substitute env t', conj p.condition ((conj r.domain b.enabled).subst env),
        p.work ++ ws'.map (substitute env), p.state.tag :: p.tags,p.events ++ [r.event]⟩
      refine ⟨q,List.mem_flatMap.mpr ⟨r,route,List.mem_filterMap.mpr ⟨b,hb,?_⟩⟩,?_⟩
      · simp only [advance,he]; rfl
      · simp only [q,env,conj_holds,binding_correct]
        refine ⟨⟨ok,dom,en⟩,?_⟩
        simp [Path.read,List.map_map,Function.comp_def,record_correct]
        rfl

end Fox.History
