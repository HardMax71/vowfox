import Fox.History.Model

namespace Fox.History
open Expr

structure Limit where
  name : String
  port : String
  high : Nat
  deriving Inhabited, Repr, DecidableEq

structure Correlation where
  name : String
  send : String
  keys : List String
  pending : List String := []
  deriving Inhabited, Repr, DecidableEq

structure Response where
  name : String
  sources : List String
  targets : List String
  assumptions : List String
  deriving Inhabited, Repr, DecidableEq

structure Goal where
  name : String
  state : String
  event : String
  test : Expr
  outcome : Option Claim
  deriving Inhabited, Repr, DecidableEq

structure Policy where
  limits : List Limit := []
  unique : List Correlation := []
  progress : List Response := []
  covers : List String := []
  goals : List Goal := []
  edits : Bool := false
  deriving Inhabited, Repr, DecidableEq

def Policy.exhaust (pol : Policy) :=
  !(pol.limits.isEmpty && pol.unique.isEmpty && pol.progress.isEmpty)

def impossible (label : String) : Query := ⟨label, yes, false⟩

theorem impossible_invalid (s) (h : (impossible s).Valid) : False :=
  h [] (yes_holds [])

def sent (port : String) (ws : List Record) := ws.filter (·.tag == port)

def field (r : Record) (k : String) := (r.fields.lookup k).getD (.num 0)

def sameKey (c : Correlation) (a b : Record) :=
  every (c.keys.map fun f => op "==" (field a f) (field b f))

def Different (c : Correlation) (a b : Record) : Prop :=
  ¬∀ k ∈ c.keys, (field a k).val [] = (field b k).val []

def pairs (p : Path) (c : Correlation) : List Record → List Query
  | [] => []
  | w :: ws => ws.map (fun v =>
      ⟨c.name ++ ": reused attempt",conj p.condition (sameKey c w v),false⟩) ++ pairs p c ws

-- Tags are newest first. A target discharges all pending requests.
def pending (c : Response) : List String → Bool
  | [] => false
  | t :: ts => !c.targets.contains t && (c.sources.contains t || pending c ts)

def commits (b : Rule) : Bool :=
  match b.result with | .commit .. => true | _ => false

def promised (c : Response) (s : String) (r : Route) :=
  r.state == s && r.event != "timers" && c.assumptions.contains r.event

def driver (m : Program) (c : Response) (s : String) : Option String :=
  if (m.timers.lookup s).isSome then
    if c.assumptions.contains "timers" then some "after" else none
  else
    let total := m.routes.filter fun r => r.rules.all commits
    ((total ++ m.routes).find? fun r =>
      promised c s r && r.rules.any commits).map Route.event

def forced (m : Program) (c : Response) (s : String) := (driver m c s).isSome

-- A fresh tape may supply any payload for the next event. It must still
-- witness the entire existing history, including its concrete work.
def Extends (m : Program) (l l' : Log) : Prop :=
  ∃ ρ, Reached m ρ l ∧ Step m ρ l l'

def EnabledFor (step : Log → Log → Prop) (l : Log) (e : String) : Prop :=
  ∃ l', step l l' ∧ l'.events = l.events ++ [e]

abbrev Enabled (m : Program) := EnabledFor (Extends m)

-- Witness templates only guide proof search. Every choice still has to
-- satisfy the complete branch condition, including the payload domain.
def choices (m : Program) (s : Record) (e : String) : List Values :=
  let fields := (m.events.lookup e).getD []
  let fill := fun (upper copy : Bool) => fields.map fun (k,ty) =>
    let fallback := match m.types.lookup ty with
      | some (.number lo hi) => Expr.num (if upper then hi else lo)
      | some .instant => .num (if upper then 2^63-1 else 0)
      | _ => .num 0
    (k, if copy then (s.fields.lookup k).getD fallback else fallback)
  [fill false true, fill true true, fill false false, fill true false].eraseDups

def continuedWith (m : Program) (p : Path) (e : String) (vs : Values) : Expr :=
  let env := vs.map fun (k,v) => (slot p.events.length k,v)
  let past := p.state :: p.work
  let next := (children m p).filter (·.events == p.events ++ [e])
  conj (sameWork (past.map (substitute env)) past)
       (someOf (next.map fun q => q.condition.subst env))

def continued (m : Program) (p : Path) (e : String) : Expr :=
  someOf ((choices m p.state e).map (continuedWith m p e))

def enabledChecks (m : Program) (p : Path) (c : Response) : List Query :=
  (driver m c p.state.tag).toList.map fun e =>
    ⟨"inconclusive: " ++ c.name ++ ": no certified continuation via " ++ e,
      conj p.condition (not' (continued m p e)),false⟩

private theorem substitute_val (env : Values) (ρ : Assignment) (r : Record) :
    (substitute env r).evaluate ρ =
      r.evaluate (env.map (fun x => (x.1,x.2.val ρ)) ++ ρ) := by
  simp [substitute,Record.evaluate,compact_val,subst_preserves_semantics,List.map_map,Function.comp_def]

theorem continued_ok {m ρ e} {p : Path} (sound : ∀ a, p.condition.Holds a → Reached m a (p.read a))
    (ok : (continued m p e).Holds ρ) : Enabled m (p.read ρ) e := by
  rw [continued,someOf_holds] at ok
  obtain ⟨_,mem,ok⟩ := ok
  obtain ⟨vs,_,rfl⟩ := List.mem_map.mp mem
  let env := vs.map fun (k,v) => (slot p.events.length k,v)
  let a := env.map (fun x => (x.1,x.2.val ρ)) ++ ρ
  rw [continuedWith,conj_holds,work_iff,someOf_holds] at ok
  obtain ⟨past,x,hx,sat⟩ := ok
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
  obtain ⟨member,eq⟩ := List.mem_filter.mp hq
  simp only [List.map_map,Function.comp_def,substitute_val,List.map_cons,List.cons.injEq] at past
  obtain ⟨hs,hw⟩ := past
  rw [Holds,subst_preserves_semantics] at sat
  have same : p.read a = p.read ρ := by simp only [Path.read,a,env,List.map_map,Function.comp_def,hs,hw]
  obtain ⟨prev,step⟩ := child_step (ρ := a) member sat
  exact ⟨q.read a,⟨a,same ▸ sound a prev,by rw [← same]; exact step⟩,beq_iff_eq.mp eq⟩

def boundChecks (p : Path) (c : Limit) : List Query :=
  if (sent c.port p.work).length ≤ c.high then []
  else [impossible (c.name ++ ": too many requests for " ++ c.port)]

def silenceChecks (m : Program) (p : Path) (c : Response) : List Query :=
  if pending c (p.state.tag :: p.tags) && !forced m c p.state.tag then
    [impossible (c.name ++ ": indefinite silence in " ++ p.state.tag)]
  else []

def safety (m : Program) (pol : Policy) (p : Path) : List Query :=
  pol.limits.flatMap (boundChecks p) ++
  pol.progress.flatMap (silenceChecks m p) ++
  pol.progress.flatMap (enabledChecks m p) ++
  pol.unique.flatMap (fun x => pairs p x (sent x.send p.work))

structure Safe (m : Program) (pol : Policy) (l : Log) : Prop where
  bounded : ∀ c ∈ pol.limits, (sent c.port l.work).length ≤ c.high
  distinct : ∀ c ∈ pol.unique, (sent c.send l.work).Pairwise (Different c)
  enabled : ∀ c ∈ pol.progress, ∀ e, driver m c l.state.tag = some e → Enabled m l e
  progress : ∀ c ∈ pol.progress, pending c (l.state.tag :: l.tags) → forced m c l.state.tag

theorem flat_ok {α} {xs : List α} {f : α → List Query} (h : AllSatisfied (xs.flatMap f))
    {x} (hx : x ∈ xs) : AllSatisfied (f x) :=
  fun q hq => h q (List.mem_flatMap.mpr ⟨x,hx,hq⟩)

theorem sent_evaluate (k : String) (ws : List Record) (ρ : Assignment) :
    sent k (ws.map (·.evaluate ρ)) = (sent k ws).map (·.evaluate ρ) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    unfold sent at *
    simp only [List.map_cons,List.filter_cons,show (w.evaluate ρ).tag = w.tag from rfl,ih]
    split <;> rfl

theorem field_evaluate (r : Record) (k : String) (ρ : Assignment) :
    (field (r.evaluate ρ) k).val [] = (field r k).val ρ := by
  simp only [field,Record.evaluate,field_lookup]
  cases r.fields.lookup k <;> rfl

private theorem pairwise_ok {p c ws ρ} (h : AllSatisfied (pairs p c ws))
    (ok : p.condition.Holds ρ) :
    (ws.map (·.evaluate ρ)).Pairwise (Different c) := by
  induction ws with
  | nil => exact .nil
  | cons w ws ih =>
    rw [pairs,AllSatisfied.append,AllSatisfied.map] at h
    apply List.Pairwise.cons _ (ih h.2)
    intro v hv eq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    apply h.1 a ha ρ
    refine (conj_holds ..).mpr ⟨ok,?_⟩
    simp only [sameKey,every_holds,List.forall_mem_map]
    intro k hk
    have e := eq k hk
    rw [field_evaluate,field_evaluate] at e
    simp [Holds,val,e]

theorem safety_ok {m pol ρ} {p : Path} (sound : ∀ a, p.condition.Holds a → Reached m a (p.read a))
    (h : AllSatisfied (safety m pol p)) (ok : p.condition.Holds ρ) :
    Safe m pol (p.read ρ) := by
  simp only [safety,AllSatisfied.append] at h
  constructor
  · intro c hc
    have b := flat_ok h.1.1.1 hc
    simp only [Path.read,sent_evaluate,List.length_map]
    unfold boundChecks at b
    split at b
    · assumption
    · exact (impossible_invalid _ (AllSatisfied.single.mp b)).elim
  · intro c hc
    simp only [Path.read,sent_evaluate]
    exact pairwise_ok (flat_ok h.2 hc) ok
  · intro c hc e he
    have checks := flat_ok h.1.2 hc
    change driver m c p.state.tag = some e at he
    simp only [enabledChecks,he,Option.toList_some,List.map_cons,List.map_nil,
      AllSatisfied.single] at checks
    apply continued_ok sound
    exact Classical.byContradiction fun no =>
      checks ρ ((conj_holds ..).mpr ⟨ok,(not_holds ..).mpr no⟩)
  · intro c hc hp
    have b := flat_ok h.1.1.2 hc
    change pending c (p.state.tag :: p.tags) = true at hp
    change forced m c p.state.tag = true
    cases hf : forced m c p.state.tag with
    | true => rfl
    | false =>
      simp only [silenceChecks,hp,hf,Bool.not_false,Bool.and_self,ite_true] at b
      exact (impossible_invalid _ (AllSatisfied.single.mp b)).elim

end Fox.History
