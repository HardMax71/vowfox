import Fox.History.Tape

namespace Fox.History.Cycle
open Expr

def schema (m : Program) (s : String) := (m.states.lookup s).getD []

def validity (m : Program) (s : String) :=
  let fs := schema m s
  conj (m.bounds fs (variables "state" fs)) (m.inv s)

-- Any tail of the assignment is allowed. In particular a fresh event
-- cannot replace a state field or interfere with a state invariant.
def ValidState (m : Program) (t : Record) :=
  ∀ tail, (validity m t.tag).Holds (t.assignment "state" ++ tail)

def closed (t : Record) (e : Expr) :=
  e.names.all fun k => (t.assignment "state").any fun p => p.1 == k

theorem suffix_independent {t e} (ok : closed t e) (α β ρ) :
    e.val ((t.evaluate ρ).assignment "state" ++ α) =
      e.val ((t.evaluate ρ).assignment "state" ++ β) := by
  apply val_eq
  intro k hk
  obtain ⟨p,hp,eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok _ hk)
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := List.mem_map.mp hp
  have mem : (k,b.val ρ) ∈ (t.evaluate ρ).assignment "state" := by
    change ("state_" ++ a == k) = true at eq
    rw [← beq_iff_eq.mp eq]
    exact List.mem_map.mpr ⟨(a,Expr.num (b.val ρ)),List.mem_map.mpr ⟨(a,b),hab,rfl⟩,rfl⟩
  rw [List.lookup_append,List.lookup_append]
  cases h : ((t.evaluate ρ).assignment "state").lookup k with
  | none => simpa using List.lookup_eq_none_iff.mp h _ mem
  | some => rfl

def certify (label : String) (guard test : Expr) : Query :=
  ⟨"inconclusive: " ++ label,conj guard (not' test),false⟩

theorem certify_ok {label guard test ρ} (h : (certify label guard test).Valid)
    (ok : guard.Holds ρ) : test.Holds ρ :=
  Classical.byContradiction fun no =>
    h ρ ((conj_holds ..).mpr ⟨ok,(not_holds ..).mpr no⟩)

def eventVars (vs : Values) := vs.map fun x => ("event_" ++ x.1,x.2)

def admits (m : Program) (s e : String) :=
  someOf (m.routes.map fun r =>
    if r.state == s && r.event == e then
      conj r.domain (someOf ((r.rules.filter commits).map Rule.enabled))
    else no)

def suitable (m : Program) (e : String) (vs : Values) :=
  let ks := vs.map Prod.fst
  ks == ((m.events.lookup e).getD []).map Prod.fst && decide ks.Nodup

def offer (m : Program) (s e : String) :=
  let sample : Record := ⟨s,variables "state" (schema m s)⟩
  someOf (((choices m sample e).filter (suitable m e)).map fun vs =>
    (admits m s e).subst (eventVars vs))

def availability (m : Program) (s e : String) :=
  certify (s ++ " might disable " ++ e) (validity m s) (offer m s e)

private theorem assigned {k v vs} (h : (k,v) ∈ vs) (uniq : (vs.map Prod.fst).Nodup) :
    (vs : Assignment).lookup k = some v := by
  induction vs with
  | nil => contradiction
  | cons p vs ih =>
    rcases p with ⟨a,b⟩
    simp only [List.map_cons,List.nodup_cons] at uniq
    rcases List.mem_cons.mp h with eq | tail
    · cases eq; simp
    · have ne : k ≠ a := by
        intro same
        exact uniq.1 (List.mem_map.mpr ⟨(k,v),tail,same⟩)
      simp [List.lookup_cons,beq_eq_false_iff_ne.mpr ne,ih tail uniq.2]

theorem prefix_swap (s : Record) (vs : Assignment) (ρ : Assignment) :
    Agree ((vs.map (fun x => ("event_" ++ x.1,x.2))) ++ (s.assignment "state" ++ ρ))
      (s.assignment "state" ++ vs.map (fun x => ("event_" ++ x.1,x.2)) ++ ρ) := by
  intro k _
  simp only [List.lookup_append]
  cases h : (s.assignment "state").lookup k with
  | none => rfl
  | some v =>
    obtain ⟨a,b,eq,_⟩ := List.lookup_eq_some_iff.mp h
    have mem : (k,v) ∈ s.assignment "state" := by simp [eq]
    obtain ⟨⟨x,y⟩,_,eq⟩ := List.mem_map.mp mem
    have key : "state_" ++ x = k := (Prod.mk.inj eq).1
    have miss : (vs.map (fun x => ("event_" ++ x.1,x.2))).lookup k = none := by
      apply List.lookup_eq_none_iff.mpr
      intro p hp
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hp
      rw [← key]
      exact bne_iff_ne.mpr fun h => by
        have := congrArg (fun t : String => t.toList.head?) h
        simp [String.toList_append,show "state_".toList = ['s','t','a','t','e','_'] by decide,
          show "event_".toList = ['e','v','e','n','t','_'] by decide] at this
    rw [miss]
    rfl

theorem next_input {m l e vs} (ρ : Assignment) (ok : suitable m e vs) :
    let α := l.state.assignment "state" ++ ρ
    let fresh := vs.map (fun x => (x.1,x.2.val α))
    Agree (((eventVars vs).map (fun x => (x.1,x.2.val α))) ++ α)
      (input m (patch l.events.length fresh ρ) l e) := by
  intro α fresh
  simp only [suitable,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  have ks : fresh.map Prod.fst = vs.map Prod.fst := by simp [fresh,Function.comp_def]
  have payloadEq :
      (payload m e l.events.length).map (fun (k,x) => (k,x.val (patch l.events.length fresh ρ))) =
      fresh.map (fun x => ("event_" ++ x.1,x.2)) := by
    let f := fun k => ("event_" ++ k,
      ((patch l.events.length fresh ρ).lookup (slot l.events.length k)).getD 0)
    have h : (payload m e l.events.length).map
        (fun (k,x) => (k,x.val (patch l.events.length fresh ρ))) =
        (((m.events.lookup e).getD []).map Prod.fst).map f := by
      simp [payload,List.map_map,f,Function.comp_def,val]
    rw [h,← ok.1,← ks,List.map_map]
    apply List.map_congr_left
    rintro ⟨k,v⟩ mem
    have here := assigned mem (ks ▸ ok.2)
    simp [f,at_slot _ ρ here]
  unfold input
  rw [payloadEq]
  have swap := prefix_swap l.state fresh ρ
  have same : (eventVars vs).map (fun x => (x.1,x.2.val α)) =
      fresh.map (fun x => ("event_" ++ x.1,x.2)) := by
    simp [fresh,eventVars,Function.comp_def]
  rw [same]
  intro k hk
  exact (swap k hk).trans ((patch_agree _ _ _).prefix _ k hk)

theorem offered {m l e} (cleanM : cleanProgram m) (state : ValidState m l.state)
    (cert : (availability m l.state.tag e).Valid) (ρ : Assignment) :
    ∃ t σ, (Reached m ρ l → Reached m σ l) ∧ Step m σ l t ∧ t.events = l.events ++ [e] := by
  have h := certify_ok cert (state ρ)
  rw [offer,someOf_holds] at h
  obtain ⟨_,mem,test⟩ := h
  obtain ⟨vs,hvs,rfl⟩ := List.mem_map.mp mem
  let α := l.state.assignment "state" ++ ρ
  let fresh := vs.map fun x => (x.1,x.2.val α)
  let σ := patch l.events.length fresh ρ
  have agree := next_input (l := l) ρ (List.mem_filter.mp hvs).2
  rw [Holds,subst_preserves_semantics] at test
  obtain ⟨_,inRules,good⟩ := (someOf_holds ..).mp test
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp inRules
  split at good
  case isFalse => exact (no_fails _ good).elim
  rename_i eq
  simp only [Bool.and_eq_true,beq_iff_eq] at eq
  obtain ⟨tag,rfl⟩ := eq
  rw [conj_holds,someOf_holds] at good
  obtain ⟨dom,_,hb,en⟩ := good
  obtain ⟨b,inFilter,rfl⟩ := List.mem_map.mp hb
  obtain ⟨hb,commitsB⟩ := List.mem_filter.mp inFilter
  have cr := Bool.and_eq_true_iff.mp (List.all_eq_true.mp cleanM _ hr)
  have cb := Bool.and_eq_true_iff.mp (List.all_eq_true.mp cr.2 _ hb)
  let env := input m σ l r.event
  cases he : b.result with
  | reject => simp [commits,he] at commitsB
  | commit t ws =>
    have answer : r.handler.Answers env (.commit (t.evaluate env) (ws.map (·.evaluate env))) := by
      exact (Core.compilation_preserves_semantics ..).mp ⟨Rule.denote env b,
        List.mem_map.mpr ⟨b,hb,rfl⟩,(agree.holds cb.1).mp en,by simp [Rule.denote,he,evaluateAnswer]⟩
    exact ⟨_,σ,fun reach => replay_patch cleanM reach fresh (Nat.le_refl _),
      .commit hr tag ((agree.holds cr.1).mp dom) answer,rfl⟩

end Fox.History.Cycle
