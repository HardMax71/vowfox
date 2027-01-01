import Fox.History.Cycle.Drivers

/- A trace projection for unbounded histories. Keep actual guards and updates
   on commits. Add a no-work reverse edge for each reversible route. -/
namespace Fox.History.Cycle
open Expr

structure Effect where
  src : String
  event : String
  target : Record
  work : List Record
  guard : Expr
  reversible : Bool
  deriving Inhabited

def Effect.dst (a : Effect) := a.target.tag
def Effect.back (a : Effect) : Effect := ⟨a.dst,"",{tag := a.src},[],no,false⟩

def commitsOf (m : Program) := m.routes.flatMap fun r => r.rules.filterMap fun b =>
  match b.result with
  | .reject _ => none
  | .commit t ws => some (Effect.mk r.state r.event t ws (conj r.domain b.enabled) r.reversible)

def effects (m : Program) :=
  commitsOf m ++ ((commitsOf m).filter Effect.reversible).map Effect.back

def tags (m : Program) := ("fresh" :: (effects m).map Effect.dst).eraseDups

def Moves (m : Program) (l t : Log) (a : Effect) :=
  a ∈ effects m ∧ a.src = l.state.tag ∧ a.dst = t.state.tag ∧
  t.events = l.events ++ [a.event] ∧ t.tags = l.state.tag :: l.tags ∧
  ∀ port, (sent port t.work).length = (sent port l.work).length + (sent port a.work).length

def Applied (m : Program) (l t : Log) (a : Effect) :=
  a ∈ commitsOf m ∧ ∃ tail, let env := l.state.assignment "state" ++ tail
                           a.guard.Holds env ∧ t.state = a.target.evaluate env ∧
                           t.work = l.work ++ a.work.map (·.evaluate env)

theorem moves {m ρ l t} (step : Step m ρ l t) : ∃ a, Moves m l t a ∧ Applied m l t a := by
  cases step with
  | @commit r next work hr tag dom answer =>
    obtain ⟨_,mem,en,eq⟩ := (Core.compilation_preserves_semantics ..).mpr answer
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
    cases he : b.result with
    | reject => simp [Rule.denote,he,evaluateAnswer] at eq
    | commit target ws =>
      simp only [Rule.denote,he,evaluateAnswer,Result.commit.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      let a := Effect.mk r.state r.event target ws (conj r.domain b.enabled) r.reversible
      have ha : a ∈ commitsOf m := List.mem_flatMap.mpr
        ⟨r,hr,List.mem_filterMap.mpr ⟨b,hb,by simp [he,a]⟩⟩
      refine ⟨a,⟨List.mem_append_left _ ha,tag,rfl,rfl,rfl,?_⟩,ha,
        (payload m r.event l.events.length).map (fun (k,x) => (k,x.val ρ)) ++ ρ,?_⟩
      · intro port
        simp only [sent,List.filter_append,List.length_append]
        rw [List.filter_map]
        simp [Function.comp_def,Record.evaluate,a]
      · simp only [a,← List.append_assoc,conj_holds]
        exact ⟨⟨dom,en⟩,rfl,rfl⟩

def counter (m : Program) (s : String) : Expr :=
  (schema m s).foldr (fun (k,ty) x =>
    match m.types.lookup ty with
    | some (.number ..) => .op .add (.var ("state_" ++ k)) x
    | _ => x) (.num 0)

def measure (m : Program) (l : Log) :=
  ((counter m l.state.tag).val (l.state.assignment "state")).toNat

structure Framed (m : Program) (t : Record) : Prop where
  valid : ValidState m t
  rank : ∀ tail, (counter m t.tag).val (t.assignment "state" ++ tail) =
    (counter m t.tag).val (t.assignment "state")

def invariant (m : Program) (a : Effect) :=
  conj (validity m a.src) a.guard

def preserve (m : Program) (a : Effect) :=
  if closed a.target (validity m a.dst) && closed a.target (counter m a.dst) then
    certify (a.src ++ " -> " ++ a.dst ++ " invariant")
      (invariant m a) (replaceFields "state" a.target.fields (validity m a.dst))
  else impossible ("missing state fields for " ++ a.dst)

def initial (m : Program) :=
  decide (validity m "fresh" = yes) && decide (counter m "fresh" = .num 0)

theorem initial_ok {m} (ok : initial m) : Framed m {tag := "fresh"} := by
  simp only [initial,Bool.and_eq_true,decide_eq_true_eq] at ok
  constructor
  · intro tail; simp [ok.1]
  · intro tail; simp [ok.2,val]

theorem next_ok {m l t a} (state : Framed m l.state) (mv : Moves m l t a)
    (step : Applied m l t a) (ok : (preserve m a).Valid) : Framed m t.state := by
  unfold preserve at ok
  split at ok
  case isFalse => exact (impossible_invalid _ ok).elim
  rename_i checked
  obtain ⟨cv,cr⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨_,tail,guard,eq,_⟩ := step
  let env := l.state.assignment "state" ++ tail
  have inv : (invariant m a).Holds env :=
    (conj_holds ..).mpr ⟨by rw [mv.2.1]; exact state.valid tail,guard⟩
  have valid := (updated_fields "state" a.target _ env).mp (certify_ok ok inv)
  rw [eq]
  constructor
  · intro suffix
    exact (suffix_independent cv suffix env env).trans valid
  · intro suffix
    have h := suffix_independent cr suffix [] env
    rw [List.append_nil] at h
    exact h

-- An edit may change any values preserving the state invariant. Undo
-- may also restore the source tag of a reversible transition. Neither
-- operation can append or remove outward work. No stack discipline is
-- assumed, so the proof covers all legal stack and journal operations.
inductive Transition (m : Program) (edits : Bool) : Log → Log → Prop where
  | commit {ρ l t} : Step m ρ l t → Transition m edits l t
  | adjust {l : Log} {t : Record} : edits → Framed m t → t.tag = l.state.tag →
      Transition m edits l ⟨t,l.work,l.state.tag :: l.tags,l.events ++ [""]⟩
  | undo {l : Log} {t : Record} {a : Effect} : edits → Framed m t →
      a ∈ commitsOf m → a.reversible → a.dst = l.state.tag → a.src = t.tag →
      Transition m edits l ⟨t,l.work,l.state.tag :: l.tags,l.events ++ [""]⟩

inductive Seen (m : Program) (edits : Bool) : Log → Prop where
  | fresh : Seen m edits {}
  | next {l t} : Seen m edits l → Transition m edits l t → Seen m edits t

theorem seen {m l} (reach : Reach m l) (edits : Bool) : Seen m edits l := by
  obtain ⟨_,reach⟩ := reach
  induction reach with
  | fresh => exact .fresh
  | next _ step ih => exact .next ih (.commit step)

theorem transition_cases {m edits l t} (step : Transition m edits l t) :
    (edits ∧ t.state.tag = l.state.tag ∧ t.work = l.work ∧ t.events = l.events ++ [""]) ∨
    ∃ a, Moves m l t a ∧ (edits ∨ Applied m l t a) := by
  cases step with
  | commit step =>
    obtain ⟨a,mv,h⟩ := moves step
    exact .inr ⟨a,mv,.inr h⟩
  | adjust ed _ same => exact .inl ⟨ed,same,rfl,rfl⟩
  | @undo _ _ a ed _ ha rev dst src =>
    exact .inr ⟨a.back,⟨List.mem_append_right _ (List.mem_map.mpr
      ⟨a,List.mem_filter.mpr ⟨ha,rev⟩,rfl⟩),dst,src,rfl,rfl,fun _ => rfl⟩,.inl ed⟩

theorem framed {m edits l} (init : initial m) (ok : AllSatisfied ((commitsOf m).map (preserve m)))
    (reach : Seen m edits l) : Framed m l.state := by
  induction reach with
  | fresh => exact initial_ok init
  | next _ step ih =>
    cases step with
    | commit st =>
      obtain ⟨a,mv,h⟩ := moves st
      exact next_ok ih mv h (AllSatisfied.map.mp ok a h.1)
    | adjust _ ht | undo _ ht => exact ht

theorem known {m edits l} (reach : Seen m edits l) : l.state.tag ∈ tags m := by
  induction reach with
  | fresh => simp [tags]
  | next _ step ih =>
    rcases transition_cases step with ⟨_,same,_⟩ | ⟨a,⟨ha,_,eq,_⟩,_⟩
    · rwa [same]
    · exact List.mem_eraseDups.mpr (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a,ha,eq⟩))

-- Compute a candidate upper bound on the number of future sends. Validate
-- the local inequality separately, so any insufficient approximation fails.
def cost (table : Table Nat) (s : String) := (table.lookup s).getD 0

def estimate (m : Program) (port : String) : Nat → Table Nat
  | 0 => []
  | n+1 =>
    let prev := estimate m port n
    (tags m).map fun s =>
      let outgoing := (effects m).filter (·.src == s)
      (s,outgoing.foldl (fun v a => max v ((sent port a.work).length + cost prev a.dst)) 0)

def bound (m : Program) (port : String) (high : Nat) :=
  let v := estimate m port (tags m).length
  decide (cost v "fresh" ≤ high) && (effects m).all fun a =>
    (sent port a.work).length + cost v a.dst ≤ cost v a.src

theorem bound_ok {m port high l edits} (ok : bound m port high) (reach : Seen m edits l) :
    (sent port l.work).length ≤ high := by
  let v := estimate m port (tags m).length
  simp only [bound,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  suffices (sent port l.work).length + cost v l.state.tag ≤ high by omega
  induction reach with
  | fresh => simpa [sent] using ok.1
  | next _ step ih =>
    rcases transition_cases step with ⟨_,same,work,_⟩ | ⟨a,⟨ha,src,dst,_,_,work⟩,_⟩
    · rwa [same,work]
    have le : (sent port a.work).length + cost v a.dst ≤ cost v a.src := ok.2 a ha
    rw [src,dst] at le
    rw [work]
    omega

end Fox.History.Cycle
