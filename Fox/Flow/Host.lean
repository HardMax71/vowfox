import Fox.Flow.Batch
import Fox.Flow.Dispatch
import Fox.Flow.Graph
import Lean.Data.Json

namespace Fox.Flow
namespace Host

def schema (m : Model) (ep : Endpoint) : Table Domain :=
  let p := (m.roles.lookup ep.1).get!.program
  (p.events.lookup ep.2).get!.map fun (f,t) => (f,(p.types.lookup t).get!)

def message (m : Model) (ep : Endpoint) (row : List Int) : Delivery :=
  (ep.1,⟨ep.2,(schema m ep).zipWith (fun field x => (field.1,Expr.num x)) row⟩)

-- The host supplies arbitrary key identities in the current case's namespace.
-- Only accepted inlets have open arguments. Offers are already concrete.
def Incoming (m : Model) (c : Case) (e : Delivery) : Prop :=
  e ∈ offered m c ∨ ∃ ep ∈ m.accepts, ∃ raw,
    Payload.valid (fun _ => true) (schema m ep) raw ∧
    message m ep (Payload.canonical (fixedKeys m) (liveKeys c) (schema m ep) raw) = e

def PayloadCoverage (m : Model) :=
  ∀ c ep raw, let ds := schema m ep
              let fixed := fixedKeys m
              let live := liveKeys c
              let values := fixed ++ live ++ Payload.keys ds raw
              Payload.valid (fun _ => true) ds raw →
              ∃ f, Payload.rename f ds raw ∈ Payload.rows fixed live [] ds ∧
                (∀ x ∈ fixed, f x = x) ∧ ∀ x ∈ values, ∀ y ∈ values, f x = f y ↔ x = y

theorem payloadCoverage (m : Model) : PayloadCoverage m := by
  intro c ep raw ds fixed live values valid
  obtain ⟨f,eq,constants,aliases⟩ := Payload.canonical_keys
    (fixed := fixed) (live := live)
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2) valid
  exact ⟨f,Payload.represented.mpr ⟨raw,valid,eq⟩,constants,aliases⟩

theorem driven_of_incoming {m c e} (h : Incoming m c e) : driven m e.1 := by
  simp only [driven,Bool.or_eq_true,List.any_eq_true,beq_iff_eq]
  rcases h with mem | ⟨ep,mem,_,_,rfl⟩
  · rcases List.mem_append.mp mem with off | edit
    · exact .inl (.inl (.inr ⟨e,off,rfl⟩))
    obtain ⟨item,h,inlet⟩ := List.mem_flatMap.mp edit
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp inlet
    exact .inl (.inr ⟨item,h,rfl⟩)
  · exact .inl (.inl (.inl ⟨ep,mem,rfl⟩))

-- The clock reduction must keep every possible committing inlet. The
-- proof uses the checked decision itself, including its enabled rule.
theorem ordinaryMayCommit_of_commit {m : Model} {c : Case} {e : Delivery} {t ws}
    (incoming : Incoming m c e)
    (correct : Correct (m.roles.lookup e.1).get!.program)
    (step : decideStep (m.roles.lookup e.1).get!.program (c.lookup e.1).get!.state e.2 =
      .ok (.commit t ws)) : ordinaryMayCommit m c := by
  obtain ⟨r,route,_,answer⟩ := (decideStep_correct _ correct ..).mp step
  obtain ⟨_,mem,_,eq⟩ := (Core.compilation_preserves_semantics ..).mpr answer
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
  have candidate : portMayCommit m c (e.1,e.2.tag) := by
    simp only [portMayCommit,route,List.any_eq_true]
    refine ⟨b,hb,?_⟩
    cases h : b.result <;> simp [h,VC.commits] <;> simp [Rule.denote,h,evaluateAnswer] at eq
  simp only [ordinaryMayCommit,Bool.or_eq_true,List.any_eq_true]
  by_cases edits : m.edits.isEmpty = true
  · simp only [Incoming,offered,List.isEmpty_iff.mp edits,List.flatMap_nil,List.append_nil] at incoming
    rcases incoming with off | ⟨ep,ha,_,_,rfl⟩
    · exact .inl (.inr ⟨e,off,candidate⟩)
    · exact .inl (.inl ⟨ep,ha,candidate⟩)
  · exact .inr (by simp [edits])

theorem driven_of_link {m : Model} {key : String} {ep : Endpoint}
    (h : m.links.lookup key = some ep) : driven m ep.1 := by
  simp only [driven,Bool.or_eq_true,List.any_eq_true,beq_iff_eq]
  obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp h
  exact .inr ⟨(key,ep),by simp [eq],rfl⟩

def lock (m : Model) (pop : Population) :=
  pop.findIdx? fun c => (firstDue m c).isSome

structure Attempt where
  index : Nat
  sampled : Case
  input : Delivery
  deriving DecidableEq

-- Any elapsed time can be supplied before a new external input. If there
-- is a pending expiry the scheduler must drain it first at zero delay.
def Permitted (m : Model) (pop : Population) (a : Attempt) : Prop :=
  let c := pop[a.index]!
  match lock m pop with
  | some i => a.index = i ∧ a.sampled = c ∧
    ∃ name, firstDue m c = some name ∧ a.input = (name,⟨"after",[]⟩)
  | none => a.index < pop.size ∧ ∃ dt, atDelay m c dt = a.sampled ∧
    match firstDue m (advance m c dt) with
    | some name => a.input = (name,⟨"after",[]⟩)
    | none => Incoming m c a.input

def Step (m : Model) (pop next : Population) : Prop :=
  ∃ a, Permitted m pop a ∧ ∃ b, batch m pop a.index a.sampled a.input = .ok (some b) ∧
    b.population = next

inductive Reachable (m : Model) (n : Nat) : Population → Prop where
  | initial : Reachable m n (initial m n)
  | next {x y} : Reachable m n x → Step m x y → Reachable m n y

end Host

open Host

-- Keep duplicates out of the exploration budget, including an offer
-- that is also covered by an accept on the same inlet.
def inputs (m : Model) (c : Case) (keep : Endpoint → Bool) : List Delivery :=
  letI : BEq Delivery := instBEqOfDecidableEq
  let offers := (offered m c).filter fun e => keep (e.1,e.2.tag)
  let accepts := m.accepts.filter keep
  let xs := (offers ++ accepts.flatMap fun ep =>
    let ds := schema m ep
    (Payload.rows (fixedKeys m) (liveKeys c) [] ds).map (message m ep))
  -- A single well-formed schema enumerates each payload just once.
  if offers.isEmpty && accepts.length == 1 then xs else xs.eraseDups

theorem inputs_iff {m c e keep} :
    e ∈ inputs m c keep ↔ Incoming m c e ∧ keep (e.1,e.2.tag) := by
  unfold inputs
  simp only [apply_ite (fun xs => e ∈ xs),List.mem_eraseDups,ite_self,List.mem_append,List.mem_flatMap,List.mem_map,
    Payload.represented,Incoming,List.mem_filter]
  constructor
  · rintro (⟨off,k⟩ | ⟨ep,⟨h,k⟩,_,⟨raw,valid,rfl⟩,rfl⟩)
    · exact ⟨.inl off,k⟩
    · exact ⟨.inr ⟨ep,h,raw,valid,rfl⟩,k⟩
  · rintro ⟨off | ⟨ep,h,raw,valid,rfl⟩,k⟩
    · exact .inl ⟨off,k⟩
    · exact .inr ⟨ep,⟨h,k⟩,_,⟨raw,valid,rfl⟩,rfl⟩

private def samples (m : Model) (c : Case) :=
  let ds := deadlines m c
  (Clock.offsets (clockPlan m c) ds).map (advance m c)

private theorem samples_iff {m c t} : t ∈ samples m c ↔ ∃ dt, atDelay m c dt = t := by
  rw [samples,List.mem_map]
  constructor
  · rintro ⟨d,h,rfl⟩
    exact ⟨d,by simp [atDelay,Clock.fixed h]⟩
  · rintro ⟨dt,rfl⟩
    exact ⟨_,Clock.sampled _ _ dt,rfl⟩

private def forced (name : String) : Delivery := (name,⟨"after",[]⟩)

-- Factor the product by time so the attempt budget can be checked
-- before expanding a large set of payloads at every sampled instant.
private structure Window where
  index : Nat
  sampled : Case
  events : List Delivery

private def windows (m : Model) (pop : Population) (prune := false) : List Window :=
  match lock m pop with
  | some i =>
    let c := pop[i]!
    [⟨i,c,((firstDue m c).map forced).toList⟩]
  | none =>
    (List.range pop.size).flatMap fun i =>
      let c := pop[i]!
      let ordinary := inputs m c fun ep => !(prune && closedPort m c ep)
      (samples m c).map fun t =>
        ⟨i,t,match firstDue m t with | some name => [forced name] | none => ordinary⟩

private def attempts (ws : List Window) :=
  ws.flatMap fun w => w.events.map fun e => Attempt.mk w.index w.sampled e

private theorem attempts_mode {m pop a prune} :
    a ∈ attempts (windows m pop prune) ↔
    Permitted m pop a ∧ (!(prune && closedPort m a.sampled (a.input.1,a.input.2.tag))) = true := by
  obtain ⟨i,t,e⟩ := a
  unfold attempts windows Permitted
  dsimp only
  cases h : lock m pop with
  | some j =>
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_map,Attempt.mk.injEq]
    by_cases ij : i = j
    · subst j
      cases hd : firstDue m pop[i]! <;> simp [forced,closedPort] <;> grind
    · grind
  | none =>
    simp only [List.mem_flatMap,List.mem_map,List.mem_range,samples_iff,Attempt.mk.injEq]
    constructor
    · rintro ⟨_,⟨i,hi,t,dt,rfl⟩,e,mem,rfl,rfl,rfl⟩
      obtain ⟨d,hd⟩ := dt
      have pair : (match firstDue m (advance m pop[i]! d) with
          | some name => e = forced name
          | none => Incoming m pop[i]! e) ∧
          (!(prune && closedPort m t (e.1,e.2.tag))) = true := by
        rw [firstDue_delay,hd]
        split <;> rename_i eq <;> rw [eq] at mem
        · simp only [List.mem_singleton] at mem
          simp [mem,forced,closedPort]
        · rw [← hd,closedPort_delay]
          simpa only [inputs_iff] using mem
      exact ⟨⟨hi,d,hd,pair.1⟩,pair.2⟩
    · rintro ⟨⟨hi,d,hd,ev⟩,k⟩
      rw [firstDue_delay,hd] at ev
      rw [← hd,closedPort_delay] at k
      refine ⟨_,⟨i,hi,t,⟨d,hd⟩,rfl⟩,e,?_,rfl,rfl,rfl⟩
      split at ev <;> simp only [inputs_iff,forced,List.mem_singleton] <;> grind

theorem attempts_iff {m pop a} : a ∈ attempts (windows m pop) ↔ Permitted m pop a := by
  simp [attempts_mode]

private theorem explored_iff {m pop a} :
    a ∈ attempts (windows m pop true) ↔
      Permitted m pop a ∧ ¬closedPort m a.sampled (a.input.1,a.input.2.tag) := by
  simp [attempts_mode]

namespace Host

/-- Canonical successful or refused input candidates for a reachable population.
    Expiries are exposed in priority order, just as in the graph proof. -/
def available (m : Model) (pop : Population) := attempts (windows m pop)

def candidates (m : Model) (pop : Population) (pending : Option Nat) (i dt : Nat) : List Attempt :=
  if i < pop.size then
    let c := pop[i]!
    match pending with
    | some j =>
      if i = j ∧ dt = 0 then ((firstDue m c).map fun a => Attempt.mk i c (forced a)).toList
      else []
    | none =>
      let t := atDelay m c dt
      match firstDue m t with
      | some a => [⟨i,t,forced a⟩]
      | none => (inputs m c (fun _ => true)).map fun e => ⟨i,t,e⟩
  else []

/-- Candidates for one zero-based case index and elapsed time. The
    scheduler still has to check whether another case owns the clock. -/
def availableAt (m : Model) (pop : Population) (i dt : Nat) :=
  candidates m pop (lock m pop) i dt

-- A valid sample advances every active clock by the same amount.
-- Recover it from one clock, then compare the entire sampled case.
def elapsed (m : Model) : Case → Case → Nat
  | x :: xs, y :: ys =>
    if (period m x).isSome then y.2.age - x.2.age else elapsed m xs ys
  | _, _ => 0

private theorem elapsed_same (m : Model) (c : Case) : elapsed m c c = 0 := by
  induction c with
  | nil => rfl
  | cons x xs ih => simp [elapsed,ih]

private theorem elapsed_advance (m : Model) (c : Case) (d : Nat) :
    elapsed m c (advance m c d) = d ∨ ∀ t, advance m c t = c := by
  induction c with
  | nil => exact .inr (fun _ => rfl)
  | cons x xs ih =>
    cases h : period m x with
    | some timer =>
      left
      simp only [advance,List.map_cons,elapsed,h,Option.isSome_some,if_true]
      unfold period at h
      simp [tick,h]
    | none =>
      have fixed (dt) : tick m dt x = x := by unfold period at h; simp [tick,h]
      rcases ih with eq | same
      · left; simpa [advance,elapsed,h] using eq
      · right; intro t; simp only [advance,List.map_cons,fixed,show xs.map (tick m t) = xs from same t]

private theorem resample (m : Model) (c : Case) (d : Nat) :
    atDelay m c (elapsed m c (atDelay m c d)) = atDelay m c d := by
  simp only [atDelay]
  rcases elapsed_advance m c (Clock.representative (clockPlan m c) (deadlines m c) d) with eq|same
  · rw [eq,Clock.fixed (Clock.sampled ..)]
  · rw [same,same]

theorem availableAt_permitted {m pop i dt a} (h : a ∈ availableAt m pop i dt) :
    Permitted m pop a := by
  unfold availableAt candidates at h
  split at h
  · rename_i hi
    dsimp only at h
    cases l : lock m pop with
    | some j =>
      simp only [l] at h
      split at h
      · rename_i eq
        cases due : firstDue m pop[i]! <;> simp [due] at h
        subst a
        rcases eq with ⟨rfl,_⟩
        simp [Permitted,l,due,forced]
      · contradiction
    | none =>
      simp only [l] at h
      split at h
      · rename_i name due
        obtain rfl := List.mem_singleton.mp h
        simp only [Permitted,l]
        exact ⟨hi,dt,rfl,by rw [firstDue_delay,due]; rfl⟩
      · rename_i due
        obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
        simp only [Permitted,l]
        exact ⟨hi,dt,rfl,by rw [firstDue_delay,due]; exact (inputs_iff.mp he).1⟩
  · contradiction

def selected (m : Model) (pop : Population) (a : Attempt) :=
  availableAt m pop a.index (elapsed m (pop[a.index]?.getD []) a.sampled)

theorem selected_iff {m pop a} :
    a ∈ selected m pop a ↔ Permitted m pop a := by
  unfold selected
  refine ⟨availableAt_permitted,?_⟩
  obtain ⟨i,c,e⟩ := a
  intro ok
  simp only [Permitted] at ok
  dsimp only
  cases h : lock m pop with
  | some j =>
    rw [h] at ok
    obtain ⟨rfl,rfl,name,due,rfl⟩ := ok
    have hi : i < pop.size := by
      unfold lock at h
      exact (Array.findIdx?_eq_some_iff_getElem.mp h).choose
    rw [Array.getElem?_eq_getElem hi,Option.getD_some,← getElem!_pos pop i hi]
    simp only [availableAt,candidates,hi,if_true,h,elapsed_same,due]
    simp [forced]
  | none =>
    rw [h] at ok
    obtain ⟨hi,d,rfl,event⟩ := ok
    rw [firstDue_delay] at event
    rw [Array.getElem?_eq_getElem hi,Option.getD_some,← getElem!_pos pop i hi]
    simp only [availableAt,candidates,hi,if_true,h,resample]
    split at event <;> simp [event,forced,inputs_iff]

-- Dispatch checks one candidate without enumerating its domain. Rebuild
-- the message too, so names, field order and literal syntax must match.
private def rawValues (e : Delivery) := e.2.fields.map fun (_,v) =>
  match v with | .num x => x | _ => 0

private theorem values_message {m ep xs fixed live prior}
    (mem : xs ∈ Payload.rows fixed live prior (schema m ep)) :
    rawValues (message m ep xs) = xs := by
  suffices ∀ ds, xs ∈ Payload.rows fixed live prior ds →
      rawValues (ep.1,⟨ep.2,ds.zipWith (fun field x => (field.1,Expr.num x)) xs⟩) = xs from
    this _ mem
  intro ds
  clear mem
  induction ds generalizing xs prior with
  | nil => simp [Payload.rows,rawValues]
  | cons hd ds ih =>
    obtain ⟨_,d⟩ := hd
    intro mem
    rw [Payload.rows] at mem
    obtain ⟨x,_,rest⟩ := List.mem_flatMap.mp mem
    obtain ⟨_,ys,rfl⟩ := List.mem_map.mp rest
    exact congrArg (x :: ·) (ih ys)

def incoming (m : Model) (c : Case) (e : Delivery) :=
  letI : BEq Delivery := instBEqOfDecidableEq
  decide (e ∈ offered m c) || m.accepts.any fun ep =>
    let xs := rawValues e
    Payload.fits (fixedKeys m) (liveKeys c) [] (schema m ep) xs &&
      decide (message m ep xs = e)

theorem incoming_iff {m c e} : incoming m c e ↔ Incoming m c e := by
  simp only [incoming,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,Bool.and_eq_true,
    ← Payload.mem_rows,Incoming]
  apply or_congr_right
  apply exists_congr
  intro ep
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨mem,eq⟩
    obtain ⟨xs,valid,h⟩ := Payload.represented.mp mem
    exact ⟨xs,valid,by rw [h,eq]⟩
  · rintro ⟨xs,valid,rfl⟩
    have mem := (Payload.represented (fixed := fixedKeys m) (live := liveKeys c)
      (ys := Payload.canonical (fixedKeys m) (liveKeys c) (schema m ep) xs)).mpr ⟨xs,valid,rfl⟩
    rw [values_message mem]
    exact ⟨mem,rfl⟩

def permits (m : Model) (pop : Population) (pending : Option Nat) (a : Attempt) : Bool :=
  if a.index < pop.size then
    let c := pop[a.index]!
    let dt := elapsed m c a.sampled
    match pending with
    | some j => decide (a.index = j ∧ dt = 0) &&
      decide (a ∈ ((firstDue m c).map fun name => Attempt.mk a.index c (name,⟨"after",[]⟩)).toList)
    | none =>
      let t := atDelay m c dt
      match firstDue m t with
      | some name => decide (a = ⟨a.index,t,(name,⟨"after",[]⟩)⟩)
      | none => decide (a.sampled = t) && incoming m c a.input
  else false

theorem permits_iff {m pop a} : permits m pop (lock m pop) a ↔ Permitted m pop a := by
  rw [← selected_iff]
  obtain ⟨i,t,e⟩ := a
  unfold permits selected availableAt candidates
  dsimp only
  by_cases hi : i < pop.size
  · rw [Array.getElem?_eq_getElem hi,Option.getD_some,← getElem!_pos pop i hi,if_pos hi,if_pos hi]
    cases lock m pop with
    | some j => simp [forced]
    | none =>
      cases firstDue m (atDelay m pop[i]! (elapsed m pop[i]! t)) <;> simp [forced,inputs_iff,incoming_iff] <;> grind
  · simp [hi]

def dispatch (m : Model) (pop : Population) (a : Attempt) : Check (Option Batch) :=
  if permits m pop (lock m pop) a then
    batch m pop a.index a.sampled a.input
  else .error "Input not permitted in this population"

theorem dispatch_eq (m : Model) (pop : Population) (a : Attempt) :
    dispatch m pop a = if a ∈ available m pop then batch m pop a.index a.sampled a.input
      else .error "Input not permitted in this population" := by
  unfold dispatch available
  split
  · rename_i h; rw [if_pos (attempts_iff.mpr (permits_iff.mp h))]
  · rename_i h; rw [if_neg (mt (permits_iff.mpr ∘ attempts_iff.mp) h)]

theorem dispatch_iff {m pop a b} :
    dispatch m pop a = .ok (some b) ↔
      Permitted m pop a ∧ batch m pop a.index a.sampled a.input = .ok (some b) := by
  unfold dispatch
  split <;> rename_i h <;> simp [← permits_iff,h]

theorem dispatch_step {m pop a b} (ok : dispatch m pop a = .ok (some b)) :
    Step m pop b.population :=
  ⟨a,(dispatch_iff.mp ok).1,b,(dispatch_iff.mp ok).2,rfl⟩

end Host

def payloadLimit := 2048

-- Keep the measured resource with the failure until the CLI has located
-- the responsible input or assertion. The proof checker needs only the
-- success case and continues to return plain Check values.
inductive Resource where
  | fieldValues | payloads | participantRecords | horizonMs
  | configurations | configurationSlots | attempts | rowAttempts | candidateSlots
  | controlStates | controlSlots | decisions | predecessorSlots
  deriving BEq, Lean.ToJson

inductive Search where
  | explicit | zones
  deriving BEq, Lean.ToJson

structure Budget where
  search : Search := .explicit
  resource : Resource
  count : Nat
  limit : Nat
  endpoint : Option Endpoint := none
  field : Option String := none
  factors : List (String × Nat) := []

structure SearchError where
  message : String
  budget : Option Budget := none
  width : Option Nat := none
  safetyControls : Option Nat := none

abbrev SearchResult := Except SearchError

def SearchError.note (e : SearchError) (msg : String) : SearchError :=
  {e with message := e.message ++ "\n  " ++ msg}

def SearchError.exhausted (msg : String) (budget : Budget) : SearchError :=
  {message := "inconclusive: " ++ msg, budget := some budget}

-- Check the tuple count before constructing any payload product.
def payloadLimits (m : Model) (c : Case) (skipClosed : Bool) : SearchResult Unit := do
  for edit in m.edits do
    if let some j := (m.roles.lookup edit.role).get!.journal then
      let count := edit.count j (c.lookup edit.role).get!
      if count > payloadLimit then
        throw <| SearchError.exhausted s!"too many payloads for {edit.role}.{edit.kind}, {count} (limit {payloadLimit})"
          {resource := .payloads, count, limit := payloadLimit, endpoint := some (edit.role,edit.kind)}
  for ep in m.accepts do
    if skipClosed && closedPort m c ep then continue
    let fs := schema m ep
    let known := (Key.pool (fixedKeys m) (liveKeys c) 0).eraseDups.length
    let mut numbers := 1
    let mut patterns := [1]
    let mut factors := []
    for (f,d) in fs do
      match d with
      | .key =>
        -- Entry i counts prefixes with i distinct new keys. Reusing
        -- one keeps i unchanged. A fresh key increments it once.
        let reuse := patterns.mapIdx fun i n => (known + i) * n
        patterns := List.zipWith (· + ·) (reuse ++ [0]) (0 :: patterns)
      | .number lo hi =>
        let n := hi+1-lo
        if n > payloadLimit then
          throw <| SearchError.exhausted s!"too many values for {ep.1}.{ep.2}.{f}, {n} (limit {payloadLimit})"
            {resource := .fieldValues, count := n, limit := payloadLimit, endpoint := some ep, field := some f}
        numbers := numbers * n
        factors := (f,n) :: factors
      | .instant => throw {message := s!"inconclusive: unrestricted instant in {ep.1}.{ep.2}"}
      let width := numbers * patterns.sum
      if width > payloadLimit then
        if patterns.length > 1 then factors := ("key patterns",patterns.sum) :: factors
        throw <| SearchError.exhausted s!"too many payloads for {ep.1}.{ep.2}, {width} (limit {payloadLimit})"
          {resource := .payloads, count := width, limit := payloadLimit, endpoint := some ep,
           field := some f, factors := factors.reverse}

-- Bound work before constructing a population or a list of candidate
-- populations. A wide terminal row needs only the initial records.
def populationBudget (m : Model) (size : Nat) : SearchResult Unit := do
  let records := size * max 1 m.roles.length
  if records > 100000 then
    throw <| SearchError.exhausted s!"population budget, {records} participant records in {size} slots (limit 100000)"
      {resource := .participantRecords, count := records, limit := 100000}

def populationLimit (m : Model) (size : Nat) : Check Unit :=
  (populationBudget m size).mapError (·.message)

def candidateSlots := 6400000

private def limits (m : Model) (pop : Population) : SearchResult Unit := do
  if (lock m pop).isSome then return
  let mut slots := 0
  for c in pop do
    let ds := deadlines m c
    if (clockPlan m c).isNone && Clock.horizon ds > 2048 then
      throw <| SearchError.exhausted s!"timed flow sample budget, horizon {Clock.horizon ds} ms (limit 2048), timer roles {(timedRoles m).map Prod.fst}"
        {resource := .horizonMs, count := Clock.horizon ds, limit := 2048}
    payloadLimits m c true
    -- Narrow rows already fit the ordinary 100,000-attempt budget.
    if pop.size * 100000 > candidateSlots then
      let ordinary := (inputs m c (fun ep => !closedPort m c ep)).length
      for t in samples m c do
        let count := if (firstDue m t).isSome then 1 else ordinary
        slots := slots + count * pop.size
        if slots > candidateSlots then
          throw <| SearchError.exhausted s!"batch exploration budget, candidate populations exceed {candidateSlots} slots"
            {resource := .candidateSlots, count := slots, limit := candidateSlots}

private def runAttempt (m : Model) (pop : Population) (a : Attempt) :
    Check (Option (Population × String)) :=
  let e := a.input
  let args := e.2.fields.map fun (k,v) => s!"{k}={v.val []}"
  let delay := Host.elapsed m (pop[a.index]?.getD []) a.sampled
  let time := if delay == 0 then "" else s!"+{delay} ms "
  let label := s!"[{a.index+1}] {time}{e.1}.{e.2.tag}({String.intercalate "," args})"
  match batch m pop a.index a.sampled e with
  | .error msg => .error s!"{msg} at {label}"
  | .ok r => .ok (r.map (fun b => (b.population,label)))

-- A failing attempt invalidates the whole row. A refusal contributes
-- no edge. The path labels are only used by the diagnostic search.
private def searchRow (m : Model) (pop : Population) :
    SearchResult (Nat × List (Population × String)) := do
  limits m pop
  let ws := windows m pop true
  let count : Nat := (ws.map fun w => w.events.length).sum
  if count > 100000 then
    throw <| SearchError.exhausted s!"batch exploration budget, {count} attempts in one row (limit 100000)"
      {resource := .rowAttempts, count, limit := 100000}
  let results ← ((attempts ws).mapM (runAttempt m pop)).mapError fun msg => {message := msg}
  return (count,results.filterMap id)

-- Check each endpoint once on a terminal row. In particular, do not
-- replay thousands of provably refused payloads inside the kernel.
private def closed (m : Model) (pop : Population) :=
  (lock m pop).isNone && (List.range pop.size).all fun i =>
    (samples m pop[i]!).all fun t =>
      (firstDue m t).isNone && m.accepts.all (closedPort m t) &&
        (offered m pop[i]!).all (fun e => closedPort m t (e.1,e.2.tag))

def outgoing (m : Model) (pop : Population) : Check (Nat × List (Population × String)) :=
  (searchRow m pop).mapError (·.message)

-- A row with no running timers can be tested for universal refusal
-- without constructing the payload product or sampling long deadlines.
def exploreRow (m : Model) (pop : Population) : SearchResult (Nat × List (Population × String)) :=
  if m.edits.isEmpty && pop.all (fun c => (deadlines m c).isEmpty) && closed m pop then .ok (0,[])
  else searchRow m pop

private theorem closed_refuses {m pop a} (done : closed m pop) (ha : Permitted m pop a) :
    batch m pop a.index a.sampled a.input = .ok none := by
  simp only [closed,Bool.and_eq_true,Option.isNone_iff_eq_none,List.all_eq_true,List.mem_range] at done
  simp only [Permitted,done.1] at ha
  obtain ⟨hi,dt,ht,ev⟩ := ha
  have h := done.2 a.index hi a.sampled (samples_iff.mpr ⟨dt,ht⟩)
  rw [firstDue_delay,ht,h.1.1] at ev
  have refused : closedPort m a.sampled (a.input.1,a.input.2.tag) := by
    change Incoming m pop[a.index]! a.input at ev
    rcases ev with mem | ⟨ep,mem,raw,_,eq⟩
    · exact h.2 _ mem
    · rw [← eq]; exact h.1.2 ep mem
  simp [batch,refused]

def successors (m : Model) (pop : Population) : Check (List Population) :=
  if closed m pop then .ok [] else do return (← outgoing m pop).2.map Prod.fst

private theorem traversed {α β} {f : α → Check β} {xs : List α} {ys : List β} (ok : xs.mapM f = .ok ys) :
    (∀ x ∈ xs, ∃ y, f x = .ok y) ∧ (∀ y, y ∈ ys ↔ ∃ x ∈ xs, f x = .ok y) := by
  induction xs generalizing ys with
  | nil =>
    change Except.ok [] = _ at ok
    cases ok
    simp
  | cons a xs ih =>
    rw [List.mapM_cons] at ok
    cases ha : f a <;> cases ht : xs.mapM f <;>
      simp [ha,ht,Bind.bind,Except.bind,Pure.pure,Except.pure] at ok
    subst ys
    obtain ⟨total,exactly⟩ := ih ht
    simp only [List.mem_cons,exactly]
    grind

def Host.Total (m : Model) (pop : Population) :=
  ∀ a, Permitted m pop a → ∃ r, batch m pop a.index a.sampled a.input = .ok r

theorem successors_spec {m pop ys} (ok : successors m pop = .ok ys) :
    Total m pop ∧ ∀ y, y ∈ ys ↔ Step m pop y := by
  unfold successors at ok
  split at ok
  · rename_i done
    cases ok
    refine ⟨fun a ha => ⟨none,closed_refuses done ha⟩,fun y => ⟨by simp,?_⟩⟩
    rintro ⟨a,ha,_,hb,_⟩
    rw [closed_refuses done ha] at hb
    cases hb
  unfold outgoing searchRow at ok
  cases lim : limits m pop <;>
    simp [lim,Bind.bind,Except.bind,Pure.pure,Except.pure,Except.mapError] at ok
  by_cases large : 100000 < ((windows m pop true).map fun w => w.events.length).sum
  · simp [large] at ok
  cases done : (attempts (windows m pop true)).mapM (runAttempt m pop) <;>
    simp [large,done] at ok
  subst ys
  obtain ⟨total,mem⟩ := traversed done
  constructor
  · intro a ha
    by_cases h : closedPort m a.sampled (a.input.1,a.input.2.tag)
    · exact ⟨none,by simp [batch,h]⟩
    obtain ⟨z,hz⟩ := total a (explored_iff.mpr ⟨ha,h⟩)
    unfold runAttempt at hz
    cases hb : batch m pop a.index a.sampled a.input with
    | error => simp [hb] at hz
    | ok => exact ⟨_,rfl⟩
  · intro y
    simp only [List.mem_map,List.mem_filterMap,mem,explored_iff,id_eq,Step]
    constructor
    · rintro ⟨⟨z,label⟩,⟨_,⟨a,ha,ok⟩,rfl⟩,rfl⟩
      refine ⟨a,ha.1,?_⟩
      unfold runAttempt at ok
      cases hb : batch m pop a.index a.sampled a.input with
      | error => simp [hb] at ok
      | ok b =>
        cases b <;> simp [hb] at ok
        exact ⟨_,rfl,ok.1⟩
    · rintro ⟨a,ha,b,hb,rfl⟩
      unfold runAttempt
      have h : ¬closedPort m a.sampled (a.input.1,a.input.2.tag) := by
        intro h
        simp [batch,h] at hb
      exact ⟨_,⟨_,⟨a,⟨ha,h⟩,by simp only [hb]; rfl⟩,rfl⟩,rfl⟩

namespace Host

structure Exact (m : Model) (n : Nat) (nodes : List Population) (g : CTL.Graph) : Prop where
  initial : nodes[0]? = some (Flow.initial m n)
  size : nodes.length = g.length
  total : ∀ x ∈ nodes, Total m x
  edges : ∀ i x, nodes[i]? = some x →
    (∀ j ∈ Graph.row g i, j < nodes.length) ∧
    ∀ y, Step m x y ↔ ∃ j ∈ Graph.row g i, nodes[j]? = some y
  reachable : ∀ x, Reachable m n x ↔ x ∈ nodes

theorem exact_of_graph {m n nodes g}
    (h : Graph.Exact (initial m n) (successors m) nodes g) : Exact m n nodes g := by
  refine ⟨h.initial,h.size,?_,?_,?_⟩
  · intro x mem
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨_,ok,_⟩ := h.edges i x hi
    exact (successors_spec ok).1
  · intro i x hi
    obtain ⟨ys,ok,closed,edges⟩ := h.edges i x hi
    exact ⟨closed,fun y => ((successors_spec ok).2 y).symm.trans (edges y)⟩
  · intro x
    rw [← h.reachable]
    constructor
    · intro reach
      induction reach with
      | initial => exact .initial
      | next _ step ih =>
        obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ((h.reachable _).mp ih)
        obtain ⟨_,ok,_⟩ := h.edges i _ hi
        exact .next ih ok (((successors_spec ok).2 _).mpr step)
    · intro reach
      induction reach with
      | initial => exact .initial
      | next _ ok mem ih => exact .next ih (((successors_spec ok).2 _).mp mem)

end Host
end Fox.Flow
