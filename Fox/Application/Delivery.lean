import Fox.Application.Runtime

/- Acknowledgements may be lost after a successful update. Retaining
   the original receipt lets the receiver recognize a retry. -/
namespace Fox.Delivery

structure Id where
  model : String
  key : String
  revision : Nat
  position : Nat
  deriving BEq, DecidableEq, Repr, Lean.ToJson, Lean.FromJson

inductive Receipt where
  | applied
  | duplicate
  deriving BEq, Repr

-- A receipt binds the entire payload as well as its identity. Only the
-- first delivery may change receiver state. A conflict must stay pending.
def classify (prior : Option String) (payload : String) : Except String Receipt :=
  match prior with
  | none => .ok .applied
  | some raw => if raw = payload then .ok .duplicate else .error "ConflictingDelivery"

variable {S : Type}

structure Inbox (S : Type) where
  state : S
  seen : Id → Option String := fun _ => none

def accept (b : Inbox S) (id : Id) (payload : String)
    (update : S → Except String S) : Except String (Inbox S) :=
  match classify (b.seen id) payload with
  | .error reason => .error reason
  | .ok .duplicate => .ok b
  | .ok .applied => (update b.state).map fun next =>
      ⟨next,fun key => if key = id then some payload else b.seen key⟩

theorem duplicate {b : Inbox S} {id payload} (saved : b.seen id = some payload)
    (update : S → Except String S) : accept b id payload update = .ok b := by
  simp [accept,classify,saved]

theorem conflict {b : Inbox S} {id payload other} (saved : b.seen id = some payload)
    (different : payload ≠ other) (update : S → Except String S) :
    accept b id other update = .error "ConflictingDelivery" := by
  simp [accept,classify,saved,different]

theorem accepted {b next : Inbox S} {id payload update}
    (ok : accept b id payload update = .ok next) :
    next.seen id = some payload ∧
    (∀ k body, b.seen k = some body → next.seen k = some body) ∧
    (b.seen id = none → update b.state = .ok next.state) := by
  unfold accept classify at ok
  cases h : b.seen id with
  | some raw =>
    by_cases same : raw = payload
    · simp [h,same] at ok
      subst next
      simp [h,same]
    · simp [h,same] at ok
  | none =>
    cases u : update b.state <;> simp [h,u,Except.map] at ok
    cases ok
    simp
    grind

inductive Deliveries (start : Inbox S) : Inbox S → Prop where
  | initial : Deliveries start start
  | next {prior final id payload update} : Deliveries start prior →
      accept prior id payload update = .ok final → Deliveries start final

/-- Retries after any number of other deliveries still cannot reapply an
    update. No assumption about callback order or eventual delivery. -/
theorem retry {b first final : Inbox S} {id payload update}
    (ok : accept b id payload update = .ok first) (later : Deliveries first final)
    (again : S → Except String S) : accept final id payload again = .ok final := by
  apply duplicate
  induction later with
  | initial => exact (accepted ok).1
  | next _ step ih => exact (accepted step).2.1 _ _ ih

-- Within one sender and case, a request is identified by its revision
-- and position. The receiver adds a sequence number and saved state.
abbrev Request := Nat × Nat × String
abbrev Row := Nat × Nat × Nat × String × String

def request (r : Row) : Request := (r.2.1,r.2.2.1,r.2.2.2.1)

private def restore (encode : S → String) (update : S → String → Except String S)
    (s : S) (serial : Nat) : List Row → Except String S
  | [] => .ok s
  | r :: rs =>
    if r.1 ≠ serial then .error s!"invalid receipt number at {serial}" else
    match update s (request r).2.2 with
    | .error msg => .error msg
    | .ok next =>
      if encode next ≠ r.2.2.2.2 then .error s!"receiver state mismatch at {serial}"
      else restore encode update next (serial+1) rs

def reconcile (encode : S → String) (update : S → String → Except String S)
    (initial : S) (work : List Request) (delivered : Nat) (rows : List Row) : Except String S :=
  if rows.length ≠ delivered ∧ rows.length ≠ delivered + 1 then
    .error "receipt count differs from sender"
  else if rows.map request ≠ work.take rows.length then .error "receipt mismatch"
  else restore encode update initial 1 rows

private theorem restore_sound {encode update} {initial final : S} {serial rows}
    (ok : restore encode update initial serial rows = .ok final) :
    (rows.map request).foldlM (fun s w => update s w.2.2) initial = .ok final := by
  induction rows generalizing initial serial with
  | nil => exact ok
  | cons r rs ih =>
    rw [restore] at ok
    split at ok
    · contradiction
    cases h : update initial (request r).2.2 with
    | error => simp [h] at ok
    | ok next =>
      simp only [h] at ok
      split at ok
      · contradiction
      simp only [List.map_cons,List.foldlM_cons,h]
      exact ih ok

/-- After a successful comparison the receiver contains exactly one
    application per request in the sender's prefix, in order. Only the
    acknowledgement of the last request may still be in flight. -/
theorem reconcile_sound {encode update} {initial final : S} {work delivered rows}
    (ok : reconcile encode update initial work delivered rows = .ok final) :
    (rows.length = delivered ∨ rows.length = delivered + 1) ∧ rows.length ≤ work.length ∧
    rows.map request = work.take rows.length ∧
    (work.take rows.length).foldlM (fun s w => update s w.2.2) initial = .ok final := by
  unfold reconcile at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  rename_i size same
  have eq := Decidable.of_not_not same
  have len := congrArg List.length eq
  simp only [List.length_map,List.length_take] at len
  exact ⟨by omega,by omega,eq,eq ▸ restore_sound ok⟩

-- Revision one is the first accepted turn. A turn with no requests
-- still advances the revision. Positions restart at zero for each turn.
def requests {W : Type} (encode : W → String) (batches : List (List W)) : List Request :=
  (batches.zipIdx 1).flatMap fun (ws,n) =>
    ws.zipIdx.map fun (w,i) => (n,i,encode w)

theorem payloads {W : Type} (encode : W → String) (batches : List (List W)) :
    (requests encode batches).map (·.2.2) = batches.flatten.map encode := by
  have one (ws : List W) (n : Nat) :
      (ws.zipIdx.map (fun (w,i) => (n,i,encode w))).map (·.2.2) = ws.map encode := by
    simpa only [List.map_map,Function.comp_def] using
      congrArg (List.map encode) (List.zipIdx_map_fst 0 ws)
  simp only [requests,List.map_flatMap,one]
  simpa only [List.map_map,Function.comp_def,List.flatMap_def,List.map_flatten] using
    congrArg (fun x => (x.map (List.map encode)).flatten) (List.zipIdx_map_fst 1 batches)

/-- The caller compares receipts against replayed work, never a separately
    supplied request list. The conclusion covers only the observed prefix. -/
theorem reconcile_outbox {W : Type} {encode : W → String} {save update}
    {initial final : S} {outbox batches delivered rows}
    (ordered : outbox = List.flatten batches)
    (ok : reconcile save update initial (requests encode batches) delivered rows = .ok final) :
    (rows.length = delivered ∨ rows.length = delivered + 1) ∧ rows.length ≤ outbox.length ∧
    rows.map request = (requests encode batches).take rows.length ∧
    (outbox.take rows.length).foldlM (fun s w => update s (encode w)) initial = .ok final := by
  obtain ⟨count,bound,same,folded⟩ := reconcile_sound ok
  have len := congrArg List.length (payloads encode batches)
  simp only [List.length_map] at len
  refine ⟨count,by rw [ordered,← len]; exact bound,same,?_⟩
  rw [ordered,← List.foldlM_map (f := encode) (g := update),List.map_take,
    ← payloads,← List.map_take,List.foldlM_map]
  exact folded

end Fox.Delivery
