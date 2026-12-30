import Fox.Portable.Call

/- The search proposes external inputs. Replay reconstructs both sides
   independently and checks a specific difference on the last turn. -/
namespace Fox.CLI.Diff.Execution
open Lean (Json toJson)
open Portable

structure Pair where
  before : Policy
  after : Policy
  size : Nat  -- zero for an ordinary process

structure Input where
  index : Nat
  delay : Nat
  event : Json
  deriving Inhabited

structure Frame where
  saved : Json
  records : Array Json := #[]
  pending : Json := .null
  deriving Inhabited

abbrev Position := Frame × Frame

def Pair.start (p : Pair) : Position :=
  let frame : Frame := if p.size == 0 then {saved := Json.mkObj [("state",toJson "fresh")]}
    else {saved := Json.mkObj [("cases",toJson p.size),("history",.arr #[])],
          records := Array.replicate p.size (Json.mkObj [])}
  (frame,frame)

def Frame.request (f : Frame) (x : Input) : Json :=
  let row := f.saved.setObjVal! "event" x.event
  if f.records.isEmpty then
    let prior := (f.saved.getObjValD "ageMs").getNat?.toOption.getD 0
    row.setObjVal! "ageMs" (toJson (prior + x.delay))
  else
    (row.setObjVal! "case" (toJson (x.index+1))).setObjVal! "afterMs" (toJson x.delay)

private def Frame.advance (f : Frame) (x : Input) (reply : Json) : Frame :=
  if f.records.isEmpty then
    {saved := Json.mkObj (["state","fields","ageMs","stack"].map fun k => (k,reply.getObjValD k)),
     pending := reply.getObjValD "wakeInMs"}
  else
    {saved := f.saved.setObjVal! "history" (reply.getObjValD "history")
     records := f.records.set! x.index (reply.getObjValD "records")
     pending := reply.getObjValD "pendingWake"}

structure Row where
  input : Input
  left : Json
  right : Json
  a : Check Json
  b : Check Json

def evaluate (p : Pair) (s : Position) (x : Input) : Row :=
  let u := s.1.request x
  let v := s.2.request x
  ⟨x,u,v,p.before.decide u,p.after.decide v⟩

-- A common blocked flow attempt changes neither population nor time origin.
-- Once the two versions disagree about committing, their subsequent afterMs
-- values would no longer refer to the same point in the case history.
def advance (s : Position) (r : Row) : Option Position := do
  let .ok a := r.a | none
  let .ok b := r.b | none
  if !s.1.records.isEmpty then
    guard (a.getObjValD "decision" == toJson "commit" && b.getObjValD "decision" == toJson "commit")
  return (s.1.advance r.input a,s.2.advance r.input b)

def inputRow (req : Json) :=
  Json.mkObj (["case","afterMs","event"].map fun k => (k,req.getObjValD k))

-- An input can become unavailable on a deadline or when an offer changes.
-- Never treat a decoder failure, invalid history, or evaluator error as
-- evidence. Reconstruct the population and check the actual scheduling rule.
private def excluded (policy : Policy) (size : Nat) (req : Json) : Bool :=
  match policy with
  | .flow p =>
    match (req.getObjValD "history").getArr? with
    | .error _ => false
    | .ok rows =>
      match Linked.replay p size rows, Linked.decode p size (inputRow req) with
      | .ok pop, .ok x =>
        if x.index ≥ pop.size then false else
        let lock := Flow.Host.lock p.model pop
        (lock.isSome && x.delay != 0) ||
          !Flow.Host.permits p.model pop lock (Linked.representative p.model pop x)
      | _,_ => false
  | _ => false

-- Even a blocked attempt counts as a successful submission. An excluded
-- input has a valid prefix and payload but cannot give either outcome.
def Unavailable (policy : Policy) (size : Nat) (req : Json) : Prop :=
  ∃ p rows pop x, policy = .flow p ∧ (req.getObjValD "history").getArr? = .ok rows ∧
    Linked.replay p size rows = .ok pop ∧ Linked.decode p size (inputRow req) = .ok x ∧
    x.index < pop.size ∧ ∀ b, Linked.submit p.model pop x ≠ .ok b

private theorem excluded_sound {policy size req} (h : excluded policy size req) :
    Unavailable policy size req := by
  unfold excluded at h
  split at h <;> try contradiction
  rename_i p
  split at h <;> try contradiction
  rename_i rows hr
  split at h <;> try contradiction
  rename_i pop x hs hx
  split at h <;> try contradiction
  rename_i bound
  refine ⟨p,rows,pop,x,rfl,hr,hs,hx,Nat.lt_of_not_ge bound,?_⟩
  intro b ok
  obtain ⟨_,timing,allowed,_⟩ := Linked.admitted ok
  have yes := Flow.Host.permits_iff.mpr allowed
  simp only [yes, Bool.not_true, Bool.or_false, Bool.and_eq_true, bne_iff_ne] at h
  exact h.2 (timing h.1)

private def fields (j : Json) (names : List String) : String :=
  (Json.arr (names.map j.getObjValD).toArray).compress

-- Ignore the input history, metadata and source identity. Keep ordered work
-- distinct from a decision, a wake hint and other visible saved data.
def difference (p : Pair) (r : Row) : Option String :=
  match r.a,r.b with
  | .error _,.ok _ => if excluded p.before p.size r.left then some "availability" else none
  | .ok _,.error _ => if excluded p.after p.size r.right then some "availability" else none
  | .ok a,.ok b => Id.run do
    let differs := fun names => fields a names != fields b names
    if differs ["requests"] then return some "work"
    if differs ["decision","reason"] then return some "decision"
    if differs ["finished"] then return some "completion"
    if differs ["pendingWake"] then return some "priority"
    if differs ["answers","state","fields","stack","states"] then return some "record"
    if differs ["wakeInMs","ageMs"] then return some "clock"
    if differs ["records"] then
      let strip := fun j : Json => ((j.getObjValD "records").getObj?.toOption.map
        (fun t => t.toList.map (fun (n,v) => (n,fields v ["state","fields","stack","credits"]))))
      return some (if strip a == strip b then "clock" else "record")
    return none
  | _,_ => none

theorem availability_sound {p r} (h : difference p r = some "availability") :
    (Unavailable p.before p.size r.left ∧ r.b.isOk) ∨
    (Unavailable p.after p.size r.right ∧ r.a.isOk) := by
  cases ha : r.a <;> cases hb : r.b <;> simp [difference,ha,hb,Id.run] at h
  · exact Or.inl ⟨excluded_sound h,rfl⟩
  · exact Or.inr ⟨excluded_sound h,rfl⟩
  · repeat' first | contradiction | split at h

theorem different_replies {p r k} (h : difference p r = some k) : r.a ≠ r.b := by
  intro same
  unfold difference at h
  rw [same] at h
  cases hb : r.b <;> simp [hb,Id.run] at h

-- The prefix and last input are separate so a witness is always nonempty.
def replay (p : Pair) (s : Position) (path : List Input) (last : Input) :
    Option (List Row × Row) := do
  match path with
  | [] =>
    let r := evaluate p s last
    guard (difference p r).isSome
    return ([],r)
  | x :: xs =>
    let r := evaluate p s x
    let t ← advance s r
    let (steps,final) ← replay p t xs last
    return (r :: steps,final)

-- Every prefix step consists of real calls to both prepared policies.
-- Each next frame comes from the respective preceding reply.
inductive Run (p : Pair) : Position → List Input → Input → List Row → Row → Prop where
  | last {s x} : (evaluate p s x).a ≠ (evaluate p s x).b →
      Run p s [] x [] (evaluate p s x)
  | step {s t x xs y rows final} : advance s (evaluate p s x) = some t →
      Run p t xs y rows final → Run p s (x :: xs) y (evaluate p s x :: rows) final

theorem replay_sound {p s xs y rows final}
    (ok : replay p s xs y = some (rows,final)) :
    Run p s xs y rows final ∧ final.a ≠ final.b := by
  induction xs generalizing s rows with
  | nil =>
    simp only [replay,guard,Bind.bind,Option.bind,Pure.pure] at ok
    cases h : difference p (evaluate p s y) <;> simp [h] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact ⟨.last (different_replies h),different_replies h⟩
  | cons x xs ih =>
    cases h : advance s (evaluate p s x) with
    | none => simp [replay,h] at ok
    | some t =>
      cases path : replay p t xs y with
      | none => simp [replay,h,path] at ok
      | some pair =>
        obtain ⟨rs,out⟩ := pair
        simp [replay,h,path] at ok
        obtain ⟨rfl,rfl⟩ := ok
        have rest := ih path
        exact ⟨.step h rest.1,rest.2⟩

end Fox.CLI.Diff.Execution
