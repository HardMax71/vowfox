import Fox.CLI.Diff.Exact
import Fox.Migration.Timing

/- A migration may rename the saved state. Comparing the two JSON replies
   directly would mistake such a rename for a change in behaviour. Read
   each public request at its own policy, then compare the mapped turns. -/
namespace Fox.CLI.LiveTrace
open Lean (toJson Json)
open Fox.Equivalence Fox.Migration FrameMap Diff.Execution

deriving instance DecidableEq for Runtime.Input

abbrev Turn := Runtime.Turn Record Record
abbrev Delivery := Nat × Nat × Ordinary.Event

-- Relate the exact request and reply to both the typed call and the
-- decision interface. No assumption about a generic JSON round trip.
structure Call (p : DecisionPolicy) (s : Ordinary.State) (now : Nat) (e : Ordinary.Event)
    (req out : Json) (t : Turn) : Prop where
  decoded : ∃ q, decodeTurn p req = .ok q ∧ q.frame = s ∧ q.age = now ∧
    q.input = e ∧ q.bounds = none
  typed : Ordinary.call p.machine s (now,e) = some (Ordinary.observe t)
  decided : decideTurn p false req = .ok (out,t)

structure Seen (p : DecisionPolicy) (s : Ordinary.State) (now : Nat) (req : Json) where
  input : Ordinary.Event
  reply : Json
  turn : Turn
  valid : Call p s now input req reply turn

def inspect (p : DecisionPolicy) (s : Ordinary.State) (now : Nat) (req : Json) :
    Check (Seen p s now req) := do
  match read : decodeTurn p req with
  | .error msg => throw msg
  | .ok q =>
    if fit : q.frame = s ∧ q.age = now ∧ q.bounds.isNone then
      match run : Runtime.turn p.machine {frame := q.frame} q.age q.input with
      | none => throw "Invalid decision input."
      | some t =>
        match write : renderTurn p false q t with
        | .error msg => throw msg
        | .ok out =>
          return ⟨q.input,out,t,⟨⟨q,read,fit.1,fit.2.1,rfl,Option.isNone_iff_eq_none.mp fit.2.2⟩,
            by simp [Ordinary.call,← fit.1,← fit.2.1,run],
            -- Rewrite the actual calls in order. Simplifying the whole
            -- match regenerates the reply proof's congruence theorem.
            by
              unfold decideTurn
              rw [read]
              dsimp only [Bind.bind,Except.bind]
              rw [run]
              dsimp only
              rw [write]
              rfl⟩⟩
    else throw "Request changed the expected frame or age."

def row (x : Input) (l r u v : Json) (why : String) : Json :=
  Json.mkObj [("afterMs",toJson x.delay),("event",x.event),
    ("beforeRequest",l),("afterRequest",r),("beforeReply",u),("afterReply",v),
    ("difference",toJson why)]

def wire (pos : Position) (x : Input) (u v : Json) : Row :=
  ⟨x,pos.1.request x,pos.2.request x,.ok u,.ok v⟩

def sameDeadline (a b : DecisionPolicy) (f : Map) (s : Ordinary.State) :=
  a.machine.delay s.current = b.machine.delay (f s.current)

instance (a b f s) : Decidable (sameDeadline a b f s) := by unfold sameDeadline; infer_instance

-- The old and new requests come from the respective previous replies.
-- The two decoders must recover the same event, even for an undo or wake.
inductive Trace (a b : DecisionPolicy) (f : Map) :
    Ordinary.State → Nat → Position → List Delivery → List Json → String → Prop where
  | deadline {s age pos} (different : ¬ sameDeadline a b f s) :
      Trace a b f s age pos [] [] "deadline"
  | changed {s age pos e u v l r} {x : Input} (timers : sameDeadline a b f s)
      (left : Call a s (age+x.delay) e (pos.1.request x) u l)
      (right : Call b (Simulation.frame f s) (age+x.delay) e (pos.2.request x) v r)
      (different : project f (Ordinary.observe l) ≠ Ordinary.observe r) :
      Trace a b f s age pos [(x.delay,age+x.delay,e)]
        [row x (pos.1.request x) (pos.2.request x) u v "mapped turn"] "mapped turn"
  | step {s age pos e u v l r next ds rows why} {x : Input} (timers : sameDeadline a b f s)
      (left : Call a s (age+x.delay) e (pos.1.request x) u l)
      (right : Call b (Simulation.frame f s) (age+x.delay) e (pos.2.request x) v r)
      (same : project f (Ordinary.observe l) = Ordinary.observe r)
      (advanced : advance pos (wire pos x u v) = some next)
      (tail : Trace a b f l.frame (age+x.delay-l.entered) next ds rows why) :
      Trace a b f s age pos ((x.delay,age+x.delay,e)::ds)
        (row x (pos.1.request x) (pos.2.request x) u v
          (if sameDeadline a b f l.frame then "none" else "deadline") :: rows) why

inductive Result (a b : DecisionPolicy) (f : Map) (s : Ordinary.State) (age : Nat)
    (pos : Position) where
  | pending (wake : Option Nat)
  | found (ds : List Delivery) (rows : List Json) (why : String)
      (valid : Trace a b f s age pos ds rows why)

def replay (a b : DecisionPolicy) (f : Map) (s : Ordinary.State) (age : Nat)
    (pos : Position) (inputs : List Input) : Check (Result a b f s age pos) := do
  if timers : sameDeadline a b f s then
    match inputs with
    | [] => return .pending pos.1.pending.getNat?.toOption
    | x::xs =>
      let now := age+x.delay
      let l ← inspect a s now (pos.1.request x)
      let r ← inspect b (Simulation.frame f s) now (pos.2.request x)
      if event : l.input = r.input then
        have right := event.symm ▸ r.valid
        let d := (x.delay,now,l.input)
        let showRow := row x (pos.1.request x) (pos.2.request x) l.reply r.reply
        if same : project f (Ordinary.observe l.turn) = Ordinary.observe r.turn then
          match advanced : advance pos (wire pos x l.reply r.reply) with
          | none => throw "Cannot advance replay."
          | some next =>
            match ← replay a b f l.turn.frame (now-l.turn.entered) next xs with
            | .pending wake => return .pending wake
            | .found ds rows why ok =>
              let reason := if sameDeadline a b f l.turn.frame then "none" else "deadline"
              return .found (d::ds) (showRow reason :: rows) why
                (.step timers l.valid right same advanced ok)
        else
          return .found [d] [showRow "mapped turn"] "mapped turn"
            (.changed timers l.valid right same)
      else throw "The two policies decoded different events."
  else return .found [] [] "deadline" (.deadline timers)

-- A mismatch at the saved state has no public calls. Keep the two
-- initial deadlines visible in that case.
def report (a b : DecisionPolicy) (f : Map) (s : Ordinary.State)
    (rows : List Json) (why : String) : Json :=
  let items := [("steps",Json.arr rows.toArray),("difference",toJson why)]
  if rows.isEmpty then Json.mkObj (items ++
    [("beforeMs",toJson (a.machine.delay s.current)),("afterMs",toJson (b.machine.delay (f s.current)))])
  else Json.mkObj items

def steps (j : Json) := ((j.getObjValD "steps").getArr?.toOption.getD #[]).toList

theorem report_fields (a b f s rows why) :
    steps (report a b f s rows why) = rows ∧
    (report a b f s rows why).getObjVal? "difference" = .ok (toJson why) := by
  unfold report
  split <;> exact ⟨List.toList_toArray,rfl⟩

def Published (a b : DecisionPolicy) (f : Map) (s : Ordinary.State) (age : Nat)
    (pos : Position) (ds : List Delivery) (j : Json) :=
  ∃ why, Trace a b f s age pos ds (steps j) why ∧
    j.getObjVal? "difference" = .ok (toJson why)

-- A proposal may separate the policies before its final event. In that
-- case its full schedule is not evidence for the shorter report.
def confirm {a b : DecisionPolicy} {f s age pos} (expected : List Delivery)
    (result : Result a b f s age pos) :
    Option {j : Json // Published a b f s age pos expected j} :=
  match result with
  | .pending _ => none
  | .found ds rows why h =>
    if same : ds = expected then
      let info := report_fields a b f s rows why
      some ⟨report a b f s rows why,why,by rw [info.1,← same]; exact h,info.2⟩
    else none

def timed (a b : DecisionPolicy) {f s age r path} (pos : Position)
    (ev : Timing.Evidence r a.machine b.machine f s age path) :
    Option Json := do
  let inputs ← ev.deliveries.mapM fun (dt,_,e) => do
    let event ← Diff.Exact.ordinaryEvent a e
    return Input.mk 0 dt event
  return (← confirm ev.deliveries (← (replay a b f s age pos inputs).toOption)).val

-- Delay reading the wire snapshot until there is a feasible typed
-- difference. An unavailable snapshot is a replay failure.
def schedule (a b : DecisionPolicy) (f : Map) (s : Ordinary.State) (age : Nat)
    (r : ClockWindow.Range) (path : Distinguish.Word) (start : Unit → Check Position) :
    Except Timing.Failure Json := do
  let waits ← Timing.propose r a.machine s age path
  let some ev := Timing.verify r a.machine b.machine f s age path waits | throw .replay
  let .ok pos := start () | throw .replay
  let some witness := timed a b pos ev | throw .replay
  return witness

end Fox.CLI.LiveTrace
