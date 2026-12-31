import Fox.CLI.Diff.Exact
import Fox.Migration.Timing
import Fox.Portable.OrdinaryProof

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

theorem Call.prepared {p s now e req out t} (h : Call p s now e req out t)
    (runtime : p.machine = p.program.runtime) :
    (Portable.Policy.ordinary {p with machine := Prepared.machine p.program}).decide req =
      .ok out := by
  rw [Portable.ordinary_eq]
  have same : {p with machine := p.program.runtime} = p := by rw [← runtime]
  rw [same]
  simp [CLI.decide,h.decided,Except.map]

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
            by simp [decideTurn,read,run,write,Bind.bind,Except.bind,Pure.pure,Except.pure]⟩⟩
    else throw "Request changed the expected frame or age."

def row (x : Input) (l r u v : Json) (why : String) : Json :=
  Json.mkObj [("afterMs",toJson x.delay),("event",x.event),
    ("beforeRequest",l),("afterRequest",r),("beforeReply",u),("afterReply",v),
    ("difference",toJson why)]

-- Read the report with the same field accessors an independent
-- consumer uses. In particular the two requests need not be equal.
theorem fields (x : Input) (l r u v : Json) (why : String) :
    let j := row x l r u v why
    j.getObjVal? "afterMs" = .ok (toJson x.delay) ∧
    j.getObjVal? "event" = .ok x.event ∧
    j.getObjVal? "beforeRequest" = .ok l ∧ j.getObjVal? "afterRequest" = .ok r ∧
    j.getObjVal? "beforeReply" = .ok u ∧ j.getObjVal? "afterReply" = .ok v ∧
    j.getObjVal? "difference" = .ok (toJson why) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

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

theorem Trace.separates {a b f s age pos ds rows why}
    (h : Trace a b f s age pos ds rows why) :
    Distinguish.separates a.machine b.machine f s age (ds.map Prod.snd) := by
  induction h with
  | deadline ne => simpa [Distinguish.separates,sameDeadline] using ne
  | changed _ l r ne => simp [Distinguish.separates,l.typed,r.typed,ne]
  | step _ l r same _ _ ih =>
    simp only [List.map_cons,Distinguish.separates,Nat.not_lt_of_ge (Nat.le_add_right _ _),
      ite_false,l.typed,r.typed,same,ite_true]
    exact ih

theorem Trace.refutes {a b f s age pos ds rows why}
    (h : Trace a b f s age pos ds rows why) :
    ¬ Safe a.machine b.machine f (fun _ => True) s :=
  Distinguish.refutes h.separates

theorem Trace.delays {a b f s age pos ds rows why}
    (h : Trace a b f s age pos ds rows why) :
    rows.map (fun j => (j.getObjValD "afterMs").getNat?) =
      ds.map (fun d => .ok d.1) := by
  induction h with
  | deadline => rfl
  | changed => rfl
  | step _ _ _ _ _ _ ih =>
    rw [List.map_cons,List.map_cons,ih]
    rfl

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

-- Read the printed requests with each real decoder. A malformed entry
-- stays in place as an error instead of being silently dropped.
def read (p : DecisionPolicy) (side : String) (j : Json) : Check Delivery := do
  let dt ← (← j.getObjVal? "afterMs").getNat?
  let q ← decodeTurn p (← j.getObjVal? (side ++ "Request"))
  return (dt,q.age,q.input)

def Answers (p : DecisionPolicy) (side : String) (j : Json) : Prop :=
  ∃ req out, j.getObjVal? (side ++ "Request") = .ok req ∧
    j.getObjVal? (side ++ "Reply") = .ok out ∧
    (Portable.Policy.ordinary {p with machine := Prepared.machine p.program}).decide req = .ok out

-- A source correctness proof is an additional premise. Diagnostic
-- search alone cannot supply it.
theorem Answers.conforms {p side j} (h : Answers p side j)
    (correct : Fox.Correct p.program) (runtime : p.machine = p.program.runtime) :
    ∃ req out, j.getObjVal? (side ++ "Request") = .ok req ∧
      j.getObjVal? (side ++ "Reply") = .ok out ∧
      Portable.OrdinaryProof.Agrees p false req out := by
  obtain ⟨req,out,l,r,hit⟩ := h
  rw [Portable.ordinary_eq] at hit
  have same : {p with machine := p.program.runtime} = p := by rw [← runtime]
  rw [same] at hit
  exact ⟨req,out,l,r,(Portable.OrdinaryProof.decide_iff correct runtime false req out).mp hit⟩

theorem Trace.requests {a b f s age pos ds rows why} (h : Trace a b f s age pos ds rows why) :
    rows.map (read a "before") = ds.map Except.ok ∧
    rows.map (read b "after") = ds.map Except.ok := by
  have one {x : Input} {l r u v why age e s t m n}
      (left : Call a s (age+x.delay) e l u m)
      (right : Call b t (age+x.delay) e r v n) :
      read a "before" (row x l r u v why) = .ok (x.delay,age+x.delay,e) ∧
      read b "after" (row x l r u v why) = .ok (x.delay,age+x.delay,e) := by
    obtain ⟨q,hq,_,hq',hq'',_⟩ := left.decoded
    obtain ⟨z,hz,_,hz',hz'',_⟩ := right.decoded
    obtain ⟨dt,_,before,after,_⟩ := fields x l r u v why
    have d : (toJson x.delay).getNat? = .ok x.delay := rfl
    simp [read,dt,d,before,after,hq,hq',hq'',hz,hz',hz'',Bind.bind,Except.bind,Pure.pure,Except.pure]
  induction h with
  | deadline => exact ⟨rfl,rfl⟩
  | changed _ l r _ =>
    obtain ⟨hl,hr⟩ := one (why := "mapped turn") l r
    simp only [List.map_cons,List.map_nil,hl,hr,and_self]
  | step _ l r _ _ _ ih =>
    simp only [List.map_cons,ih.1,ih.2,List.cons.injEq,and_true]
    exact one l r

theorem Trace.answers {a b f s age pos ds rows why} (h : Trace a b f s age pos ds rows why)
    (old : a.machine = a.program.runtime) (new : b.machine = b.program.runtime) :
    ∀ j ∈ rows, Answers a "before" j ∧ Answers b "after" j := by
  have one {x l r u v why age e s t m n}
      (left : Call a s age e l u m) (right : Call b t age e r v n) :
      Answers a "before" (row x l r u v why) ∧ Answers b "after" (row x l r u v why) := by
    obtain ⟨_,_,hl,hr,hu,hv,_⟩ := fields x l r u v why
    exact ⟨⟨l,u,hl,hu,left.prepared old⟩,⟨r,v,hr,hv,right.prepared new⟩⟩
  induction h with
  | deadline => simp
  | changed _ l r _ => simp only [List.forall_mem_singleton]; exact one l r
  | step _ l r _ _ _ ih => exact List.forall_mem_cons.mpr ⟨one l r,ih⟩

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

-- This statement concerns the JSON object returned to the caller.
-- The two prepared decisions are for the same source programs as the
-- migration models. Nothing here assumes correctness of the search.
theorem timed_sound {a b : DecisionPolicy} {f s age r path pos}
    {ev : Timing.Evidence r a.machine b.machine f s age path} {out}
    (ok : timed a b pos ev = some out)
    (old : a.machine = a.program.runtime) (new : b.machine = b.program.runtime) :
    let rows := steps out
    rows.map (read a "before") = ev.deliveries.map Except.ok ∧
    rows.map (read b "after") = ev.deliveries.map Except.ok ∧
    rows.map (fun j => (j.getObjValD "afterMs").getNat?) = ev.waits.map Except.ok ∧
    (∀ j ∈ rows, Answers a "before" j ∧ Answers b "after" j) ∧
    (∀ dt ∈ ev.waits.tail, r.low ≤ dt ∧ dt ≤ r.high) ∧
    Timing.Follows a.machine s age path ev.waits ev.word ∧
    ev.word.map Prod.snd = path.map Prod.snd ∧
    ¬ Safe a.machine b.machine f (fun _ => True) s := by
  simp only [timed,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,_,out,_,rfl⟩ := ok
  obtain ⟨_,h,_⟩ := out.property
  refine ⟨h.requests.1,h.requests.2,?_,h.answers old new,
    ev.sound.1,ev.sound.2.1,ev.complete.2.2,h.refutes⟩
  rw [h.delays,← ev.complete.1,List.map_map]
  rfl

end Fox.CLI.LiveTrace
