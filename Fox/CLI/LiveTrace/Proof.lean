import Fox.CLI.JsonObject
import Fox.CLI.LiveTrace
import Fox.Portable.OrdinaryProof

namespace Fox.CLI.LiveTrace
open Lean (toJson Json)
open Fox.Equivalence Fox.Migration FrameMap Diff.Execution

theorem Call.prepared {p s now e req out t} (h : Call p s now e req out t)
    (runtime : p.machine = p.program.runtime) :
    (Portable.Policy.ordinary {p with machine := Prepared.machine p.program}).decide req =
      .ok out := by
  rw [Portable.ordinary_eq]
  have same : {p with machine := p.program.runtime} = p := by rw [← runtime]
  rw [same]
  simp [CLI.decide,h.decided,Except.map]

-- Read the report with the same field accessors an independent
-- consumer uses. In particular the two requests need not be equal.
theorem fields (x : Input) (l r u v : Json) (why : String) :
    let j := row x l r u v why
    j.getObjVal? "afterMs" = .ok (toJson x.delay) ∧
    j.getObjVal? "event" = .ok x.event ∧
    j.getObjVal? "beforeRequest" = .ok l ∧ j.getObjVal? "afterRequest" = .ok r ∧
    j.getObjVal? "beforeReply" = .ok u ∧ j.getObjVal? "afterReply" = .ok v ∧
    j.getObjVal? "difference" = .ok (toJson why) := by
  have h : JsonObject.Reads (row x l r u v why) _ := JsonObject.fromList _
  exact ⟨h.found rfl,h.found rfl,h.found rfl,h.found rfl,h.found rfl,h.found rfl,h.found rfl⟩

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
  have delay (x l r u v why) :
      ((row x l r u v why).getObjValD "afterMs").getNat? = .ok x.delay := by
    rw [Json.getObjValD,(fields x l r u v why).1]
    rfl
  induction h with
  | deadline => rfl
  | changed => simp only [List.map_cons,List.map_nil,delay]
  | step _ _ _ _ _ _ ih => simp only [List.map_cons,delay,ih]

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

-- This statement concerns the JSON object returned to the caller.
-- The two prepared decisions are for the same source programs as the
-- migration models. Nothing here assumes correctness of the search.
structure Exact {a b : DecisionPolicy} {f s age r path} (pos : Position)
    (ev : Timing.Evidence r a.machine b.machine f s age path) (out : Json) : Prop where
  published : Published a b f s age pos ev.deliveries out
  before : (steps out).map (read a "before") = ev.deliveries.map Except.ok
  after : (steps out).map (read b "after") = ev.deliveries.map Except.ok
  delays : (steps out).map (fun j => (j.getObjValD "afterMs").getNat?) = ev.waits.map Except.ok
  replies : ∀ j ∈ steps out, Answers a "before" j ∧ Answers b "after" j
  gaps : ∀ dt ∈ ev.waits.tail, r.low ≤ dt ∧ dt ≤ r.high
  follows : Timing.Follows a.machine s age path ev.waits ev.word
  events : ev.word.map Prod.snd = path.map Prod.snd
  refutes : ¬ Safe a.machine b.machine f (fun _ => True) s

theorem timed_sound {a b : DecisionPolicy} {f s age r path pos}
    {ev : Timing.Evidence r a.machine b.machine f s age path} {out}
    (ok : timed a b pos ev = some out)
    (old : a.machine = a.program.runtime) (new : b.machine = b.program.runtime) :
    Exact (a := a) (b := b) pos ev out := by
  simp only [timed,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,_,out,_,rfl⟩ := ok
  obtain ⟨_,h,_⟩ := out.property
  refine ⟨out.property,h.requests.1,h.requests.2,?_,h.answers old new,
    ev.sound.1,ev.sound.2.1,ev.complete.2.2,h.refutes⟩
  rw [h.delays,← ev.complete.1,List.map_map]
  rfl

private theorem waits_eq {r a b f s age path ds ev}
    (ok : Timing.verify r a b f s age path ds = some ev) : ev.waits = ds := by
  unfold Timing.verify at ok
  split at ok
  · cases h : Timing.replay a s age path ds with
    | none => simp [h] at ok
    | some w =>
      simp only [h,Bind.bind,Option.bind] at ok
      split at ok <;> cases ok
      rfl
  · contradiction

theorem schedule_sound {a b : DecisionPolicy} {f s age r path start out}
    (ok : schedule a b f s age r path start = .ok out)
    (old : a.machine = a.program.runtime) (new : b.machine = b.program.runtime) :
    ∃ (t : Nat → Nat) (pos : Position) (ev : Timing.Evidence r a.machine b.machine f s age path),
      start () = .ok pos ∧ t 0 = 0 ∧ Timing.Fits r a.machine t s age 0 path ∧
      ev.waits = ((List.range path.length).map fun i => t (i+1) - t i) ∧
      Exact (a := a) (b := b) pos ev out := by
  unfold schedule at ok
  cases h : Timing.propose r a.machine s age path with
  | error => simp [h,Bind.bind,Except.bind] at ok
  | ok waits =>
    simp only [h,Bind.bind,Except.bind] at ok
    split at ok
    · rename_i ev hit
      split at ok
      · rename_i pos start_ok
        split at ok
        · rename_i j done
          cases ok
          obtain ⟨t,zero,fits,deltas⟩ := Timing.propose_sound h
          exact ⟨t,pos,ev,start_ok,zero,fits,(waits_eq hit).trans deltas,timed_sound done old new⟩
        · cases ok
      · cases ok
    · cases ok

theorem schedule_impossible {a b : DecisionPolicy} {f s age r path start}
    (no : schedule a b f s age r path start = .error .noSchedule) (t : Nat → Nat) :
    ¬ Timing.Fits r a.machine t s age 0 path := by
  unfold schedule at no
  cases h : Timing.propose r a.machine s age path with
  | error why =>
    simp [h,Bind.bind,Except.bind] at no
    cases no
    exact Timing.noSchedule h t
  | ok waits =>
    simp only [h,Bind.bind,Except.bind] at no
    repeat' first | split at no | cases no

end Fox.CLI.LiveTrace
