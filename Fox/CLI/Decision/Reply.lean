import Fox.CLI.JsonObject
import Fox.CLI.Decision.Fields

namespace Fox.CLI.Reply
open Lean (Json toJson)
open Recorded
open JsonObject

variable {p : DecisionPolicy} {keys : Keys} {schema : Schema} {r : Record}

def Ready (p : DecisionPolicy) (keys : Keys) (frame : Frame Record) : Prop :=
  Restorable p keys frame.current ∧
  ∀ r ∈ frame.stack, p.machine.canUndo ∧ Restorable p keys r

abbrev stored (p : DecisionPolicy) (keys : Keys) :=
  recordOf p.program p.types keys p.program.states "state"

abbrev request (p : DecisionPolicy) (keys : Keys) :=
  recordOf p.program p.types keys p.program.sinks "port"

private theorem stack {rs : List Record}
    (ok : ∀ r ∈ rs, p.machine.canUndo ∧ Restorable p keys r) (seen : Keys) (acc : Array Record) :
    ∃ js now, rs.mapM (stored p keys) = .ok js ∧
      forIn js (seen,acc) (FrameData.restore p) = .ok (now,acc ++ rs.toArray) := by
  induction rs generalizing seen acc with
  | nil => exact ⟨[],seen,rfl,by simp; rfl⟩
  | cons r rs ih =>
    obtain ⟨enabled,ready⟩ := ok r List.mem_cons_self
    obtain ⟨j,encoded,read⟩ := ready.fields
    obtain ⟨more,loaded⟩ := read seen s!"$.stack[{acc.size}]"
    let row := Json.mkObj [("state",toJson r.tag),("fields",j)]
    have printed : stored p keys r = .ok row := by
      unfold stored recordOf
      rw [encoded]; rfl
    have step : FrameData.restore p row (seen,acc) = .ok (.yield (more,acc.push r)) := by
      unfold FrameData.restore
      simp only [enabled,↓reduceIte]
      change (do
        let (prev,ks) ← stateOf p.program p.types seen r.tag j s!"$.stack[{acc.size}]"
        pure (ForInStep.yield (ks,acc.push prev)) : Check _) = _
      rw [loaded]; rfl
    obtain ⟨js,now,wrote,rest⟩ := ih (fun x mem => ok _ (List.mem_cons_of_mem _ mem)) more (acc.push r)
    refine ⟨row :: js,now,by rw [List.mapM_cons,printed,wrote]; rfl,?_⟩
    rw [List.forIn_cons,step]
    simp [Bind.bind,Except.bind,rest]

theorem Ready.save {s : Frame Record} (h : Ready p keys s) :
    ∃ fields js now, encodeFields p.program p.types p.program.states keys s.current = .ok fields ∧
      s.stack.mapM (stored p keys) = .ok js ∧
      FrameData.decode ⟨s.current.tag,fields,js.toArray⟩ p = .ok (s,now) := by
  obtain ⟨j,encoded,read⟩ := h.1.fields
  obtain ⟨more,loaded⟩ := read [] "$"
  obtain ⟨js,now,wrote,rest⟩ := stack h.2 more #[]
  refine ⟨j,js,now,encoded,wrote,?_⟩
  have loop : forIn js.toArray (more,#[]) (FrameData.restore p) = .ok (now,s.stack.toArray) := by
    rw [← Array.forIn_toList]
    simpa using rest
  unfold FrameData.decode
  simp [loaded,loop,Bind.bind,Except.bind]; rfl

def Clock (raw : Json) (delay : Option Nat) (age : Nat) : Option ClockWindow.Range → Prop
  | none => readAs raw "ageMs" = .ok age ∧
      raw.getObjVal? "wakeInMs" = .ok (toJson (delay.map (fun d => d + 1 - age)))
  | some r => raw.getObjVal? "ageRangeMs" = .ok (rangeJson r) ∧
      raw.getObjVal? "wakeInRangeMs" = .ok (toJson (delay.map (fun d => rangeJson (r.remaining d))))

def Status (raw : Json) : Option Answer → Prop
  | none => raw.getObjVal? "decision" = .ok (.str "idle")
  | some (.commit ..) => raw.getObjVal? "decision" = .ok (.str "commit")
  | some (.reject code) => raw.getObjVal? "decision" = .ok (.str "reject") ∧
      raw.getObjVal? "reason" = .ok (.str code)

private def decorate (body : Json) (why : Option Json) : Json :=
  match why with
  | none => body
  | some detail => body.setObjVal! "explanations" detail


private theorem fallback_of {j f} (h : Reads j f) {k x} (ok : f k = some x)
    {α} [Lean.FromJson α] (d : α) : fallback j k d = Lean.fromJson? x := by
  have found := h.found ok
  obtain ⟨t,rfl,wf,read⟩ := h
  have has : t.contains k = true := by rw [Std.TreeMap.Raw.contains_eq_isSome_getElem? wf,read,ok]; rfl
  simp [fallback,readAs,Json.getObj?,has,found,Bind.bind,Except.bind,Pure.pure,Except.pure]

private theorem data_of {j f} (h : Reads j f) {state fields stack}
    (a : f "state" = some (.str state)) (b : f "fields" = some fields)
    (c : f "stack" = some (.arr stack)) : frameData j = .ok ⟨state,fields,stack⟩ := by
  unfold frameData readAs
  rw [h.found a,fallback_of h b,fallback_of h c]
  change (do
    let xs ← stack.mapM (fun x => pure (id x))
    return FrameData.mk state fields xs : Check FrameData) = _
  rw [Array.mapM_pure,Array.map_id]; rfl

private theorem nat_of {j f} (h : Reads j f) {k} {n : Nat}
    (ok : f k = some (toJson n)) : readAs j k = .ok n := by
  unfold readAs
  rw [h.found ok]; rfl

private def extra (f : Lookup) (why : Option Json) :=
  fun k => if compare "explanations" k = .eq then why.or (f k) else f k

private theorem decorated (xs : List (String × Json)) (why : Option Json) :
    Reads (decorate (Json.mkObj xs) why) (extra (xs.foldl JsonObject.insert (fun _ => none)) why) := by
  cases why
  · have eq (f : Lookup) : extra f none = f := by funext k; simp [extra,Option.or]
    rw [eq]; exact fromList xs
  · exact (fromList xs).set _ _

private theorem view (last : Option Answer) (state : String) (fields : Json) (stack rows work : List Json)
    (delay : Option Nat) (age : Nat) (bounds : Option ClockWindow.Range) (why : Option Json) :
    let raw := decorate (Json.mkObj (replyMembers last state fields stack rows work delay age bounds)) why
    frameData raw = .ok ⟨state,fields,stack.toArray⟩ ∧ Status raw last ∧ Clock raw delay age bounds ∧
      raw.getObjVal? "answers" = .ok (.arr rows.toArray) ∧
      raw.getObjVal? "requests" = .ok (.arr work.toArray) := by
  have h := decorated (replyMembers last state fields stack rows work delay age bounds) why
  dsimp only
  generalize decorate _ why = raw at h ⊢
  unfold replyMembers at h
  dsimp only at h
  rw [List.foldl_append,List.foldl_append] at h
  refine ⟨data_of h rfl rfl rfl,?_,?_,h.found rfl,h.found rfl⟩
  · rcases last with _ | (_ | _) <;> cases bounds <;>
      first | exact h.found rfl | exact ⟨h.found rfl,h.found rfl⟩
  · cases bounds
    · exact ⟨nat_of h rfl,h.found rfl⟩
    · exact ⟨h.found rfl,h.found rfl⟩

abbrev Batch := Runtime.Turn Record Record

def Outputs (p : DecisionPolicy) (keys : Keys) (answers : List Answer) : Prop :=
  (∀ s ws, Result.commit s ws ∈ answers → Writable p keys p.program.states s) ∧
  ∀ w ∈ answers.flatMap Result.work, Writable p keys p.program.sinks w

private theorem Writable.record (ok : Writable p keys schema r) (kind : String) :
    ∃ j, recordOf p.program p.types keys schema kind r = .ok j := by
  obtain ⟨j,h⟩ := writable_iff.mpr ok
  exact ⟨_,by unfold recordOf encodeFields; rw [h]; rfl⟩

private theorem Outputs.encode {answers} (h : Outputs p keys answers) :
    ∃ rows work, answers.mapM (answerJson p keys) = .ok rows ∧
      (answers.flatMap Result.work).mapM (request p keys) = .ok work := by
  obtain ⟨work,printed⟩ := (map_ok_iff (xs := answers.flatMap Result.work) (f := request p keys)).mpr
    (fun w hw => (h.2 w hw).record "port")
  suffices ∃ rows, answers.mapM (answerJson p keys) = .ok rows by
    obtain ⟨rows,done⟩ := this
    exact ⟨rows,work,done,printed⟩
  apply map_ok_iff.mpr
  rintro (code | ⟨s,ws⟩) mem
  · exact ⟨_,rfl⟩
  · obtain ⟨next,wrote⟩ := (h.1 s ws mem).record "state"
    obtain ⟨jobs,out⟩ := (map_ok_iff (xs := ws) (f := request p keys)).mpr
      (fun w hw => (h.2 w (List.mem_flatMap.mpr ⟨_,mem,hw⟩)).record "port")
    unfold request at out
    simp [answerJson,wrote,out,Bind.bind,Except.bind,Pure.pure,Except.pure]

structure Printed (p : DecisionPolicy) (keys : Keys) (t : Batch) (age : Nat)
    (bounds : Option ClockWindow.Range) (raw : Json) : Prop where
  saved : ∃ data now, frameData raw = .ok data ∧ data.decode p = .ok (t.frame,now)
  status : Status raw t.answers.getLast?
  clock : Clock raw (p.machine.delay t.frame.current) (age - t.entered) (bounds.map (·.after t.entered))
  answers : ∃ rows, t.answers.mapM (answerJson p keys) = .ok rows ∧
    raw.getObjVal? "answers" = .ok (.arr rows.toArray)
  requests : ∃ work, (t.answers.flatMap Result.work).mapM (request p keys) = .ok work ∧
    raw.getObjVal? "requests" = .ok (.arr work.toArray)

variable {q : DecodedTurn p} {t : Batch} {raw : Json}

private theorem body (frame : Ready p q.keys t.frame) (outputs : Outputs p q.keys t.answers) :
    ∃ j, replyJson p q.keys t.answers t.frame (q.age - t.entered)
        (q.bounds.map (·.after t.entered)) = .ok j ∧
      ∀ why, Printed p q.keys t q.age q.bounds (decorate j why) := by
  obtain ⟨fields,js,now,wrote,stacked,decoded⟩ := frame.save
  obtain ⟨rows,work,answers,requests⟩ := outputs.encode
  unfold stored at stacked
  unfold request at requests
  unfold replyJson
  dsimp only
  rw [answers,wrote,stacked,requests]
  refine ⟨_,rfl,fun why => ?_⟩
  obtain ⟨saved,status,clock,a,r⟩ := view t.answers.getLast? t.frame.current.tag fields js rows work
    (p.machine.delay t.frame.current) (q.age - t.entered) (q.bounds.map (·.after t.entered)) why
  exact ⟨⟨_,now,saved,decoded⟩,status,clock,⟨rows,answers,a⟩,⟨work,requests,r⟩⟩

theorem render (frame : Ready p q.keys t.frame) (outputs : Outputs p q.keys t.answers) :
    ∃ j, renderTurn p false q t = .ok j ∧ Printed p q.keys t q.age q.bounds j := by
  obtain ⟨j,written,h⟩ := body frame outputs
  exact ⟨j,by unfold renderTurn; dsimp only; rw [written]; rfl,h none⟩


private theorem record_writable {kind j}
    (ok : recordOf p.program p.types keys schema kind r = .ok j) :
    Writable p keys schema r := by
  unfold recordOf at ok
  obtain ⟨_,wrote,_⟩ := Check.bind_ok ok
  exact writable_iff.mp ⟨_,wrote⟩

private theorem encoded {explain} (ok : renderTurn p explain q t = .ok raw) :
    (∀ s ∈ t.frame.current :: t.frame.stack, Writable p q.keys p.program.states s) ∧
      Outputs p q.keys t.answers := by
  unfold renderTurn at ok
  obtain ⟨_,reply,_⟩ := Check.bind_ok ok
  unfold replyJson at reply
  obtain ⟨_,rows,reply⟩ := Check.bind_ok reply
  obtain ⟨_,current,reply⟩ := Check.bind_ok reply
  obtain ⟨_,saved,reply⟩ := Check.bind_ok reply
  obtain ⟨_,work,_⟩ := Check.bind_ok reply
  refine ⟨?_,?_,?_⟩
  · intro s mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact writable_iff.mp ⟨_,current⟩
    obtain ⟨_,wrote⟩ := (Check.traversed saved).1 _ rest
    exact record_writable wrote
  · intro s ws mem
    obtain ⟨_,wrote⟩ := (Check.traversed rows).1 _ mem
    unfold answerJson at wrote
    obtain ⟨_,state,_⟩ := Check.bind_ok wrote
    exact record_writable state
  · intro w mem
    obtain ⟨_,wrote⟩ := (Check.traversed work).1 _ mem
    exact record_writable wrote

-- Rendering a reply and being able to resume it are different properties.
theorem render_iff :
    (∃ j, renderTurn p false q t = .ok j) ↔
      (∀ s ∈ t.frame.current :: t.frame.stack, Writable p q.keys p.program.states s) ∧
      Outputs p q.keys t.answers := by
  constructor
  · rintro ⟨_,ok⟩
    exact encoded ok
  rintro ⟨states,outputs⟩
  obtain ⟨rows,work,answers,requests⟩ := outputs.encode
  obtain ⟨_,current⟩ := writable_iff.mpr (states _ List.mem_cons_self)
  obtain ⟨_,saved⟩ := (map_ok_iff (xs := t.frame.stack) (f := stored p q.keys)).mpr
    (fun s mem => (states s (List.mem_cons_of_mem _ mem)).record "state")
  unfold stored at saved
  unfold request at requests
  unfold renderTurn replyJson encodeFields
  dsimp only
  rw [answers,current,saved,requests]
  exact ⟨_,rfl⟩

theorem printed {explain} (frame : Ready p q.keys t.frame)
    (ok : renderTurn p explain q t = .ok raw) : Printed p q.keys t q.age q.bounds raw := by
  obtain ⟨j,written,h⟩ := body frame (encoded ok).2
  unfold renderTurn at ok
  dsimp only at ok
  rw [written] at ok
  cases explain
  · cases ok; exact h none
  · simp only [Bind.bind,Except.bind,↓reduceIte] at ok
    split at ok
    · contradiction
    · rename_i why _
      cases ok; exact h (some why)

end Fox.CLI.Reply
