import Fox.CLI.Decision.Provenance
import Fox.CLI.Decision.Reply

namespace Fox.CLI.Reply
open Recorded

variable {p : DecisionPolicy} {keys : Keys} {t u : Batch}

private theorem restore {s} (ok : Checked p) (faithful : Codec.Faithful keys)
    (state : State p.program keys s) : Restorable p keys s := by
  obtain ⟨_,decl,row,inv⟩ := state
  exact ⟨_,decl,(ok.layout.states _ (Table.mem_of_lookup decl)).1,
    aligned ok faithful decl row (List.Subset.refl _),inv⟩

private theorem append {answers a} (ok : Checked p) (old : Outputs p keys answers)
    (next : ∀ s ws, a = Result.commit s ws → State p.program keys s ∧
      ∀ w ∈ ws, Writable p keys p.program.sinks w) : Outputs p keys (answers ++ [a]) := by
  constructor
  · intro s ws mem
    rw [List.mem_append,List.mem_singleton] at mem
    rcases mem with prev | eq
    · exact old.1 _ _ prev
    obtain ⟨_,decl,row,_⟩ := (next s ws eq.symm).1
    exact writable decl (ok.layout.states _ (Table.mem_of_lookup decl)).1 row
  · intro w mem
    simp only [List.flatMap_append,List.flatMap_singleton,List.mem_append] at mem
    rcases mem with prev | work
    · exact old.2 _ prev
    cases a with
    | reject => contradiction
    | commit => exact (next _ _ rfl).2 _ work

-- The old invariant is read from the stored state, and the new one
-- must survive removal of the event and previous state.
private theorem commit {s e x ws} (ok : Checked p)
    (prior : State p.program keys s) (event : Event p.program keys e)
    (answer : p.program.Answers s e (.commit x ws)) :
    State p.program keys x ∧ ∀ w ∈ ws, Writable p keys p.program.sinks w := by
  have step := (decideStep_correct _ ok.correct ..).mpr answer
  obtain ⟨r,route,meets⟩ := execution_meets ok.correct step
  obtain ⟨fs,a,decl,_,typed,result⟩ := ok.routing.selected step
  obtain ⟨_,before,state,inv⟩ := prior
  cases Option.some.inj (decl.symm.trans before)
  have env := List.rel_append (bindings "state" state) (bindings "event" event)
  have post := (meets.2.2 x ws rfl).1
  rw [(route_labels route).1] at post
  have held := post ((invariant ok decl state).mpr inv)
  cases a with
  | reject => contradiction
  | commit t work =>
    cases result
    obtain ⟨_,target,row⟩ := produced ok env typed.1 meets.1.1
      (fun x mem => (ok.layout.states x mem).1)
    refine ⟨⟨_,target,row,(invariant ok target row).mp held⟩,?_⟩
    intro w mem
    have fits := meets.1.2 w mem
    obtain ⟨item,member,rfl⟩ := List.mem_map.mp mem
    obtain ⟨_,sink,fields⟩ := produced ok env (typed.2 item member) fits ok.layout.sinks
    exact writable sink (ok.layout.sinks _ (Table.mem_of_lookup sink)) fields

private def Preserved (p : DecisionPolicy) (keys : Keys) (t : Batch) :=
  Saved p keys t.frame ∧ Outputs p keys t.answers

private theorem action {now e} (ok : Checked p) (prior : Preserved p keys t)
    (event : Event p.program keys e) (act : Conformance.Action p.program t now e u) :
    Preserved p keys u := by
  obtain ⟨a,answer,rfl⟩ := act
  cases a with
  | reject => exact ⟨prior.1,append ok prior.2 (by simp)⟩
  | commit x ws =>
    have result := commit ok prior.1.1 event answer
    refine ⟨⟨result.1,?_⟩,append ok prior.2 ?_⟩
    · obtain ⟨r,route,_⟩ := answer
      simp only [applyResult,route,Except.toOption,Option.map_some,Option.getD_some]
      split
      · rename_i rev
        intro s mem
        rcases List.mem_cons.mp mem with rfl | old
        · refine ⟨?_,prior.1.1⟩
          rw [ok.machine]
          exact ok.layout.undo.resolve_right (fun h => Bool.noConfusion (rev.symm.trans (h r (route_mem route))))
        · exact prior.1.2 _ old
      · simp
    · rintro _ _ eq
      cases eq
      exact result

private theorem preserve {frame age input} (ok : Checked p) (prior : Saved p keys frame)
    (event : ∀ e, input = .event e → Event p.program keys e)
    (turn : Conformance.Allows p.program {frame} age input u) : Preserved p keys u := by
  obtain ⟨t,due,respond⟩ := turn
  have start : Preserved p keys ⟨frame,0,[]⟩ := ⟨prior,by simp [Outputs]⟩
  have expired : Preserved p keys t := by
    unfold Conformance.DueFirst at due
    split at due
    · exact action ok start (by simp [Event,ok.layout.internal,Row]) due
    · exact due.symm ▸ start
  cases input with
  | wake => exact (show u = t from respond).symm ▸ expired
  | event e => exact action ok expired (event e rfl) respond.2
  | undo =>
    obtain ⟨_,rfl⟩ := respond
    cases stack : t.frame.stack with
    | nil =>
      simp only [Fox.undo,stack]
      exact ⟨expired.1,append ok expired.2 (by simp)⟩
    | cons s rest =>
      have old := expired.1.2
      rw [stack] at old
      have popped := (old s List.mem_cons_self).2
      simp only [Fox.undo,stack]
      refine ⟨⟨popped,fun r h => old _ (List.mem_cons_of_mem _ h)⟩,append ok expired.2 ?_⟩
      rintro _ _ eq
      cases eq
      exact ⟨popped,by simp⟩

theorem Checked.turn {data frame prior event e age} (ok : Checked p)
    (read : FrameData.decode data p = .ok (frame,prior))
    (message : p.decoder.read prior event = .ok e)
    (run : Runtime.turn p.machine {frame} age e.input = some t) :
    Ready p e.keys t.frame ∧ Outputs p e.keys t.answers := by
  obtain ⟨faithful,initial⟩ := saved read
  obtain ⟨more,input⟩ := Reply.input message
  rw [ok.machine] at run
  have result := preserve ok (initial.extend more) input
    ((Conformance.turn_iff ok.correct ..).mp run)
  have keys := (EventDecoder.declared message).keys faithful
  exact ⟨⟨restore ok keys result.1.1,
    fun r mem => ⟨(result.1.2 r mem).1,restore ok keys (result.1.2 r mem).2⟩⟩,result.2⟩

-- A decoded request and an allowed source turn suffice. No hypothesis
-- about the answer, undo stack, key table or renderer is needed.
theorem Checked.decide {raw q} (ok : Checked p) (read : decodeTurn p raw = .ok q)
    (source : Conformance.Allows p.program {frame := q.frame} q.age q.input t) :
    ∃ j, CLI.decide p false raw = .ok j ∧ Printed p q.keys t q.age q.bounds j := by
  obtain ⟨_,_,_,_,frame,_,event⟩ := decoded read
  have run := (Conformance.turn_iff ok.correct ..).mpr source
  rw [← ok.machine] at run
  obtain ⟨ready,outputs⟩ := ok.turn frame event run
  obtain ⟨j,written,printed⟩ := render (q := q) (t := t) ready outputs
  exact ⟨j,by simp [CLI.decide,decideTurn,read,run,written,Bind.bind,Except.bind]; rfl,printed⟩

end Fox.CLI.Reply
