import Fox.CLI.Decision.Reply
import Fox.CLI.LiveLayout.Public

namespace Fox.CLI.LiveLayout
open Lean (toJson Json)
open Recorded Fox.Migration Fox.Equivalence FrameMap

-- The two clauses on the caller's side are the saved frame and the
-- transient outputs. The latter can contain extra keys used only by work.
def Encodable (p : DecisionPolicy) (keys : Keys) (t : Turn) : Prop :=
  Reply.Ready (runtime p) keys t.frame ∧ Reply.Outputs (runtime p) keys t.answers

theorem packed_reply {p : DecisionPolicy} {s data keys event e t} {age : Nat}
    (saved : FrameData.decode data (runtime p) = .ok (s,keys))
    (read : (runtime p).decoder.read [] event = .ok e)
    (run : Runtime.turn p.program.runtime {frame := s} age e.input = some t)
    (enc : Encodable p (e.keys ++ keys) t) :
    ∃ j, (packed p).decide (data.request age event) false = .ok j ∧
      Reply.Printed (runtime p) (e.keys ++ keys) t age none j := by
  let q := exactTurn (runtime p) s age (e.withKeys keys)
  obtain ⟨j,done,ok⟩ := Reply.render (q := q) (t := t) enc.1 enc.2
  refine ⟨j,?_,ok⟩
  rw [packed_turn saved,EventDecoder.append _ keys,read]
  simp only [Except.map,Bind.bind,Except.bind,DecodedEvent.withKeys,run,output]
  exact done

-- One ordinary reply. The saved age and the next request are connected
-- even when the last answer was a refusal after an expiry.
theorem resume {p : DecisionPolicy} {keys t age raw}
    (h : Reply.Printed (runtime p) keys t age none raw) :
    readAs raw "ageMs" = .ok (age - t.entered) ∧
    ∃ data now, frameData raw = .ok data ∧ Codec.Faithful now ∧
      ∀ (gap : Nat) (event : Json) (explain : Bool),
        let elapsed := age - t.entered + gap
        (packed p).decide (data.request elapsed event) explain = (do
          let e ← (runtime p).decoder.read now event
          output p explain t.frame elapsed e
            (Runtime.turn p.program.runtime {frame := t.frame} elapsed e.input)) := by
  obtain ⟨data,now,got,read⟩ := h.saved
  exact ⟨h.clock.1,data,now,got,frame_keys read,fun _ _ _ => packed_turn read _ _ _⟩

-- The conclusion is again Related. Reapply the same theorem after adding
-- any elapsed time to the common returned age, with fresh key tables.
theorem Related.step {a b : DecisionPolicy} {f : Map} {s : Ordinary.State}
    {l r : FrameData} {lk rk : Keys} {age : Nat} {event e t}
    (h : Related a b f s l r lk rk) (read : (runtime a).decoder.read [] event = .ok e)
    (run : Runtime.turn a.program.runtime {frame := s} age e.input = some t)
    (old : Encodable a (e.keys ++ lk) t)
    (new : Encodable b (e.keys ++ rk) (Simulation.batch f t)) :
    ∃ x y, (packed a).decide (l.request age event) false = .ok x ∧
      (packed b).decide (r.request age event) false = .ok y ∧
      Reply.Printed (runtime a) (e.keys ++ lk) t age none x ∧
      Reply.Printed (runtime b) (e.keys ++ rk) (Simulation.batch f t) age none y ∧
      readAs x "ageMs" = .ok (age - t.entered) ∧ readAs y "ageMs" = .ok (age - t.entered) ∧
      ∃ left right ks js, frameData x = .ok left ∧ frameData y = .ok right ∧
        Related a b f t.frame left right ks js := by
  obtain ⟨mapped,future⟩ := h.next read run
  obtain ⟨x,prior,u⟩ := packed_reply h.prior read run old
  obtain ⟨y,current,v⟩ := packed_reply h.current (by rw [← DecisionPolicy.decoder_eq h.same]; exact read) mapped new
  obtain ⟨left,ks,leftData,leftSaved⟩ := u.saved
  obtain ⟨right,js,rightData,rightSaved⟩ := v.saved
  exact ⟨x,y,prior,current,u,v,u.clock.1,v.clock.1,left,right,ks,js,leftData,rightData,
    h.same,leftSaved,rightSaved,future⟩

end Fox.CLI.LiveLayout
