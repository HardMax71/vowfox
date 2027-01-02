import Fox.CLI.LiveLayout.Proof
import Fox.CLI.Decision.Proof

namespace Fox.CLI.LiveLayout
open Lean (toJson Json)
open Recorded Fox.Migration Fox.Migration.Cohort Fox.Migration.Review Fox.Equivalence FrameMap

-- The finite proof is quantified over an enumeration. Its membership
-- premise follows from reading a real event, without a sample of payloads.
theorem Inputs.decoded {p : DecisionPolicy} (scope : Inputs p.program) {event keys e}
    (ok : (runtime p).decoder.read keys event = .ok e) :
    scope.allows e.input ∨ (e.input = .undo ∧ p.program.runtime.canUndo = false) := by
  obtain ⟨name,fields,_,read,kind⟩ := EventDecoder.declared ok
  rcases kind with ⟨_,wake⟩ | ⟨_,undo⟩ | ⟨nw,nu,external,ordinary⟩
  · rw [wake]; exact .inl scope.wake
  · rw [undo]
    cases enabled : p.program.runtime.canUndo with
    | false => exact .inr ⟨rfl,rfl⟩
    | true => exact .inl (scope.undo enabled)
  left
  rw [ordinary]
  obtain ⟨fs,_,vs,port,_,_,values,result⟩ := Codec.read_iff.mp read
  have found : p.program.events.lookup name = some fs := by
    change List.lookup name (("wake",[]) :: ("undo",[]) :: p.program.events) = _ at port
    simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr nw,beq_eq_false_iff_ne.mpr nu] using port
  obtain ⟨l,r,parts,_⟩ := List.lookup_eq_some_iff.mp found
  have mem : (name,fs) ∈ p.program.events := by rw [parts]; simp
  rw [(Prod.mk.inj result).1]
  cases scope with
  | all => trivial
  | finite es checked =>
    have fin : Equivalence.finite (Ordinary.schema p.program fs) := by
      unfold Diff.Exact.alphabet at checked
      obtain ⟨⟨⟩,seen,_⟩ := Check.bind_ok checked
      exact Diff.Exact.finite_of_checkAlphabet seen _
        (List.mem_filterMap.mpr ⟨_,mem,by simp [external]⟩)
    have valid := Codec.Reads.valid (m := p.program) (types := p.types) values fin
    have message := Diff.Exact.alphabet_covers checked mem external valid
    simpa only [Inputs.allows,Ordinary.message,List.zipWith_map_right,Codec.arguments] using message

private theorem disabled {m : Ordinary.Model} (no : m.canUndo = false) (s : Ordinary.State) (age : Nat) :
    Runtime.turn m {frame := s} age .undo = none := by
  unfold Runtime.turn
  cases Runtime.expire m {frame := s} age <;> simp [no,guard]

private theorem turns {a b : Ordinary.Model} {s f allowed}
    (safe : Safe a b f allowed s) (undo : a.canUndo = b.canUndo) {e}
    (covered : allowed e ∨ (e = .undo ∧ a.canUndo = false)) (age : Nat) :
    Runtime.turn b {frame := Simulation.frame f s} age e =
      (Runtime.turn a {frame := s} age e).map (Simulation.batch f) := by
  rcases covered with admitted | ⟨rfl,no⟩
  case inr => rw [disabled no,disabled (undo.symm.trans no)]; rfl
  obtain ⟨_,start,step⟩ := safe
  have same := ((step _ start).2 (age,e) admitted).1
  apply (Option.map_inj_right (f := Ordinary.observe) ?_).mp
  · rw [Option.map_map]
    unfold Ordinary.call at same
    rw [Option.map_map] at same
    exact same
  · rintro ⟨u,i,l⟩ ⟨v,j,r⟩ eq
    simpa [Ordinary.observe,and_comm,and_assoc,and_left_comm] using eq

-- Compare the two public decisions up to their own renderers. In
-- particular, the second decision may have different state field names.
def packed (p : DecisionPolicy) : Portable.Policy :=
  .ordinary ⟨p.program,p.root,p.types,Prepared.machine p.program⟩

-- Source conformance also applies to the general request format, with
-- age ranges and optional explanations. It needs a correct source program.
theorem packed_conforms {p : DecisionPolicy} {raw reply explain}
    (correct : Correct p.program) (ok : (packed p).decide raw explain = .ok reply) :
    ∃ (q : DecodedTurn (runtime p)) (t : Conformance.Batch), Decoded (runtime p) raw q ∧ Codec.Faithful q.keys ∧
      Conformance.Allows p.program {frame := q.frame} q.age q.input t ∧
      Portable.OrdinaryProof.Uniform q t ∧ renderTurn (runtime p) explain q t = .ok reply := by
  unfold packed at ok
  rw [Portable.ordinary_eq] at ok
  have agrees := (Portable.OrdinaryProof.decide_iff (p := runtime p) correct rfl explain raw reply).mp ok
  obtain ⟨q,t,read,allowed,uniform,render⟩ := agrees
  exact ⟨q,t,decoded read,(decoded read).faithful,allowed,uniform,render⟩

abbrev Turn := Runtime.Turn Record Record

def output (p : DecisionPolicy) (explain : Bool) (s : Ordinary.State)
    (age : Nat) (e : DecodedEvent) : Option Turn → Check Json
  | none => .error "invalid decision input"
  | some t => renderTurn (runtime p) explain (exactTurn (runtime p) s age e) t

theorem packed_turn {p data s keys} (saved : FrameData.decode data (runtime p) = .ok (s,keys))
    (age : Nat) (event : Json) (explain : Bool) :
    (packed p).decide (data.request age event) explain = (do
      let e ← (runtime p).decoder.read keys event
      output p explain s age e (Runtime.turn p.program.runtime {frame := s} age e.input)) := by
  unfold packed
  rw [Portable.ordinary_eq]
  change CLI.decide (runtime p) _ _ = _
  unfold CLI.decide decideTurn
  rw [FrameData.resume saved]
  cases h : (runtime p).decoder.read keys event with
  | error why => rfl
  | ok e =>
    cases t : Runtime.turn p.program.runtime {frame := s} age e.input with
    | none => simp [Bind.bind,Except.bind,Except.map,output,exactTurn,runtime,t]; rfl
    | some turn =>
      cases r : renderTurn (runtime p) explain (exactTurn (runtime p) s age e) turn <;>
        simp [Bind.bind,Except.bind,Except.map,Pure.pure,Except.pure,output,exactTurn,runtime,t] at r ⊢ <;>
        rw [r]


-- Neither request needs to be assumed successful. Even if a renderer
-- cannot print a value, the equality still identifies the attempted turn.
def Paired (a b : DecisionPolicy) (f : Map) (s : Stored) (left right : FrameData) : Prop :=
  ∀ (age : Nat) (event : Json),
    let l := left.request age event
    let r := right.request age event
    (∃ why, decodeTurn (runtime a) l = .error why ∧ decodeTurn (runtime b) r = .error why ∧
      ∀ explain, (packed a).decide l explain = .error why ∧ (packed b).decide r explain = .error why) ∨
    ∃ e, Declared (runtime a).decoder s.keys event e ∧ Codec.Faithful e.keys ∧
      decodeTurn (runtime a) l = .ok (exactTurn (runtime a) s.frame age e) ∧
      decodeTurn (runtime b) r = .ok (exactTurn (runtime b) (Simulation.frame f s.frame) age e) ∧
      let t := Runtime.turn a.program.runtime {frame := s.frame} age e.input
      Runtime.turn b.program.runtime {frame := Simulation.frame f s.frame} age e.input =
        t.map (Simulation.batch f) ∧
      ∀ explain, (packed a).decide l explain = output a explain s.frame age e t ∧
        (packed b).decide r explain =
          output b explain (Simulation.frame f s.frame) age e (t.map (Simulation.batch f))

theorem paired {a b : DecisionPolicy} {left right : FrameData} {s : Stored} {f}
    {inputs : Inputs a.program}
    (same : (runtime a).signature = (runtime b).signature)
    (prior : left.decode (runtime a) = .ok (s.frame,s.keys))
    (current : right.decode (runtime b) = .ok (Simulation.frame f s.frame,s.keys))
    (safe : Safe a.program.runtime b.program.runtime f inputs.allows s.frame) :
    Paired a b f s left right := by
  intro age event
  have eq := DecisionPolicy.decoder_eq same
  dsimp only
  rw [left.resume prior,right.resume current,← eq]
  cases h : (runtime a).decoder.read s.keys event with
  | error why =>
    refine .inl ⟨why,rfl,rfl,fun explain => ?_⟩
    rw [packed_turn prior,packed_turn current,← eq,h]
    exact ⟨rfl,rfl⟩
  | ok e =>
    have read := EventDecoder.declared h
    have mapped := turns safe (InputSignature.mk.inj same).2.2.2 (inputs.decoded (p := a) h) age
    refine .inr ⟨e,read,read.keys (frame_keys prior),rfl,rfl,mapped,fun explain => ?_⟩
    rw [packed_turn prior,packed_turn current,← eq,h]
    simp only [Bind.bind,Except.bind,mapped,and_self]

-- Unlike the initial export, a subsequent call can rebuild different
-- key lists on the two sides. Decoding the event never consults them.
structure Related (a b : DecisionPolicy) (f : Map) (s : Ordinary.State)
    (left right : FrameData) (lk rk : Keys) : Prop where
  same : (runtime a).signature = (runtime b).signature
  prior : left.decode (runtime a) = .ok (s,lk)
  current : right.decode (runtime b) = .ok (Simulation.frame f s,rk)
  future : ∃ scope : Inputs a.program, Safe a.program.runtime b.program.runtime f scope.allows s

-- Connect the two raw JSON rows to these calls. The source row comes
-- from the current export and the target row from the printed replacement.
def Resumes (a b : DecisionPolicy) (q : LiveReview.Request) (o : LiveReview.Offer) : Prop :=
  ∃ (rows : Table Json) (f : Map),
    replacement o.replacement = .ok rows ∧ (rows.map Prod.fst).Perm q.ids ∧
    ∀ id ∈ q.ids, ∃ (inputs : List Json) (entry saved item : Json) (s : Stored) (left right : FrameData),
      readAs q.current "rows" = .ok (inputs : List Json) ∧ entry ∈ inputs ∧
      readAs entry "caseId" = .ok id ∧
      entry.getObjVal? "saved" = .ok saved ∧ rows.lookup id = some item ∧
      read (runtime a) saved = .ok s ∧ read (runtime b) item = .ok (move f s) ∧
      frameData saved = .ok left ∧ frameData item = .ok right ∧ Paired a b f s left right ∧
      Related a b f s.frame left right s.keys s.keys

theorem Released.resumes {a b : DecisionPolicy} {q prior current mapping rules o}
    (same : (runtime a).signature = (runtime b).signature)
    (h : Released (runtime a) (runtime b) q prior current mapping rules o) :
    Resumes a b q o := by
  obtain ⟨_,_,_,_,_,rows,f,_,inputs,readBack,_,ids,each⟩ := h
  refine ⟨rows,f,readBack,ids,?_⟩
  intro id mem
  obtain ⟨row,item,_,_,_,found,ok⟩ := each id mem
  have both : Supplied (runtime a) q.current id row ∧
      read (runtime b) item = .ok (move f row.root) ∧
      Safe a.program.runtime b.program.runtime f inputs.allows row.root.frame := by
    cases rules with
    | none => exact ok
    | some rs => exact ⟨ok.1.source,ok.1.target,ok.1.future⟩
  obtain ⟨⟨xs,entry,saved,array,here,name,source,_,old⟩,new,safe⟩ := both
  have l := (read_valid old).1
  have r := (read_valid new).1
  unfold decodeFrame at l r
  obtain ⟨left,oldData,priorRead⟩ := Check.bind_ok l
  obtain ⟨right,newData,nextRead⟩ := Check.bind_ok r
  exact ⟨xs,entry,saved,item,row.root,left,right,array,here,name,source,found,
    old,new,oldData,newData,paired (s := row.root) (inputs := inputs) same priorRead nextRead safe,
    ⟨same,priorRead,nextRead,inputs,safe⟩⟩

theorem eligible_calls {left right : Report} {raw source compared file}
    (v : LiveReview.Verdict (Approved (.inl left) (.inl right) raw source))
    (visible : LiveReview.Eligible ((v.result compared).command "migrate" file)) :
    ∃ o q a b, LiveReview.Printed ((v.result compared).command "migrate" file) o ∧
      LiveReview.request raw = .ok q ∧ prepareDecision left = .ok a ∧ prepareDecision right = .ok b ∧
      Resumes a b q o := by
  obtain ⟨o,q,a,b,_,_,_,_,sent,req,x,y,_,_,_,_,same,_,done⟩ := eligible v visible
  exact ⟨o,q,a,b,sent,req,x,y,done.resumes same⟩

variable {a b : DecisionPolicy} {f : Map} {s : Ordinary.State} {l r : FrameData} {lk rk : Keys}
    {age : Nat} {event : Json} {e : DecodedEvent} {t : Turn}

theorem Related.turns (h : Related a b f s l r lk rk)
    (read : (runtime a).decoder.read [] event = .ok e) (age : Nat) :
    Runtime.turn b.program.runtime {frame := Simulation.frame f s} age e.input =
      (Runtime.turn a.program.runtime {frame := s} age e.input).map (Simulation.batch f) := by
  obtain ⟨scope,safe⟩ := h.future
  exact LiveLayout.turns safe (InputSignature.mk.inj h.same).2.2.2 (scope.decoded (p := a) read) age

theorem Related.next (h : Related a b f s l r lk rk)
    (read : (runtime a).decoder.read [] event = .ok e)
    (run : Runtime.turn a.program.runtime {frame := s} age e.input = some t) :
    Runtime.turn b.program.runtime {frame := Simulation.frame f s} age e.input =
        some (Simulation.batch f t) ∧
      ∃ scope : Inputs a.program, Safe a.program.runtime b.program.runtime f scope.allows t.frame := by
  obtain ⟨scope,safe⟩ := h.future
  have allowed := scope.decoded (p := a) read
  have mapped := h.turns read age
  rw [run] at mapped
  refine ⟨mapped,scope,?_⟩
  rcases allowed with ok | ⟨undo,no⟩
  · obtain ⟨rel,start,step⟩ := safe
    exact ⟨rel,((step _ start).2 (age,e.input) ok).2 _ _ (by
      unfold Ordinary.call
      rw [run]; rfl),step⟩
  · rw [undo,disabled no] at run
    contradiction

theorem Related.invalid (h : Related a b f s l r lk rk)
    {why} (fail : (runtime a).decoder.read [] event = .error why) (age : Nat) (explain : Bool) :
    (packed a).decide (l.request age event) explain = .error why ∧
    (packed b).decide (r.request age event) explain = .error why := by
  rw [packed_turn h.prior,packed_turn h.current,← DecisionPolicy.decoder_eq h.same,
    EventDecoder.append _ lk,EventDecoder.append _ rk,fail]
  exact ⟨rfl,rfl⟩

end Fox.CLI.LiveLayout
