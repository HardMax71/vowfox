import Fox.Recorded.Fields.Proof
import Fox.Portable.OrdinaryProof

namespace Fox.CLI
open Lean (Json toJson)
open Recorded

-- The equality is between decoders, so it also covers unknown ports,
-- bad scales and other cases with no successful typed input.
theorem DecisionPolicy.decoder_eq {a b : DecisionPolicy} (same : a.signature = b.signature) :
    a.decoder = b.decoder := by
  obtain ⟨dom,lit,ports,_⟩ := InputSignature.mk.inj same
  have formats : (codec a.types a.program).format = (codec b.types b.program).format := by
    funext ty
    exact (Codec.lookup_literal a.types ty).trans
      ((congrArg (List.lookup ty) lit).trans (Codec.lookup_literal b.types ty).symm)
  unfold DecisionPolicy.decoder codec
  rw [dom,ports]
  exact congrArg (fun fmt => EventDecoder.mk ⟨_,fmt⟩ _) formats

private theorem state_keys {m types keys name fields path out}
    (ok : stateOf m types keys name fields path = .ok out)
    (prior : Codec.Faithful keys) : Codec.Faithful out.2 := by
  unfold stateOf at ok
  split at ok
  · obtain ⟨pair,read,ok⟩ := Check.bind_ok ok
    split at ok
    · cases ok
      unfold decodeFields messageAt at read
      exact Codec.faithful read prior
    · contradiction
  · contradiction

private theorem preserve {α β} {step : α → β → Check (ForInStep β)} {xs : List α}
    {start finish : β} (ok : forIn xs start step = .ok finish) (P : β → Prop) (h : P start)
    (next : ∀ a b t, P b → step a b = .ok t → P t.value) : P finish := by
  induction xs generalizing start with
  | nil => cases ok; exact h
  | cons a xs ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨t,run,ok⟩ := Check.bind_ok ok
    have post := next _ _ _ h run
    cases t with
    | done b => cases ok; exact post
    | yield b => exact ih ok post

theorem frame_keys {p data out} (ok : FrameData.decode data p = .ok out) :
    Codec.Faithful out.2 := by
  cases p
  unfold FrameData.decode at ok
  obtain ⟨⟨s,seen⟩,current,ok⟩ := Check.bind_ok ok
  obtain ⟨⟨_,_⟩,loop,ok⟩ := Check.bind_ok ok
  cases ok
  rw [← Array.forIn_toList] at loop
  apply preserve loop (fun pair => Codec.Faithful pair.1) (state_keys current (by simp [Codec.Faithful]))
  intro saved b t prior step
  dsimp only [FrameData.restore] at step
  split at step
  · obtain ⟨_,_,step⟩ := Check.bind_ok step
    obtain ⟨_,_,step⟩ := Check.bind_ok step
    obtain ⟨_,_,step⟩ := Check.bind_ok step
    obtain ⟨⟨_,_⟩,read,step⟩ := Check.bind_ok step
    cases step
    exact state_keys read prior
  · contradiction

-- The same rule covers the two spellings of a zero-field event.
def Declared (d : EventDecoder) (keys : Keys) (event : Json) (e : DecodedEvent) : Prop :=
  ∃ name fields, splitEvent event = .ok (name,fields) ∧
    d.codec.read keys (("wake",[]) :: ("undo",[]) :: d.ports) name fields
      (some "$.event.fields") = .ok (e.event,e.keys) ∧
    ((name = "wake" ∧ e.input = .wake) ∨
     (name = "undo" ∧ e.input = .undo) ∨
     (name ≠ "wake" ∧ name ≠ "undo" ∧ name ≠ "after" ∧ e.input = .event e.event))

theorem EventDecoder.declared {d : EventDecoder} {keys event e}
    (ok : d.read keys event = .ok e) : Declared d keys event e := by
  unfold read at ok
  obtain ⟨⟨tag,fields⟩,parsed,ok⟩ := Check.bind_ok ok
  dsimp only at ok
  split at ok
  · obtain ⟨⟨ev,k⟩,read,ok⟩ := Check.bind_ok ok
    dsimp only at ok
    split at ok
    · rename_i wake
      cases ok
      exact ⟨tag,fields,parsed,read,.inl ⟨wake,rfl⟩⟩
    · rename_i notWake
      split at ok
      · rename_i undo
        cases ok
        exact ⟨tag,fields,parsed,read,.inr (.inl ⟨undo,rfl⟩)⟩
      · rename_i notUndo
        split at ok
        · contradiction
        · rename_i external
          cases ok
          exact ⟨tag,fields,parsed,read,.inr (.inr ⟨notWake,notUndo,external,rfl⟩)⟩
  · contradiction

theorem Declared.keys {d keys event e} (h : Declared d keys event e)
    (prior : Codec.Faithful keys) : Codec.Faithful e.keys := by
  obtain ⟨_,_,_,read,_⟩ := h
  exact Codec.faithful read prior


-- Decompose every successful public call, including age intervals.
def Decoded (p : DecisionPolicy) (raw : Json) (q : DecodedTurn p) : Prop :=
  ∃ data keys event, frameData raw = .ok data ∧ data.decode p = .ok (q.frame,keys) ∧
    raw.getObjVal? "event" = .ok event ∧
    p.decoder.read keys event = .ok ⟨q.event,q.keys,q.input⟩

theorem decoded {p raw q} (ok : decodeTurn p raw = .ok q) : Decoded p raw q := by
  unfold decodeTurn at ok
  obtain ⟨_,_,ok⟩ := Check.bind_ok ok
  obtain ⟨⟨frame,keys⟩,read,ok⟩ := Check.bind_ok ok
  unfold decodeFrame at read
  obtain ⟨data,got,saved⟩ := Check.bind_ok read
  obtain ⟨event,member,ok⟩ := Check.bind_ok ok
  obtain ⟨⟨e,more,input⟩,message,ok⟩ := Check.bind_ok ok
  obtain ⟨bounds,_,ok⟩ := Check.bind_ok ok
  have found : raw.getObjVal? "event" = .ok event := by
    cases h : raw.getObjVal? "event" <;> simp [h,Except.mapError] at member ⊢
    exact member
  cases bounds with
  | some r =>
    cases ok
    exact ⟨data,keys,event,got,saved,found,message⟩
  | none =>
    dsimp only at ok
    split at ok
    all_goals
      obtain ⟨_,_,ok⟩ := Check.bind_ok ok
      cases ok
      exact ⟨data,keys,event,got,saved,found,message⟩

theorem Decoded.faithful {p raw q} (h : Decoded p raw q) : Codec.Faithful q.keys := by
  obtain ⟨_,_,_,_,saved,_,message⟩ := h
  exact (EventDecoder.declared message).keys (frame_keys saved)

-- Reuse the saved JSON fields and ordered stack verbatim. The caller
-- supplies the next exact age and either spelling of an event.
def FrameData.request (data : FrameData) (age : Nat) (event : Json) : Json :=
  Json.mkObj [("state",toJson data.state),("fields",data.fields),("stack",.arr data.stack),
    ("ageMs",toJson age),("event",event)]

theorem FrameData.request_data (data : FrameData) (age : Nat) (event : Json) :
    frameData (data.request age event) = .ok data := by
  change (do
    let stack ← data.stack.mapM (fun x => pure (id x))
    return FrameData.mk data.state data.fields stack : Check FrameData) = _
  rw [Array.mapM_pure,Array.map_id]
  rfl

def exactTurn (p : DecisionPolicy) (s : Frame Record) (age : Nat) (e : DecodedEvent) :
    DecodedTurn p := ⟨s,e.keys,e.event,e.input,age,none,by simp⟩

theorem FrameData.resume {p : DecisionPolicy} {data : FrameData} {s keys}
    (saved : data.decode p = .ok (s,keys)) (age : Nat) (event : Json) :
    decodeTurn p (data.request age event) = (p.decoder.read keys event).map (exactTurn p s age) := by
  let req := data.request age event
  have shape : fieldsOnly req ["state","fields","ageMs","ageRangeMs","event","stack"] = .ok () := rfl
  have state : decodeFrame p req = .ok (s,keys) := by
    unfold decodeFrame
    rw [show frameData req = .ok data from data.request_data age event]
    exact saved
  have found : req.getObjVal? "event" = .ok event := rfl
  have noRange : window req p.machine s.current = .ok none := rfl
  have required : readAs (α := Nat) req "ageMs" = .ok age := by
    change Except.ok (Int.ofNat age).toNat = _
    rfl
  have optional : fallback req "ageMs" (0 : Nat) = .ok age := required
  change decodeTurn p req = _
  unfold decodeTurn
  rw [shape,state]
  cases h : p.decoder.read keys event with
  | error why => simp [found,h,Bind.bind,Except.bind,Except.map,Except.mapError]
  | ok e =>
    cases e
    simp [found,h,noRange,Bind.bind,Except.bind,Except.map,Except.mapError]
    split <;> simp [required,optional,exactTurn,Pure.pure,Except.pure]

-- An event decoder carries earlier keys forward. Their presence, order
-- and multiplicity cannot affect acceptance or the typed input.
def DecodedEvent.withKeys (e : DecodedEvent) (keys : Keys) : DecodedEvent :=
  {e with keys := e.keys ++ keys}

private theorem read_append (c : Codec) (keys : Keys) (schema : Schema) (tag : String)
    (raw : Json) (path : Option String) :
    c.read keys schema tag raw path =
      (c.read [] schema tag raw path).map (fun pair => (pair.1,pair.2 ++ keys)) := by
  unfold Codec.read
  split
  · rename_i fs _
    cases raw.getObj? with
    | error => simp [Except.mapError,Bind.bind,Except.bind,Except.map]
    | ok obj =>
      simp only [Except.mapError,Bind.bind,Except.bind]
      split
      · cases fs.mapM (c.readField tag raw path) <;>
          simp [Except.map,Pure.pure,Except.pure]
      · split
        · split <;> rfl
        · rfl
  · rfl

theorem EventDecoder.append (d : EventDecoder) (keys : Keys) (event : Json) :
    d.read keys event = (d.read [] event).map (·.withKeys keys) := by
  unfold read
  cases splitEvent event with
  | error => rfl
  | ok pair =>
    obtain ⟨tag,fields⟩ := pair
    simp only [Bind.bind,Except.bind]
    split
    · rw [read_append d.codec keys]
      cases d.codec.read [] _ _ _ _ with
      | error => rfl
      | ok pair =>
        obtain ⟨e,more⟩ := pair
        simp only [Except.map]
        split
        · rfl
        · split
          · rfl
          · split <;> rfl
    · rfl

end Fox.CLI
