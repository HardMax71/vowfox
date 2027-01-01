import Fox.Migration.FrameMap

/- Stage equality is observed at a commit and when restoring a saved
   record. Two unrelated records in different branches need never be
   compared. A reversible commit saves one new adjacent pair. -/
namespace Fox.Migration.Adjacent
open Fox.Equivalence Fox.Runtime Simulation

def aligned (f : FrameMap.Map) (s t : Record) :=
  decide (((f s).tag == (f t).tag) = (s.tag == t.tag))

def chain (P : Record → Bool) (f : FrameMap.Map) : Record → List Record → Bool
  | s,[] => P s
  | s,t::ts => P s && aligned f t s && chain P f t ts

def accepts (P : Record → Bool) (f : FrameMap.Map) (s : Ordinary.State) :=
  chain P f s.current s.stack

structure Steps (m n : Program) (P : Record → Bool) (f : FrameMap.Map) : Prop where
  run : ∀ s e, P s → n.runtime.run (f s) e = (m.runtime.run s e).map (answer f)
  rev : ∀ s e, P s → n.runtime.reversible (f s) e = m.runtime.reversible s e
  next : ∀ s e t ws, P s → m.runtime.run s e = some (.commit t ws) → P t ∧ aligned f s t
  clock : ∀ s, P s → n.runtime.delay (f s) = m.runtime.delay s
  undo : n.runtime.canUndo = m.runtime.canUndo

variable {P : Record → Bool} {f : FrameMap.Map} {m n : Program}

private theorem here {s} (h : accepts P f s) : P s.current := by
  unfold accepts at h
  cases w : s.stack with
  | nil => rw [w,chain] at h; exact h
  | cons _ _ =>
    rw [w,chain] at h
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

private def Corresponds (P : Record → Bool) (f : FrameMap.Map)
    (a b : Option (Turn Record Record)) :=
  b = a.map (batch f) ∧ ∀ t, a = some t → accepts P f t.frame

private theorem action (ok : Steps m n P f) (t : Turn Record Record) (ht : accepts P f t.frame)
    (now : Nat) (e : Record) :
    Corresponds P f (step m.runtime t now e) (step n.runtime (batch f t) now e) := by
  simp only [Corresponds,step,batch,show (frame f t.frame).current = f t.frame.current from rfl,
    ok.run _ _ (here ht),ok.rev _ _ (here ht),Option.bind_eq_bind]
  cases h : m.runtime.run t.frame.current e with
  | none => exact ⟨rfl,by intro _ h; contradiction⟩
  | some a =>
    cases a with
    | reject code =>
      refine ⟨?_,fun _ eq => by cases eq; exact ht⟩
      simp [answer,applyResult,batch,frame,Program.runtime]
    | commit r ws =>
      obtain ⟨valid,eq⟩ := ok.next _ _ _ _ (here ht) h
      have reset : n.runtime.sameStage (f t.frame.current) (f r) =
          m.runtime.sameStage t.frame.current r := of_decide_eq_true eq
      constructor
      · cases m.runtime.reversible t.frame.current e <;>
          simp [answer,applyResult,batch,frame,reset]
      · intro v hv
        cases hv
        cases m.runtime.reversible t.frame.current e <;>
          simp [accepts,applyResult,chain,valid,show chain P f t.frame.current t.frame.stack from ht,eq]

private theorem pop (t : Turn Record Record) (ht : accepts P f t.frame) :
    accepts P f (Fox.undo t.frame) ∧
    n.runtime.sameStage (f t.frame.current) (f (Fox.undo t.frame).current) =
      m.runtime.sameStage t.frame.current (Fox.undo t.frame).current := by
  unfold accepts at *
  cases h : t.frame.stack with
  | nil => simpa [Fox.undo,h,Program.runtime] using ht
  | cons s rest =>
    rw [h,chain] at ht
    obtain ⟨both,tail⟩ := Bool.and_eq_true_iff.mp ht
    have eq := of_decide_eq_true (Bool.and_eq_true_iff.mp both).2
    simpa [Fox.undo,h,Program.runtime,BEq.comm] using And.intro tail eq

private theorem calls (ok : Steps m n P f) (s : Ordinary.State) (hs : accepts P f s)
    (now : Nat) (i : Ordinary.Event) :
    Corresponds P f (turn m.runtime {frame := s} now i)
      (turn n.runtime {frame := frame f s} now i) := by
  have pre : Corresponds P f (expire m.runtime {frame := s} now)
      (expire n.runtime {frame := frame f s} now) := by
    unfold expire Timed.due
    simp only [show (frame f s).current = f s.current from rfl,ok.clock _ (here hs)]
    split
    · exact action ok ⟨s,0,[]⟩ hs now {tag := "after"}
    · exact ⟨rfl,fun _ h => by cases h; exact hs⟩
  simp only [turn,pre.1,Option.bind_eq_bind]
  cases h : expire m.runtime {frame := s} now with
  | none => exact ⟨rfl,by intro _ h; contradiction⟩
  | some t =>
    have ht := pre.2 _ h
    cases i with
    | wake => exact ⟨rfl,fun _ h => by cases h; exact ht⟩
    | event e =>
      simp only [Option.map_some,Option.bind_some,guard,
        show n.runtime.internal = m.runtime.internal from rfl]
      split
      · exact action ok t ht now e
      · exact ⟨rfl,by intro _ h; contradiction⟩
    | undo =>
      obtain ⟨valid,eq⟩ := pop (m := m) (n := n) t ht
      simp only [Option.map_some,Option.bind_some,guard,ok.undo]
      split
      · refine ⟨?_,fun _ e => by cases e; exact valid⟩
        cases st : t.frame.stack <;>
          simp [batch,frame,Fox.undo,st,answer,List.map_append] at eq ⊢ <;> simp [eq]
      · exact ⟨rfl,by intro _ h; contradiction⟩

-- Every saved record belongs to the domain, including those below a
-- different stage that may become current after several undo calls.
theorem members {s} (hs : accepts P f s) : ∀ t ∈ s.current :: s.stack, P t := by
  obtain ⟨x,xs⟩ := s
  change chain P f x xs = true at hs
  change ∀ t ∈ x :: xs, P t
  induction xs generalizing x with
  | nil => simpa [chain] using hs
  | cons y ys ih =>
    rw [chain] at hs
    obtain ⟨h,tail⟩ := Bool.and_eq_true_iff.mp hs
    exact List.forall_mem_cons.mpr ⟨(Bool.and_eq_true_iff.mp h).1,ih y tail⟩

theorem reached (ok : Steps m n P f) {s} (hs : accepts P f s) {xs os t}
    (success : run (Ordinary.call m.runtime) s xs = some (os,t)) :
    accepts P f t := by
  induction xs generalizing s os with
  | nil => cases success; exact hs
  | cons x xs ih =>
    simp only [run,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at success
    obtain ⟨⟨o,u⟩,call,⟨ys,v⟩,rest,eq⟩ := success
    cases eq
    obtain ⟨turn,hit,eq⟩ := Option.map_eq_some_iff.mp call
    apply ih _ rest
    rw [← show turn.frame = u from (Prod.mk.inj eq).2]
    exact (calls ok s hs x.1 x.2).2 _ hit

theorem safe (ok : Steps m n P f) {s} (hs : accepts P f s) :
    FrameMap.Safe m.runtime n.runtime f (fun _ => True) s := by
  refine ⟨fun u => accepts P f u,hs,fun u hu => ⟨(ok.clock _ (here hu)).symm,?_⟩⟩
  rintro ⟨now,e⟩ _
  have same := calls ok u hu now e
  constructor
  · unfold Ordinary.call
    rw [same.1,Option.map_map,Option.map_map]
    rfl
  · intro o t hit
    obtain ⟨x,turn,eq⟩ := Option.map_eq_some_iff.mp hit
    rw [← show x.frame = t from (Prod.mk.inj eq).2]
    exact same.2 x turn

end Fox.Migration.Adjacent
