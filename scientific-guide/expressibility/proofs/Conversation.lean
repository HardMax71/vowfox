import Std

/- A helper may constrain an entire sequence of replies. Raw histories
   include the private world trajectory. An implementation sees its view
   and may save information only at protocol-designated requests. -/
namespace Conversation

structure Machine (E O : Type) where
  S : Type
  states : List S
  complete : ∀ s, s ∈ states
  first : S
  answer : S → E → O
  update : S → E → S

variable {E O Z H : Type}

def move (m : Machine E O) (w : E → Bool) (s : m.S) (e : E) :=
  if w e then m.update s e else s

def run (m : Machine E O) (w : E → Bool) (s : m.S) : List E → List O
  | [] => []
  | e :: es => m.answer s e :: run m w (move m w s e) es

def combine (f : Machine E Z) (g : Machine (E × Z) O) : Machine E O where
  S := f.S × g.S
  states := f.states.flatMap fun s => g.states.map (s, ·)
  complete := by
    rintro ⟨s,t⟩
    exact List.mem_flatMap.mpr ⟨s,f.complete s,List.mem_map.mpr ⟨t,g.complete t,rfl⟩⟩
  first := (f.first,g.first)
  answer st e := g.answer st.2 (e,f.answer st.1 e)
  update st e := (f.update st.1 e,g.update st.2 (e,f.answer st.1 e))

theorem compose (f : Machine E Z) (g : Machine (E × Z) O) (w : E → Bool)
    (s : f.S) (t : g.S) (es : List E) :
    run (combine f g) w (s,t) es =
      run g (fun ez => w ez.1) t (es.zip (run f w s es)) := by
  induction es generalizing s t with
  | nil => rfl
  | cons e es ih =>
    cases h : w e <;> simp only [run,List.zip_cons_cons,move,h,Bool.false_eq_true,
      ite_false, ite_true] <;> exact congrArg (List.cons _) (ih _ _)

def echo (E Z : Type) : Machine (E × Z) Z where
  S := Unit
  states := [()]
  complete _ := by simp
  first := ()
  answer _ ez := ez.2
  update _ _ := ()

theorem replay (w : E → Bool) (es : List E) (zs : List Z)
    (len : es.length = zs.length) :
    run (echo E Z) (fun ez => w ez.1) () (es.zip zs) = zs := by
  induction es generalizing zs with
  | nil => cases zs <;> simp_all [run]
  | cons e es ih =>
    cases zs with
    | nil => simp at len
    | cons z zs =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      rw [List.zip_cons_cons]
      have hn : move (echo E Z) (fun ez => w ez.1) () (e,z) = () := by
        change (if w e then () else ()) = ()
        simp
      change z :: run (echo E Z) _ (move _ _ _ (e,z)) (es.zip zs) = _
      rw [hn]
      exact congrArg (List.cons z) (ih zs len)

structure Channel (H E Z : Type) where
  view : H → List E
  accepts : H → List Z → Prop
  sync : ∀ h zs, accepts h zs → (view h).length = zs.length
  available : ∀ h, ∃ zs, accepts h zs
  writes : E → Bool

variable (p : Channel H E Z)

def raw (q : H → List O → Prop) :=
  ∃ m : Machine E O, ∀ h, q h (run m p.writes m.first (p.view h))

def assisted (q : H → List O → Prop) :=
  ∃ g : Machine (E × Z) O, ∀ h zs, p.accepts h zs →
    q h (run g (fun ez => p.writes ez.1) g.first ((p.view h).zip zs))

def removable := ∀ (T : Type) (q : H → List T → Prop), assisted p q → raw p q

/-- Uniformization is both necessary and sufficient. The output type of
    the echo task must be allowed, and a product memory must be permitted. -/
theorem criterion : removable p ↔ raw p p.accepts := by
  constructor
  · intro h
    apply h Z p.accepts
    refine ⟨echo E Z,fun u zs ok => ?_⟩
    rw [show (echo E Z).first = () from rfl,replay p.writes _ zs (p.sync u zs ok)]
    exact ok
  · rintro ⟨f,success⟩ T q ⟨g,good⟩
    refine ⟨combine f g,fun h => ?_⟩
    change q h (run (combine f g) p.writes (f.first,g.first) _)
    rw [compose]
    exact good h _ (success h)

#print axioms compose
#print axioms criterion
end Conversation
