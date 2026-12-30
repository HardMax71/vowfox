import Fox.Equivalence.Ordinary

/- A migration contract relates individual work items at the same position.
   Even identical outputs have to satisfy it. The two processes still share
   one saved frame, clock and future input word. -/
namespace Fox.Migration.Entitlement
open Fox.Equivalence Ordinary

structure Clause where
  name : String
  field : String
  test : Expr

abbrev Rules := Table Clause

def Clause.accepts (c : Clause) (x y : Int) : Bool :=
  c.test.holds [("oldValue",x),("newValue",y)]

-- A field may occur exactly once. Preserve all other values and their order.
def split (field : String) (r : Record) : Option (Int × Values) := do
  let [(_, .num x)] := r.fields.filter (·.1 == field) | none
  return (x,r.fields.map fun (k,v) => (k,if k == field then .num 0 else v))

def work (rules : Rules) (a b : Record) : Bool :=
  match rules.lookup a.tag with
  | none => decide (a = b)
  | some c =>
    match split c.field a, split c.field b with
    | some (x,l), some (y,r) => decide (a.tag = b.tag ∧ l = r) && c.accepts x y
    | _,_ => false

theorem selected {rules : Rules} {a b : Record} {c : Clause}
    (sel : rules.lookup a.tag = some c) (ok : work rules a b) :
    a.tag = b.tag ∧ ∃ x y rest, split c.field a = some (x,rest) ∧
      split c.field b = some (y,rest) ∧ c.accepts x y := by
  simp only [work,sel] at ok
  split at ok
  · rename_i x l y r hl hr
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨ok.1.1,x,y,r,by rw [hl,ok.1.2],hr,ok.2⟩
  · contradiction

theorem untouched {rules : Rules} {a b : Record} (sel : rules.lookup a.tag = none)
    (ok : work rules a b) : a = b := by simpa [work,sel] using ok

variable {α : Type}

inductive Paired (rel : α → α → Prop) : List α → List α → Prop
  | nil : Paired rel [] []
  | cons {x y xs ys} : rel x y → Paired rel xs ys → Paired rel (x :: xs) (y :: ys)

private def pairs (f : α → α → Bool) : List α → List α → Bool
  | [],[] => true
  | x :: xs,y :: ys => f x y && pairs f xs ys
  | _,_ => false

private theorem paired {f : α → α → Bool} {rel : α → α → Prop}
    (step : ∀ x y, f x y → rel x y) {xs ys} (ok : pairs f xs ys) : Paired rel xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | exact .nil | contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
      exact .cons (step x y head) (ih tail)

def answer (rules : Rules) : Answer → Answer → Bool
  | .reject x,.reject y => decide (x = y)
  | .commit s xs,.commit t ys => decide (s = t) && pairs (work rules) xs ys
  | _,_ => false

def Respects (rules : Rules) : Answer → Answer → Prop
  | .reject x,.reject y => x = y
  | .commit s xs,.commit t ys => s = t ∧ Paired (fun x y => work rules x y) xs ys
  | _,_ => False

def Allowed (rules : Rules) (l r : Reply) : Prop :=
  l.2 = r.2 ∧ Paired (Respects rules) l.1 r.1

def next (rules : Rules) : Option (Reply × State) → Option (Reply × State) → Option State
  | some (l,s),some (r,t) =>
    if decide (s = t ∧ l.2 = r.2) && pairs (answer rules) l.1 r.1 then some s else none
  | _,_ => none

def graph (rules : Rules) (a b : Ordinary.Model) (es : List Event) : Graph State (Nat × Event) :=
  {Ordinary.graph a b es with next := fun s x => next rules (call a s x) (call b s x)}

variable {rules : Rules} {a b : Ordinary.Model} {es : List Event} {states : List State} {root : State}

private theorem admitted {x y t} (ok : next rules x y = some t) :
    ∃ l r, x = some (l,t) ∧ y = some (r,t) ∧ Allowed rules l r := by
  match x,y with
  | some (l,u), some (r,v) =>
    simp [next] at ok
    obtain ⟨⟨⟨rfl,he⟩,hp⟩,rfl⟩ := ok
    refine ⟨l,r,rfl,rfl,he,paired ?_ hp⟩
    intro x y h
    cases x <;> cases y <;> simp [Respects,answer] at *
    · exact h
    · exact ⟨h.1,paired (fun _ _ => id) h.2⟩
  | none,_ => contradiction
  | some _,none => contradiction

theorem allAges (ok : ((graph rules a b es).rooted root).check states)
    {s} (hs : s ∈ states) {e} (he : e ∈ es) (n : Nat) :
    ∃ t ∈ states, ∃ l r, call a s (n,e) = some (l,t) ∧ call b s (n,e) = some (r,t) ∧
      Allowed rules l r := by
  obtain ⟨valid,closed⟩ := (Graph.closed ok).2 s hs
  have timer : a.delay s.current = b.delay s.current := of_decide_eq_true valid
  obtain ⟨k,hk,h⟩ := representative (a.delay s.current) n
  obtain ⟨t,ht,step⟩ := closed (k,e) (List.mem_flatMap.mpr ⟨k,hk,List.mem_map.mpr ⟨e,he,rfl⟩⟩)
  obtain ⟨l,r,ha,hb,hr⟩ := admitted (rules := rules) (x := call a s (k,e)) (y := call b s (k,e)) step
  refine ⟨t,ht,?_⟩
  rcases h with rfl | ⟨pos,same⟩
  · exact ⟨l,r,ha,hb,hr⟩
  · refine ⟨shift n l,shift n r,transport ha pos same,transport hb pos ?_,?_,hr.2⟩
    · unfold Timed.due; rw [← timer]; exact same
    · simp [shift,hr.1]

/-- Every finite continuation has two defined runs with related replies,
    the same final frame and the same next deadline. -/
theorem soundFrom (ok : ((graph rules a b es).rooted root).check states)
    (xs : List (Nat × {e // e ∈ es})) :
    ∃ l r t, run (onEvents a es) root xs = some (l,t) ∧
      run (onEvents b es) root xs = some (r,t) ∧ Paired (Allowed rules) l r ∧
      a.delay t.current = b.delay t.current := by
  suffices ∀ s ∈ states, ∃ l r t, run (onEvents a es) s xs = some (l,t) ∧
      run (onEvents b es) s xs = some (r,t) ∧ Paired (Allowed rules) l r ∧
      a.delay t.current = b.delay t.current from this root (Graph.closed ok).1
  induction xs with
  | nil =>
    intro s hs
    exact ⟨[],[],s,rfl,rfl,.nil,of_decide_eq_true ((Graph.closed ok).2 s hs).1⟩
  | cons x xs ih =>
    intro s hs
    obtain ⟨u,hu,l,r,ha,hb,hr⟩ := allAges ok hs x.2.property x.1
    obtain ⟨ls,rs,t,hl,hh,hp,hd⟩ := ih u hu
    refine ⟨l :: ls,r :: rs,t,?_,?_,.cons hr hp,hd⟩
    · rw [run]; simp only [onEvents,ha,Bind.bind,Option.bind,hl]; rfl
    · rw [run]; simp only [onEvents,hb,Bind.bind,Option.bind,hh]; rfl

end Fox.Migration.Entitlement
