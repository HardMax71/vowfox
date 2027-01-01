import Fox.Migration.Entitlement.Accounting

/- A migration contract relates work items at the same position.
   Even identical outputs have to satisfy it. The two processes still share
   one saved frame, clock and future input word. -/
namespace Fox.Migration.Entitlement
open Fox.Equivalence Ordinary

-- A field may occur exactly once. Preserve all other values and their order.
def split (field : String) (r : Record) : Option (Int × Values) := do
  let [(_, .num x)] := r.fields.filter (·.1 == field) | none
  return (x,r.fields.map fun (k,v) => (k,if k == field then .num 0 else v))

def work (rules : Rules) (a b : Record) : Bool :=
  match rules.lookup a.tag with
  | none => decide (a = b)
  | some c =>
    match split c.field a, split c.field b with
    | some (x,l), some (y,r) => decide (a.tag = b.tag ∧ l = r) && (c.grouped || c.accepts x y)
    | _,_ => false

theorem selected {rules : Rules} {a b : Record} {c : Clause}
    (sel : rules.lookup a.tag = some c) (ok : work rules a b) :
    a.tag = b.tag ∧ ∃ x y rest, split c.field a = some (x,rest) ∧
      split c.field b = some (y,rest) ∧ (c.grouped || c.accepts x y) := by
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

/- The graph remembers one balance per port.
   Request position, order and all non-quantity fields remain protected by
   Allowed. Only after matching those do we aggregate across turns. -/
def entry (rules : Rules) (p : Record × Record) : Option (String × Amount) := do
  let c ← rules.lookup p.1.tag
  if !c.grouped then none
  let (x,_) ← split c.field p.1
  let (y,_) ← split c.field p.2
  return (p.1.tag,x,y)

def entries (rules : Rules) (l r : List Answer) : Items :=
  (l.zip r).flatMap fun (x,y) => (x.work.zip y.work).flatMap (fun p => (entry rules p).toList)

def history (rules : Rules) (l r : List Reply) : Items :=
  (l.zip r).flatMap fun (x,y) => entries rules x.1 y.1

-- State the public claim by reading one edition's replies independently.
-- In particular, a zip of two unequal traces could never hide a lost credit.
def valuesAt (port field : String) (w : Record) : List Int :=
  if w.tag = port then ((split field w).map Prod.fst).toList else []

def valuesIn (port field : String) (a : Answer) := a.work.flatMap (valuesAt port field)
def valuesOf (port field : String) (o : Reply) := o.1.flatMap (valuesIn port field)
def amounts (port field : String) (trace : List Reply) := trace.flatMap (valuesOf port field)

private def Reads (port : String) (items : Items) (old new : List Int) : Prop :=
  (forPort port items).map Prod.fst = old ∧ (forPort port items).map Prod.snd = new

private theorem readPairs {port : String} {rel : α → α → Prop}
    (both : α × α → Items) (one : α → List Int)
    (step : ∀ x y, rel x y → Reads port (both (x,y)) (one x) (one y))
    {l r : List α} (ok : Paired rel l r) :
    Reads port ((l.zip r).flatMap both) (l.flatMap one) (r.flatMap one) := by
  induction ok with
  | nil => exact ⟨rfl,rfl⟩
  | cons h _ ih =>
    obtain ⟨a,b⟩ := step _ _ h
    obtain ⟨c,d⟩ := ih
    simp only [Reads,List.zip_cons_cons,List.flatMap_cons,forPort,List.filterMap_append,List.map_append]
    simp only [forPort] at a b c d
    rw [a,b,c,d]
    exact ⟨rfl,rfl⟩

private theorem readWork {rules : Rules} {c : Clause} {port : String}
    (sel : rules.lookup port = some c) (grouped : c.grouped)
    (a b : Record) (ok : work rules a b) :
    Reads port (entry rules (a,b)).toList (valuesAt port c.field a) (valuesAt port c.field b) := by
  cases h : rules.lookup a.tag with
  | none =>
    have diff : a.tag ≠ port := fun eq => by rw [eq,sel] at h; contradiction
    rw [← untouched h ok]
    simp [Reads,forPort,entry,h,valuesAt,diff]
  | some rule =>
    obtain ⟨tags,x,y,r,hx,hy,_⟩ := selected h ok
    by_cases same : a.tag = port
    · subst port
      rw [sel] at h
      cases h
      simp [Reads,forPort,entry,sel,grouped,hx,hy,valuesAt,← tags]
    · cases active : rule.grouped <;>
        simp [Reads,forPort,entry,h,active,hx,hy,valuesAt,← tags,same]

private theorem readHistory {rules : Rules} {c : Clause} {port : String}
    (sel : rules.lookup port = some c) (grouped : c.grouped) {l r}
    (ok : Paired (Allowed rules) l r) :
    Reads port (history rules l r) (amounts port c.field l) (amounts port c.field r) := by
  apply readPairs (fun p : Reply × Reply => entries rules p.1.1 p.2.1) (valuesOf port c.field) _ ok
  intro x y turn
  apply readPairs (fun p : Answer × Answer => (p.1.work.zip p.2.work).flatMap
    (fun q => (entry rules q).toList)) (valuesIn port c.field) _ turn.2
  intro a b ans
  cases a <;> cases b <;> simp only [Respects] at ans
  · exact ⟨rfl,rfl⟩
  · exact readPairs (fun q => (entry rules q).toList) _ (readWork sel grouped) ans.2

def Honours (rules : Rules) (l r : List Reply) : Prop :=
  Paired (Allowed rules) l r ∧ ∀ port c, rules.lookup port = some c → c.grouped →
    ∃ qs : List Amount, qs.map Prod.fst = amounts port c.field l ∧
      qs.map Prod.snd = amounts port c.field r ∧ Totals c {} qs

/-- Any successful review of a running floor preserves the cumulative
    amount at every request position, including positions inside a turn. -/
theorem Honours.floor {rules : Rules} {l r : List Reply} {p : String} {c : Clause}
    (h : Honours rules l r) (sel : rules.lookup p = some c)
    (running : c.window = .running) (test : c.test = floorTest) :
    (amounts p c.field l).length = (amounts p c.field r).length ∧
    ∀ i ≤ (amounts p c.field l).length,
      ((amounts p c.field l).take i).sum ≤ ((amounts p c.field r).take i).sum := by
  obtain ⟨xs,left,right,ok⟩ := h.2 p c sel (by rw [Clause.grouped,running]; rfl)
  rw [← left,← right,List.length_map,List.length_map]
  refine ⟨rfl,?_⟩
  intro i hi
  cases i with
  | zero => simp
  | succ i =>
    have good := prefixes running ok (i+1) (by omega) hi
    simp only [Clause.accepts,test,floorTest,List.map_take] at good
    change ((if ((xs.map Prod.snd).take (i+1)).sum ≥ ((xs.map Prod.fst).take (i+1)).sum
      then (1 : Int) else 0) == 1) = true at good
    split at good
    · assumption
    · contradiction

abbrev Tracked := State × Pending

def advance (rules : Rules) (due : Pending) (x y : Option (Reply × State))
    (mode : Mode := .capped) : Option Tracked := do
  let s ← next rules x y
  let some (l,_) := x | none
  let some (r,_) := y | none
  let rest ← account mode rules s due (entries rules l.1 r.1)
  return (s,rest)

def graph (rules : Rules) (a b : Ordinary.Model) (es : List Event)
    (mode : Mode := .capped) : Graph Tracked (Nat × Event) where
  start := (start,[])
  valid s := (Ordinary.graph a b es).valid s.1
  moves s := (Ordinary.graph a b es).moves s.1
  next s x := advance rules s.2 (call a s.1 x) (call b s.1 x) mode

variable {rules : Rules} {a b : Ordinary.Model} {es : List Event} {states : List Tracked} {root : Tracked}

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

variable {mode : Mode}

private theorem advanced {due x y t} (ok : advance rules due x y mode = some t) :
    ∃ l r, x = some (l,t.1) ∧ y = some (r,t.1) ∧ Allowed rules l r ∧
      account mode rules t.1 due (entries rules l.1 r.1) = some t.2 := by
  cases h : next rules x y with
  | none => simp [advance,h] at ok
  | some frame =>
    obtain ⟨l,r,hx,hy,hr⟩ := admitted h
    subst x y
    cases fold : account mode rules frame due (entries rules l.1 r.1) <;>
      simp [advance,h,fold] at ok
    subst t
    exact ⟨l,r,rfl,rfl,hr,fold⟩

theorem allAges (ok : ((graph rules a b es mode).rooted root).check states)
    {s} (hs : s ∈ states) {e} (he : e ∈ es) (n : Nat) :
    ∃ t ∈ states, ∃ l r, call a s.1 (n,e) = some (l,t.1) ∧ call b s.1 (n,e) = some (r,t.1) ∧
      Allowed rules l r ∧
      account mode rules t.1 s.2 (entries rules l.1 r.1) = some t.2 := by
  obtain ⟨valid,closed⟩ := (Graph.closed ok).2 s hs
  have timer : a.delay s.1.current = b.delay s.1.current := of_decide_eq_true valid
  obtain ⟨k,hk,h⟩ := representative (a.delay s.1.current) n
  obtain ⟨t,ht,step⟩ := closed (k,e) (List.mem_flatMap.mpr ⟨k,hk,List.mem_map.mpr ⟨e,he,rfl⟩⟩)
  obtain ⟨l,r,ha,hb,hr,fold⟩ := advanced (mode := mode) (rules := rules) (due := s.2)
    (x := call a s.1 (k,e)) (y := call b s.1 (k,e)) step
  refine ⟨t,ht,?_⟩
  rcases h with rfl | ⟨pos,same⟩
  · exact ⟨l,r,ha,hb,hr,fold⟩
  · refine ⟨shift n l,shift n r,transport ha pos same,transport hb pos ?_,⟨?_,hr.2⟩,fold⟩
    · unfold Timed.due; rw [← timer]; exact same
    · simp [shift,hr.1]

/-- Every finite continuation has two defined runs with related replies,
    the same final frame and the same next deadline. Pending amounts belong
    to one case only. The accounting period begins at the migration cut. -/
theorem soundFrom {frame : State} (ok : ((graph rules a b es mode).rooted (frame,[])).check states)
    (xs : List (Nat × {e // e ∈ es})) :
    ∃ l r t, run (onEvents a es) frame xs = some (l,t) ∧
      run (onEvents b es) frame xs = some (r,t) ∧ Honours rules l r ∧
      a.delay t.current = b.delay t.current := by
  suffices ∀ s ∈ states, ∃ l r t, run (onEvents a es) s.1 xs = some (l,t) ∧
      run (onEvents b es) s.1 xs = some (r,t) ∧ Paired (Allowed rules) l r ∧
      (∀ port c actual, rules.lookup port = some c → Covers c (atPort s.2 port) actual →
        Totals c actual (forPort port (history rules l r))) ∧
      a.delay t.current = b.delay t.current by
    obtain ⟨l,r,t,hl,hr,pairs,checked,timer⟩ := this _ (Graph.closed ok).1
    refine ⟨l,r,t,hl,hr,⟨pairs,?_⟩,timer⟩
    intro port c sel grouped
    obtain ⟨left,right⟩ := readHistory sel grouped pairs
    refine ⟨_,left,right,checked port c {} sel ?_⟩
    change Covers c {} {}
    unfold Covers
    split
    · exact Int.le_refl _
    split
    · exact Int.le_refl _
    exact rfl
  induction xs with
  | nil =>
    intro s hs
    exact ⟨[],[],s.1,rfl,rfl,.nil,fun _ _ _ _ _ => trivial,
      of_decide_eq_true ((Graph.closed ok).2 s hs).1⟩
  | cons x xs ih =>
    intro s hs
    obtain ⟨u,hu,l,r,ha,hb,hr,step⟩ := allAges ok hs x.2.property x.1
    obtain ⟨ls,rs,t,hl,hh,hp,tail,hd⟩ := ih u hu
    refine ⟨l :: ls,r :: rs,t,?_,?_,.cons hr hp,?_,hd⟩
    · rw [run]; simp only [onEvents,ha,Bind.bind,Option.bind,hl]; rfl
    · rw [run]; simp only [onEvents,hb,Bind.bind,Option.bind,hh]; rfl
    · intro port c actual sel bound
      change Totals c actual (forPort port (entries rules l.1 r.1 ++ history rules ls rs))
      simp only [forPort,List.filterMap_append]
      exact account_totals sel step bound (fun b h => tail port c b sel h)

end Fox.Migration.Entitlement
