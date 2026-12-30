import Std

/- Work in the reachable graph of a single obligation monitor. A blocked
   pending configuration must carry an idle loop. The environment condition
   is a single recurrence assumption on edges. Terminal loops can be marked
   so that completion imposes no further scheduling requirement. -/
namespace Progress

structure Monitor (X A : Type) where
  edge : X → A → X → Prop
  pending : X → Prop
  mark : X → A → X → Prop

variable {X A : Type} (p : Monitor X A)

def Run (x : Nat → X) (a : Nat → A) :=
  ∀ n, p.edge (x n) (a n) (x (n+1))

def Fair (x : Nat → X) (a : Nat → A) :=
  ∀ n, ∃ i, n ≤ i ∧ p.mark (x i) (a i) (x (i+1))

def Response :=
  ∀ x a, Run p x a → Fair p x a → ∀ n, ∃ i, n ≤ i ∧ ¬ p.pending (x i)

def stays (x : X) (a : A) (y : X) :=
  p.pending x ∧ p.edge x a y ∧ p.pending y

def Ranking (r : X → Nat) :=
  ∀ x a y, stays p x a y → r y ≤ r x ∧ (p.mark x a y → r y < r x)

inductive Path : Nat → X → X → Prop where
  | here {x} : p.pending x → Path 0 x x
  | cons {x y z a n} : stays p x a y → Path n y z → Path (n+1) x z

/-- A marked cycle is written starting at one of its marked edges. -/
def NoCycle :=
  ∀ x a y, stays p x a y → p.mark x a y → ∀ n, ¬ Path p n y x

/-- Infinite runs, with no bound on the number of unmarked steps. -/
theorem rank_response {r : X → Nat} (good : Ranking p r) : Response p := by
  intro x a run fair n
  apply Classical.byContradiction
  intro never
  have wait (i : Nat) (later : n ≤ i) : p.pending (x i) :=
    Classical.byContradiction fun done => never ⟨i,later,done⟩
  have down (i : Nat) (later : n ≤ i) :=
    good _ _ _ ⟨wait i later, run i, wait (i+1) (by omega)⟩
  have bounded (i : Nat) (later : n ≤ i) (j : Nat) (le : i ≤ j) :
      r (x j) ≤ r (x i) := by
    induction le with
    | refl => exact Nat.le_refl _
    | @step t h ih => exact Nat.le_trans (down t (Nat.le_trans later h)).1 ih
  have impossible (k : Nat) : ∀ i, n ≤ i → r (x i) ≤ k → False := by
    induction k with
    | zero =>
      intro i later small
      obtain ⟨j,hj,m⟩ := fair i
      have := (down j (by omega)).2 m
      have := bounded i later j hj
      omega
    | succ k ih =>
      intro i later small
      obtain ⟨j,hj,m⟩ := fair i
      have := (down j (by omega)).2 m
      have := bounded i later j hj
      exact ih (j+1) (by omega) (by omega)
  exact impossible _ n (Nat.le_refl _) (Nat.le_refl _)

/- A finite ranking counts the distinct destinations reachable through
   at least one mark. Duplicate entries in the enumeration are harmless. -/
def Beyond (x z : X) :=
  ∃ n u a v m, Path p n x u ∧ stays p u a v ∧ p.mark u a v ∧ Path p m v z

open Classical in
private noncomputable def count (q : X → Prop) : List X → Nat
  | [] => 0
  | x :: xs => (if q x then 1 else 0) + count q xs

open Classical in
private theorem bit {P Q : Prop} (sub : P → Q) :
    (if P then 1 else 0 : Nat) ≤ (if Q then 1 else 0 : Nat) := by
  by_cases h : P
  · simp [h,sub h]
  · simp [h]

private theorem mono {f g : X → Prop} (sub : ∀ x, f x → g x) (xs : List X) :
    count f xs ≤ count g xs := by
  induction xs with
  | nil => simp [count]
  | cons x xs ih =>
    rw [count,count]
    exact Nat.add_le_add (bit (sub x)) ih

private theorem strict {f g : X → Prop} (sub : ∀ x, f x → g x)
    {z : X} (no : ¬ f z) (yes : g z) (xs : List X) (mem : z ∈ xs) :
    count f xs < count g xs := by
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    rw [count,count]
    rcases List.mem_cons.mp mem with rfl | m
    · have h := mono sub xs
      rw [ite_eq_right no,ite_eq_left yes]
      omega
    · exact Nat.add_lt_add_of_le_of_lt (bit (sub x)) (ih m)

private theorem diagonal (acyclic : NoCycle p) (x : X) : ¬ Beyond p x x := by
  have trans {x y z : X} {n m : Nat} (h : Path p n x y) (k : Path p m y z) :
      ∃ l, Path p l x z := by
    induction h with
    | here _ => exact ⟨_,k⟩
    | cons e _ ih =>
      obtain ⟨l,q⟩ := ih k
      exact ⟨l+1,.cons e q⟩
  rintro ⟨n,u,a,v,m,h,e,mark,k⟩
  obtain ⟨l,loop⟩ := trans k h
  exact acyclic u a v e mark l loop

theorem finite_rank (xs : List X) (all : ∀ x, x ∈ xs) (acyclic : NoCycle p) :
    ∃ r, Ranking p r := by
  refine ⟨fun x => count (Beyond p x) xs,?_⟩
  intro x a y e
  have sub : ∀ z, Beyond p y z → Beyond p x z := by
    rintro z ⟨n,u,b,v,m,path,uv,mark,tail⟩
    exact ⟨_,u,b,v,m,.cons e path,uv,mark,tail⟩
  refine ⟨mono sub xs,fun mark => ?_⟩
  exact strict sub (diagonal p acyclic y)
    ⟨0,x,a,y,0,.here e.1,e,mark,.here e.2.2⟩ xs (all y)

/-- A policy on auxiliary states can postpone a mark only by reducing
    its distance. Any start gives an infinite fair run. -/
private theorem scheduled {S : Type} (state : S → X) (distance : S → Nat)
    (outgoing : ∀ s, ∃ (a : A) (t : S), p.edge (state s) a (state t) ∧
        (p.mark (state s) a (state t) ∨ distance t < distance s))
    (source : S) :
    ∃ x a, x 0 = state source ∧ Run p x a ∧ Fair p x a ∧ ∀ n, ∃ s, x n = state s := by
  let label (s : S) := Classical.choose (outgoing s)
  let next (s : S) := Classical.choose (Classical.choose_spec (outgoing s))
  let stream (n : Nat) : S := Nat.rec (motive := fun _ => S) source (fun _ s => next s) n
  let x (n : Nat) := state (stream n)
  let d (n : Nat) := distance (stream n)
  let b (n : Nat) := label (stream n)
  have law (n : Nat) : p.edge (x n) (b n) (x (n+1)) ∧
      (p.mark (x n) (b n) (x (n+1)) ∨ d (n+1) < d n) :=
    Classical.choose_spec (Classical.choose_spec (outgoing (stream n)))
  have recur (k : Nat) : ∀ n, d n ≤ k →
      ∃ i, n ≤ i ∧ p.mark (x i) (b i) (x (i+1)) := by
    induction k with
    | zero =>
      intro n small
      rcases (law n).2 with pulse | less
      · exact ⟨n,Nat.le_refl _,pulse⟩
      · omega
    | succ k ih =>
      intro n small
      rcases (law n).2 with pulse | less
      · exact ⟨n,Nat.le_refl _,pulse⟩
      · obtain ⟨i,hi,yes⟩ := ih (n+1) (by omega)
        exact ⟨i,by omega,yes⟩
  exact ⟨x,b,rfl,fun n => (law n).1,fun n => recur _ n (Nat.le_refl _),
    fun n => ⟨stream n,rfl⟩⟩

/-- A marked edge can be reached after n steps. -/
inductive ToMark : Nat → X → Prop where
  | now {x y a} : p.edge x a y → p.mark x a y → ToMark 0 x
  | later {x y a n} : p.edge x a y → ToMark n y → ToMark (n+1) x

def Extendible :=
  ∀ s, ∃ x a, x 0 = s ∧ Run p x a ∧ Fair p x a

/-- Every state admits a fair continuation iff a marked edge can be reached
    from each state. This is stronger than existence of a single fair run. -/
theorem nonvacuity : Extendible p ↔ ∀ s, ∃ n, ToMark p n s := by
  constructor
  · intro ext s
    obtain ⟨x,a,eq,run,fair⟩ := ext s
    obtain ⟨n,_,marked⟩ := fair 0
    have starts (k : Nat) (y : Nat → X) (b : Nat → A) (ok : Run p y b)
        (hit : p.mark (y k) (b k) (y (k+1))) : ToMark p k (y 0) := by
      induction k generalizing y b with
      | zero => exact .now (ok 0) hit
      | succ k ih =>
        exact .later (ok 0) (ih (fun i => y (i+1)) (fun i => b (i+1))
          (fun i => ok (i+1)) hit)
    exact ⟨n,eq ▸ starts n x a run marked⟩
  · intro possible s
    let Slot := {q : Nat × X // ToMark p q.1 q.2}
    let state (x : Slot) := x.val.2
    let distance (x : Slot) := x.val.1
    have move (t : Slot) : ∃ a v, p.edge (state t) a (state v) ∧
        (p.mark (state t) a (state v) ∨ distance v < distance t) := by
      obtain ⟨⟨k,x⟩,h⟩ := t
      change ToMark p k x at h
      cases h with
      | @now _ y a e m =>
        obtain ⟨i,path⟩ := possible y
        exact ⟨a,⟨(i,y),path⟩,e,Or.inl m⟩
      | @later _ y a i e path =>
        exact ⟨a,⟨(i,y),path⟩,e,Or.inr (Nat.lt_succ_self i)⟩
    obtain ⟨i,path⟩ := possible s
    obtain ⟨x,a,h,r,f,_⟩ := scheduled p state distance move ⟨(i,s),path⟩
    exact ⟨x,a,h,r,f⟩

/-- Re-enter a marked cycle indefinitely. From a slot with zero remaining
    steps, take the marked edge. Otherwise follow a pending path back to
    its source, decreasing the remaining distance. -/
theorem response_acyclic (live : Response p) : NoCycle p := by
  intro u a v e mark m back
  let Slot := {q : Nat × X // Path p q.1 q.2 u}
  let source : Slot := ⟨(0,u),.here e.1⟩
  let state (x : Slot) := x.val.2
  let distance (x : Slot) := x.val.1
  have move (t : Slot) : ∃ label view, p.edge (state t) label (state view) ∧
      (p.mark (state t) label (state view) ∨ distance view < distance t) := by
    obtain ⟨⟨n,x⟩,h⟩ := t
    change Path p n x u at h
    cases h with
    | here _ => exact ⟨a,⟨(m,v),back⟩,e.2.1,Or.inl mark⟩
    | @cons _ y _ b k t q =>
      exact ⟨b,⟨(k,y),q⟩,t.2.1,Or.inr (Nat.lt_succ_self k)⟩
  obtain ⟨x,b,_,run,fair,within⟩ := scheduled p state distance move source
  obtain ⟨i,_,done⟩ := live x b run fair 0
  obtain ⟨slot,heq⟩ := within i
  rw [heq] at done
  apply done
  obtain ⟨⟨n,y⟩,h⟩ := slot
  change p.pending y
  change Path p n y u at h
  cases h with
  | here wait => exact wait
  | cons t _ => exact t.1

theorem finite_response (xs : List X) (all : ∀ x, x ∈ xs) :
    Response p ↔ NoCycle p := by
  refine ⟨response_acyclic p, ?_⟩
  intro acyclic
  obtain ⟨r,rank⟩ := finite_rank p xs all acyclic
  exact rank_response p rank

theorem finite_criterion (xs : List X) (all : ∀ x, x ∈ xs) :
    Response p ↔ ∃ r, Ranking p r := by
  refine ⟨fun h => finite_rank p xs all (response_acyclic p h), ?_⟩
  rintro ⟨r,h⟩
  exact rank_response p h

namespace Waiting

inductive Event where
  | tick | reply | idle
  deriving DecidableEq

/-- False means a reply remains outstanding. True means answered. -/
def exampleClock (justice : Event) : Monitor Bool Event where
  edge x a y := y = (x || decide (a = .reply))
  pending x := x = false
  mark x a _ := x = true ∨ a = justice

theorem clock_extendible (justice : Event) : Extendible (exampleClock justice) := by
  apply (nonvacuity _).mpr
  intro x
  exact ⟨0,.now (y := x || decide (justice = .reply)) (a := justice) rfl (Or.inr rfl)⟩

theorem ticks_insufficient : ¬ Response (exampleClock .tick) := by
  intro valid
  exact response_acyclic _ valid false .tick false
    ⟨rfl,rfl,rfl⟩ (Or.inr rfl) 0 (.here rfl)

theorem assuming_answer : Response (exampleClock .reply) := by
  apply rank_response _ (r := fun _ => 0)
  rintro x a y ⟨wait,e,still⟩
  refine ⟨Nat.le_refl _, ?_⟩
  change x = false at wait
  change y = false at still
  change y = (x || decide (a = .reply)) at e
  rintro (done | got)
  · exact False.elim (Bool.noConfusion (wait.symm.trans done))
  · simp [wait,still,got] at e

/-- A dead end completed by an idle loop violates unconditional progress. -/
def blocked : Monitor Unit Event where
  edge _ a _ := a = .idle
  pending _ := True
  mark _ _ _ := True

theorem idle_failure : ¬ Response blocked := by
  intro valid
  exact response_acyclic _ valid () .idle ()
    ⟨trivial,rfl,trivial⟩ trivial 0 (.here trivial)

end Waiting

#print axioms nonvacuity
#print axioms rank_response
#print axioms response_acyclic
#print axioms finite_response
#print axioms finite_criterion
#print axioms Waiting.clock_extendible
#print axioms Waiting.ticks_insufficient
#print axioms Waiting.assuming_answer
#print axioms Waiting.idle_failure
end Progress
