import Std

/- Safety synthesis for a prescribed distributed interface. A trial induces
   one joint proposal. Both its legality and existence of a successor matter.
   Each participant writes only on the permission attached to its own reply. -/
namespace Distributed

structure Task (X U A I H E O D : Type) where
  start : U → X → Prop
  enter : I → U → H
  mode : I → X → D
  trial : X → A → Prop
  port : I → X → A → Option E
  allowed : X → A → (I → Option O) → Prop
  post : X → A → (I → Option O) → X → Prop
  writes : I → O → Prop

variable {X U A I H E O D : Type}

structure Local (S H E O D : Type) where
  init : H → S
  mode : S → D
  answer : S → E → O
  update : S → E → S

abbrev Memory (S : I → Type) := (i : I) → S i
abbrev Network (S : I → Type) (H E O D : Type) := (i : I) → Local (S i) H E O D
abbrev Position (X : Type) (S : I → Type) := X × Memory S

variable (p : Task X U A I H E O D) {S : I → Type} (m : Network S H E O D)

def initial (z : Position X S) :=
  ∃ u, p.start u z.1 ∧ z.2 = fun i => (m i).init (p.enter i u)

def output (z : Position X S) (a : A) (i : I) :=
  (p.port i z.1 a).map ((m i).answer (z.2 i))

noncomputable def after (z : Position X S) (a : A) : Memory S := by
  classical
  exact fun i => match p.port i z.1 a with
    | none => z.2 i
    | some e => if p.writes i ((m i).answer (z.2 i) e)
                then (m i).update (z.2 i) e else z.2 i

def good (z : Position X S) :=
  (∀ i, (m i).mode (z.2 i) = p.mode i z.1) ∧
  ∀ a, p.trial z.1 a →
    p.allowed z.1 a (output p m z a) ∧ ∃ y, p.post z.1 a (output p m z a) y

def edge (z t : Position X S) :=
  ∃ a, p.trial z.1 a ∧ p.post z.1 a (output p m z a) t.1 ∧ t.2 = after p m z a

inductive Reach : Position X S → Prop
  | start {z} : initial p m z → Reach z
  | step {z t} : Reach z → edge p m z t → Reach t

def safe := ∀ z, Reach p m z → good p m z

def closed (r : Position X S → Prop) :=
  ∀ z, r z → good p m z ∧ ∀ t, edge p m z t → r t

theorem certificate :
    safe p m ↔ ∃ r, (∀ z, initial p m z → r z) ∧ closed p m r := by
  constructor
  · intro h
    exact ⟨Reach p m,fun _ => Reach.start,fun z hz =>
      ⟨h z hz,fun _ ht => Reach.step hz ht⟩⟩
  · rintro ⟨r,init,ok⟩ z reach
    have mem : r z := by
      induction reach with
      | start a => exact init _ a
      | step _ e ih => exact (ok _ ih).2 _ e
    exact (ok z mem).1

/- At horizon n check the first n positions, their admissible replies and
   the existence of successors. Successor displays are checked one round later. -/
def prefixOK : Nat → Position X S → Prop
  | 0, _ => True
  | n+1, z => good p m z ∧ ∀ t, edge p m z t → prefixOK n t

def horizon (n : Nat) := ∀ z, initial p m z → prefixOK p m n z

theorem safe_horizon (ok : safe p m) (n : Nat) : horizon p m n := by
  have aux : ∀ z, Reach p m z → prefixOK p m n z := by
    induction n with
    | zero => intro z _; exact True.intro
    | succ n ih =>
      exact fun z hz => ⟨ok _ hz,fun _ edge' => ih _ (.step hz edge')⟩
  exact fun _ a => aux _ (.start a)

/- Keep only safe positions whose every successor remains. -/
noncomputable def prune (xs : List (Position X S)) := by
  classical
  exact xs.filter fun z => decide (good p m z ∧ ∀ t, edge p m z t → t ∈ xs)

theorem survives (xs : List (Position X S)) (z) :
    z ∈ prune p m xs ↔ z ∈ xs ∧ good p m z ∧ ∀ t, edge p m z t → t ∈ xs := by
  simp [prune]

theorem truncate (n k : Nat) (le : k ≤ n) : ∀ z, prefixOK p m n z → prefixOK p m k z := by
  induction n generalizing k with
  | zero => intro z h; rwa [show k = 0 by omega]
  | succ n ih =>
    cases k with
    | zero => intro z _; exact True.intro
    | succ k =>
      intro z h
      exact ⟨h.1,fun t e => ih k (by omega) t (h.2 _ e)⟩

/-- At each strict deletion the candidate list shrinks. If it stabilizes,
    it is itself a certificate for every surviving point. -/
theorem prune_bound (n k : Nat) (xs : List (Position X S)) (size : xs.length ≤ n)
    (keep : ∀ z, prefixOK p m k z → z ∈ xs) :
    ∃ r, closed p m r ∧ ∀ z, prefixOK p m (k+n) z → r z := by
  induction n generalizing k xs with
  | zero =>
    have empty : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst xs
    exact ⟨fun z => z ∈ ([] : List (Position X S)),fun z hz => by simp at hz,keep⟩
  | succ n ih =>
    by_cases h : prune p m xs = xs
    · refine ⟨fun z => z ∈ xs,?_,fun z hz => keep z (truncate p m _ k (by omega) z hz)⟩
      intro z hz
      exact ((survives p m _ _).mp (h.symm ▸ hz : z ∈ prune p m xs)).2
    · have sub : (prune p m xs).Sublist xs := List.filter_sublist
      have drop : (prune p m xs).length < xs.length :=
        Nat.lt_of_not_ge (fun ge => h (sub.eq_of_length_le ge))
      rw [show k+n.succ = (k+1)+n by omega]
      apply ih (k+1) (prune p m xs) (by omega)
      intro z hz
      exact (survives p m _ _).mpr
        ⟨keep z (truncate p m _ k (by omega) z hz),hz.1,fun t e => keep t (hz.2 t e)⟩

theorem cutoff (xs : List (Position X S)) (all : ∀ z, z ∈ xs) :
    safe p m ↔ horizon p m xs.length := by
  refine ⟨fun ok => safe_horizon p m ok _,fun h => (certificate p m).mpr ?_⟩
  obtain ⟨r,closedR,kept⟩ := prune_bound p m xs.length 0 xs (Nat.le_refl _) (fun z _ => all z)
  rw [Nat.zero_add] at kept
  exact ⟨r,fun z init => kept _ (h z init),closedR⟩

/-- The caller supplies exhaustive lists. Classical decidability is used here
    for arbitrary predicates, and concrete finite instances need effective tests. -/
noncomputable def search (n : Nat) (ms : List (Network S H E O D)) := by
  classical
  exact ms.find? (fun t => decide (horizon p t n))

theorem search_some (xs : List (Position X S)) (all : ∀ z, z ∈ xs)
    (ms : List (Network S H E O D)) (hit : search p xs.length ms = some m) :
    safe p m := by
  classical
  unfold search at hit
  have valid := List.find?_some hit
  exact (cutoff p m xs all).mpr (of_decide_eq_true valid)

theorem search_none (xs : List (Position X S)) (all : ∀ z, z ∈ xs)
    (ms : List (Network S H E O D)) (complete : ∀ t, t ∈ ms) :
    search p xs.length ms = none ↔ ¬ ∃ t : Network S H E O D, safe p t := by
  classical
  unfold search
  rw [List.find?_eq_none]
  simp only [decide_eq_true_eq]
  constructor
  · rintro failed ⟨t,ok⟩
    exact failed t (complete t) ((cutoff p t xs all).mp ok)
  · intro no t _ goodT
    exact no ⟨t,(cutoff p t xs all).mpr goodT⟩


/- Remove the memory budget in the negative direction. Each local memory
   can be reconstructed from the entry and the reverse list of its own
   writable requests. A negative finite-horizon test on this representation
   rules out even infinite memory. -/
abbrev History (H E : Type) := H × List E
abbrev Histories (I H E : Type) : I → Type := fun _ => History H E

def replay (i : I) (h : History H E) : S i :=
  h.2.foldr (fun e s => (m i).update s e) ((m i).init h.1)

def expand : Network (Histories I H E) H E O D := fun i =>
  { init := fun h => (h,[])
    mode := fun h => (m i).mode (replay m i h)
    answer := fun h => (m i).answer (replay m i h)
    update := fun h e => (h.1,e :: h.2) }

def collapse (z : Position X (Histories I H E)) : Position X S :=
  (z.1,fun i => replay m i (z.2 i))

theorem after_expand (z : Position X (Histories I H E)) (a : A) (i : I) :
    replay m i (after p (expand m) z a i) = after p m (collapse m z) a i := by
  classical
  simp only [after,collapse]
  split
  · rfl
  · rename_i _ e _
    let input := z.2 i
    let s := replay m i input
    let can := p.writes i ((m i).answer s e)
    change replay m i (if can then (input.1, e :: input.2) else input) =
      (if can then (m i).update s e else s)
    split <;> rfl

theorem reach_expand (z : Position X (Histories I H E)) (h : Reach p (expand m) z) :
    Reach p m (collapse m z) := by
  induction h with
  | @start v h =>
    obtain ⟨u,st,init⟩ := h
    apply Reach.start
    refine ⟨u,st,?_⟩
    change (fun i => replay m i (v.2 i)) = _
    rw [init]
    rfl
  | @step v t _ e ih =>
    obtain ⟨a,tr,post,nxt⟩ := e
    apply Reach.step ih
    refine ⟨a,tr,post,?_⟩
    change (fun i => replay m i (t.2 i)) = _
    rw [nxt]
    exact funext (after_expand p m v a)

theorem history_safe (ok : safe p m) : safe p (expand m) :=
  fun z h => ok _ (reach_expand p m z h)

/-- This format of strategy cannot update the record on a read-only reply.
    The saved list contains neither the inactive steps nor those replies. -/
def historyForm (t : Network (Histories I H E) H E O D) :=
  (∀ i h, (t i).init h = (h, [])) ∧
  ∀ i w e, (t i).update w e = (w.1, e :: w.2)

theorem obstruction (n : Nat)
    (fails : ∀ t : Network (Histories I H E) H E O D, historyForm t → ¬ horizon p t n) :
    ¬ safe p m := by
  intro ok
  exact fails (expand m) ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩
    (safe_horizon _ _ (history_safe p m ok) n)

#print axioms certificate
#print axioms cutoff
#print axioms search_some
#print axioms search_none
#print axioms history_safe
#print axioms obstruction
end Distributed

/- Compactness for a sequence of safety tests, on codes with a finite
   alphabet. In the application a code lists answers and displays of local
   histories. A depth bound uses only finitely many of the coordinates. -/
namespace Distributed
namespace Codes
variable {V : Type} (ok : Nat → (Nat → V) → Prop)

def agree (k : Nat) (a b : Nat → V) := ∀ j, j < k → a j = b j

def extendible (k : Nat) (f : Nat → V) :=
  ∀ n, ∃ g, agree k f g ∧ ok n g

def decreasing := ∀ n m, n ≤ m → ∀ g, ok m g → ok n g
def cylinders := ∀ n, ∃ k, ∀ f g, agree k f g → ok n f → ok n g

/-- Some next symbol allows arbitrarily long successful continuations. -/
theorem next_symbol (dec : decreasing ok) (k) (f) (alphabet : List V)
    (many : ∀ n, ∃ g, agree k f g ∧ g k ∈ alphabet ∧ ok n g) :
    ∃ v, ∀ n, ∃ g, agree k f g ∧ g k = v ∧ ok n g := by
  induction alphabet with
  | nil =>
    obtain ⟨_,_,absurd,_⟩ := many 0
    simp at absurd
  | cons v vs ih =>
    by_cases h : ∀ n, ∃ g, agree k f g ∧ g k = v ∧ ok n g
    · exact ⟨v,h⟩
    obtain ⟨m,bad⟩ := Classical.not_forall.mp h
    apply ih
    intro n
    obtain ⟨g,fixedP,mem,holds⟩ := many (m+n)
    refine ⟨g,fixedP,?_,dec _ _ (by omega) _ holds⟩
    rcases List.mem_cons.mp mem with eq | tail
    · exact False.elim (bad ⟨g,fixedP,eq,dec _ _ (by omega) _ holds⟩)
    · exact tail

theorem extend (dec : decreasing ok) (alphabet : List V) (all : ∀ v, v ∈ alphabet)
    (k) (f) (h : extendible ok k f) :
    ∃ t : {g // extendible ok (k+1) g}, agree k f t.val := by
  obtain ⟨v,good⟩ := next_symbol ok dec k f alphabet (fun n => by
    obtain ⟨g,hg,okg⟩ := h n
    exact ⟨g,hg,all _,okg⟩)
  obtain ⟨g,hg,atv,_⟩ := good 0
  refine ⟨⟨g,?_⟩,hg⟩
  intro n
  obtain ⟨a,ha,va,oka⟩ := good n
  refine ⟨a,?_,oka⟩
  intro j hj
  by_cases lt : j < k
  · exact (hg _ lt).symm.trans (ha _ lt)
  · rw [show j = k by omega,atv,va]

theorem compact (alphabet : List V) (all : ∀ v, v ∈ alphabet)
    (dec : decreasing ok) (fin : cylinders ok)
    (each : ∀ n, ∃ g, ok n g) : ∃ f, ∀ n, ok n f := by
  obtain ⟨seed,_⟩ := each 0
  let Stage (k : Nat) := {g // extendible ok k g}
  have first : extendible ok 0 seed := by
    intro n
    obtain ⟨g,hg⟩ := each n
    exact ⟨g,fun _ e => by omega,hg⟩
  let seq : (k : Nat) → Stage k := Nat.rec (motive := Stage) ⟨seed,first⟩
    (fun k s => Classical.choose (extend ok dec alphabet all k s.val s.property))
  let limit (i : Nat) := (seq (i+1)).val i
  have consistent (k : Nat) : agree k (seq k).val (seq (k+1)).val :=
    Classical.choose_spec (extend ok dec alphabet all k (seq k).val (seq k).property)
  have fixed (k : Nat) : agree k (seq k).val limit := by
    induction k with
    | zero => intro j h; omega
    | succ k ih =>
      intro j hj
      by_cases lt : j < k
      · exact (consistent _ _ lt).symm.trans (ih _ lt)
      · rw [show j = k by omega]
  refine ⟨limit,fun n => ?_⟩
  obtain ⟨k,suffices'⟩ := fin n
  obtain ⟨g,agree',okg⟩ := (seq k).property n
  exact suffices' g limit (fun _ lt => (agree' _ lt).symm.trans (fixed k _ lt)) okg
end Codes

variable {X U A I H E O D V : Type} (p : Task X U A I H E O D)
  {S : I → Type} (m : Network S H E O D)

theorem all_horizons : safe p m ↔ ∀ n, horizon p m n := by
  refine ⟨safe_horizon _ _,?_⟩
  intro all z h
  have every : ∀ n, prefixOK p m n z := by
    induction h with
    | start init => exact fun n => all n _ init
    | step _ e ih => exact fun n => (ih (n+1)).2 _ e
  exact (every 1).1

/-- The finite support hypothesis must be established for the chosen coding.
    The code may represent an infinite family of history-dependent rules. -/
theorem coded_compactness (alphabet : List V) (all : ∀ v, v ∈ alphabet)
    (decode : (Nat → V) → Network S H E O D)
    (fin : Codes.cylinders (fun n code => horizon p (decode code) n)) :
    (∀ n, ∃ code, horizon p (decode code) n) ↔ ∃ code, safe p (decode code) := by
  constructor
  · intro each
    have dec : Codes.decreasing (fun n code => horizon p (decode code) n) :=
      fun n m le code pass z init => truncate p (decode code) m n le z (pass z init)
    obtain ⟨code,wins⟩ := Codes.compact _ alphabet all dec fin each
    exact ⟨code,(all_horizons _ _).mpr wins⟩
  · rintro ⟨code,ok⟩ n
    exact ⟨code,safe_horizon _ _ ok n⟩

#print axioms Codes.compact
#print axioms coded_compactness
end Distributed

/- A finite scheduling pattern forces a nonperiodic answer on unary input.
   The three hidden schedules in research/distributed.md give constraints
   on final queries after (n,n), (n,2n) or (n,2n+1) writable ticks. -/
namespace Distributed.Ticks

def obligations (f g : Nat → Bool) :=
  ∀ n, f n = g n ∧ f n = g (2*n) ∧ f n = !(g (2*n+1))

def digitParity (n : Nat) : Bool :=
  if n = 0 then false
  else if n % 2 = 0 then digitParity (n / 2)
  else !(digitParity (n / 2))
termination_by n
decreasing_by all_goals omega

theorem solution : obligations digitParity digitParity := by
  intro n
  refine ⟨rfl,?_,?_⟩
  · by_cases zero : n = 0
    · subst n; rfl
    · conv => rhs; rw [digitParity]
      simp only [show 2*n ≠ 0 by omega, show 2*n%2 = 0 by omega,
        show 2*n/2 = n by omega, ↓reduceIte]
  · conv => rhs; arg 1; rw [digitParity]
    simp only [show 2*n+1 ≠ 0 by omega, show (2*n+1)%2 ≠ 0 by omega,
      show (2*n+1)/2 = n by omega, ↓reduceIte,Bool.not_not]

theorem aperiodic (f g : Nat → Bool) (works : obligations f g) (start p : Nat)
    (positive : 0 < p) : ¬ ∀ n, start ≤ n → g n = g (n+p) := by
  have even (n) : g (2*n) = g n := (works n).2.1.symm.trans (works n).1
  have odd (n) : g (2*n+1) = !(g n) := by
    rw [← (works n).1,(works n).2.2,Bool.not_not]
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro periodic
    let q := p/2
    rcases (show p = 2*q ∨ p = 2*q+1 by unfold q; omega) with eq | eq
    · apply (ih q (by omega) (by omega))
      intro n hn
      have h := periodic (2*n) (by omega)
      rwa [show 2*n+p = 2*(n+q) by omega, even, even] at h
    · have step (n) (hn : start ≤ n) : g (n+q) = g (n+q+1) := by
        have h := periodic (2*n) (by omega)
        have h' := periodic (2*n+1) (by omega)
        rw [show 2*n+p = 2*(n+q)+1 by omega, even, odd] at h
        rw [show 2*n+1+p = 2*(n+q+1) by omega, odd, even] at h'
        rwa [h,Bool.not_not] at h'
      have h := step (2*start+q) (by omega)
      rw [show 2*start+q+q = 2*(start+q) by omega,even,odd] at h
      cases h' : g (start+q) <;> simp [h'] at h

theorem repetition {S : Type} (xs : List S) (s : Nat → S) (all : ∀ i, s i ∈ xs) :
    ∃ i j, i < j ∧ s i = s j := by
  induction xs generalizing s with
  | nil => have impossible := all 0; simp at impossible
  | cons a xs ih =>
    by_cases hit : ∃ n, s n = a
    · obtain ⟨n,hn⟩ := hit
      by_cases again : ∃ j, n < j ∧ s j = a
      · obtain ⟨j,lt,hj⟩ := again
        exact ⟨n,j,lt,hn.trans hj.symm⟩
      · obtain ⟨i,j,lt,same⟩ := ih (fun k => s (n+1+k)) (fun k =>
          (List.mem_cons.mp (all _)).resolve_left (fun h => again ⟨n+1+k,by omega,h⟩))
        exact ⟨n+1+i,n+1+j,by omega,same⟩
    · exact ih s (fun k => (List.mem_cons.mp (all k)).resolve_left (fun h => hit ⟨k,h⟩))

/-- The right site alone would need infinitely many distinct rows. -/
theorem no_finite {S : Type} (xs : List S) (all : ∀ s, s ∈ xs)
    (tick : S → S) (s : Nat → S) (next : ∀ n, s (n+1) = tick (s n))
    (ask : S → Bool) (f : Nat → Bool) :
    ¬ obligations f (fun n => ask (s n)) := by
  intro works
  obtain ⟨i,j,lt,eq⟩ := repetition xs s (fun _ => all _)
  have extend (k : Nat) : s (i+k) = s (j+k) := by
    induction k with
    | zero => exact eq
    | succ k ih => rw [← Nat.add_assoc,← Nat.add_assoc,next,next,ih]
  apply aperiodic _ _ works i (j-i) (by omega)
  intro n hn
  have same := extend (n-i)
  rw [show i+(n-i)=n by omega,show j+(n-i)=n+(j-i) by omega] at same
  exact congrArg ask same

#print axioms solution
#print axioms aperiodic
#print axioms no_finite
end Distributed.Ticks
