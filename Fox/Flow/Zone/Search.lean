import Fox.Flow.Zone.Reach

namespace Fox.Flow.Zone.Independent

variable {m : Model} {cs : Array Control} {n : Nat} {b : Bool}

-- Stop as soon as the answer is known. A budget failure can never
-- masquerade as an empty local set or an impossible combination.
private def anyOf {α} (test : α → Option Bool) : List α → Option Bool
  | [] => some false
  | x :: xs => match test x with
    | some false => anyOf test xs
    | other => other

private theorem anyOf_iff {α} {test : α → Option Bool} {P : α → Prop}
    (correct : ∀ x b, test x = some b → (b ↔ P x))
    {xs} (ok : anyOf test xs = some b) : b ↔ ∃ x ∈ xs, P x := by
  induction xs with
  | nil => cases ok; simp
  | cons x xs ih =>
    rw [anyOf] at ok
    cases hx : test x with
    | none => simp [hx] at ok
    | some v =>
      have fact := correct x v hx
      cases v <;> simp [hx] at ok fact
      · simpa [fact] using ih ok
      · subst b; exact iff_of_true rfl ⟨x,List.mem_cons_self,fact⟩

private def allOf {α} (test : α → Option Bool) (xs : List α) :=
  (anyOf (fun i => (test i).map (!·)) xs).map (!·)

private theorem allOf_iff {α} {test : α → Option Bool} {P : α → Prop}
    (correct : ∀ x b, test x = some b → (b ↔ P x))
    {xs} (ok : allOf test xs = some b) : b ↔ ∀ x ∈ xs, P x := by
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp ok
  have inv : ∀ x b, (test x).map (!·) = some b → (b ↔ ¬P x) := by
    intro x b eq
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp eq
    simpa using not_congr (correct x u hu)
  simpa using not_congr (anyOf_iff inv hv)

-- An inlet followed by a timeout is a common witness for a review or a
-- retry. Replay a few concrete attempts before computing a fixed point.
-- A miss says nothing about reachability and falls through to the solver.
private def trial (m : Model) (p : Population) (dt : Nat) (i := 0) : List Population :=
  if i < p.size ∧ Host.lock m p = none then
    let c := p[i]!
    let es := match firstDue m (Host.advance m c dt) with
      | some a => [(a,Record.mk "after" [])]
      | none => (inputs m c (fun _ => true)).take 8
    es.filterMap fun e =>
      match batch m p i (Host.atDelay m c dt) e with
      | .ok (some b) => some b.population
      | _ => none
  else []

private theorem trial_step {p q : Population} {dt i : Nat} (ok : q ∈ trial m p dt i) :
    Host.Step m p q := by
  unfold trial at ok
  split at ok
  · rename_i h
    obtain ⟨e,he,hb⟩ := List.mem_filterMap.mp ok
    refine ⟨⟨i,Host.atDelay m p[i]! dt,e⟩,?_,?_⟩
    · simp only [Host.Permitted,h.2]
      refine ⟨h.1,dt,rfl,?_⟩
      cases eq : firstDue m (Host.advance m p[i]! dt) with
      | some a => simpa [eq] using he
      | none =>
        rw [eq] at he
        exact (inputs_iff.mp (List.mem_of_mem_take he)).1
    · dsimp only at hb ⊢
      split at hb
      · rename_i b eq
        exact ⟨b,eq,Option.some.inj hb⟩
      · contradiction
  · contradiction

-- Try a short run of requests and their first expiries. A deadlock
-- needs an unfinished population and an exhaustive empty successor
-- list. Never enumerate time here while a deadline remains active.
private def drain (m : Model) (p : Population) (i : Nat) : Nat → Population
  | 0 => p
  | fuel+1 =>
    if i < p.size then
      let dt := (deadlines m p[i]!).min?.getD 0
      match (trial m p dt i).head? with
      | none => drain m p (i+1) fuel
      | some q => drain m q i fuel
    else p

private theorem drain_reachable {p : Population} (hp : Host.Reachable m n p) (i fuel : Nat) :
    Host.Reachable m n (drain m p i fuel) := by
  induction fuel generalizing p i with
  | zero => exact hp
  | succ k ih =>
    rw [drain]
    split
    · dsimp only
      split
      · exact ih hp _
      · rename_i q h
        exact ih (hp.next (trial_step (List.mem_of_mem_head? h))) _
    exact hp

private def probe (m : Model) (n : Nat) :=
  drain m (initial m n) 0 (min 16 ((2*m.roles.length+1)*n))

def blocked (m : Model) (n := 1) :=
  let p := probe m n
  p.all (fun c => (deadlines m c).isEmpty) && !p.all m.finished &&
    match successors m p with
    | .ok [] => true
    | _ => false

theorem blocked_sound (ok : blocked m n) :
    Possible m n (Host.Holds m (.atom .deadlock)) := by
  let p := probe m n
  unfold blocked at ok
  dsimp only at ok
  obtain ⟨done,empty⟩ := Bool.and_eq_true_iff.mp ok
  have unfinished : ¬p.all m.finished := by simpa using (Bool.and_eq_true_iff.mp done).2
  have no : successors m p = .ok [] := by split at empty <;> first | assumption | contradiction
  refine ⟨p,drain_reachable .initial _ _,?_,unfinished⟩
  rintro ⟨q,hq⟩
  exact List.not_mem_nil ((successors_spec no).2 q |>.mpr hq)

private def quick (s : System) (x : Sets) : Bool :=
  (trial s.model (initial s.model 1) 0).any fun p =>
    s.contains x p || match (deadlines s.model p[0]!).min? with
      | some dt => (trial s.model p dt).any (s.contains x)
      | none => false

private theorem quick_sound {s : System} {x : Sets} (ok : quick s x) : Can s x := by
  obtain ⟨p,hp,atP⟩ := List.any_eq_true.mp ok
  have reached := Host.Reachable.next .initial (trial_step hp)
  rcases Bool.or_eq_true_iff.mp atP with hit | later
  · exact ⟨p,reached,(s.contains_iff ..).mp hit⟩
  split at later
  · obtain ⟨q,hq,hit⟩ := List.any_eq_true.mp later
    exact ⟨q,reached.next (trial_step hq),(s.contains_iff ..).mp hit⟩
  · contradiction

def can (s : System) (x : Sets) : Option Bool := do
  let start := initial s.model 1
  if s.contains x start then return true
  if quick s x then return true
  let out ← s.solver.iterate false s.full x 64
  return s.contains out start

theorem can_iff (h : valid m cs 1) (x : Sets) (ok : can (system m cs) x = some b) :
    b ↔ Can (system m cs) x := by
  let s := system m cs
  unfold can at ok
  dsimp only at ok
  split at ok
  · rename_i mem
    cases ok
    exact iff_of_true rfl ⟨_,.initial,(s.contains_iff ..).mp mem⟩
  split at ok
  · rename_i hit
    cases ok
    exact iff_of_true rfl (quick_sound hit)
  · cases eq : s.solver.iterate false s.full x 64 with
    | none => simp [s,eq] at ok
    | some out =>
      have eqb : s.contains out (initial m 1) = b := by simp [s,eq] at ok; exact ok
      rw [← eqb,System.contains_iff]
      have one := (adequate h).sound
      have all : Solver.Represents m 1 s.Mem s.full (fun _ => True) :=
        fun q hq => iff_true_intro (one.full q hq)
      have pred : Solver.Represents m 1 s.Mem x (s.Mem x) := fun _ _ => Iff.rfl
      exact (one.until_correct all pred eq _ .initial).trans until_iff

def possible (s : System) (xs : Family n) :=
  anyOf (fun x => anyOf (fun last =>
    allOf (fun j => can s (requirement s x last j)) (List.finRange n)) (List.finRange n)) xs

theorem search_iff (sep : Local m) (h : valid m cs 1) (pos : 0 < n) (xs : Family n)
    (ok : possible (system m cs) xs = some b) :
    b ↔ Possible m n (Mem (system m cs) xs) := by
  have per (x : Rect n) (v) (eq : anyOf (fun last => allOf (fun j =>
      can (system m cs) (requirement (system m cs) x last j)) (List.finRange n)) (List.finRange n)
        = some v) : v ↔ Possible m n (Accept (system m cs) x) := by
    rw [possible_iff sep h pos]
    have atLast (last : Fin n) (u) (ok : allOf (fun j =>
        can (system m cs) (requirement (system m cs) x last j)) (List.finRange n) = some u) :
        u ↔ ∀ j, Can (system m cs) (requirement (system m cs) x last j) := by
      simpa using allOf_iff (P := fun j => Can (system m cs) (requirement (system m cs) x last j))
        (fun j _ => can_iff h _) ok
    simpa using anyOf_iff atLast eq
  rw [anyOf_iff per ok]
  unfold Possible Mem
  grind

def eventually (s : System) (n : Nat) (a : Assertion) : Option Bool := do
  let xs ← (solver s n).eval 64 a
  possible s xs

theorem eventually_iff (sep : Local m) (h : valid m cs 1) (pos : 0 < n) (a : Assertion)
    (ok : eventually (system m cs) n a = some b) :
    b ↔ Possible m n (fun p => Host.Holds m a p) := by
  simp [eventually,Option.bind_eq_some_iff] at ok
  obtain ⟨xs,eq,result⟩ := ok
  rw [search_iff sep h pos xs result]
  have same := (sound sep h).eval_correct a eq
  exact exists_congr fun p => and_congr_right (same p)

def evaluate (s : System) (n : Nat) (a : Assertion) : Option Bool :=
  match a with
  | .eventually false goal => eventually s n goal
  | .always true goal => (eventually s n (.neg goal)).map (!·)
  | other => general s n other

theorem evaluate_sound (sep : Local m) (h : valid m cs 1) (pos : 0 < n) (a : Assertion)
    (ok : evaluate (system m cs) n a = some true) :
    Host.Holds m a (initial m n) := by
  unfold evaluate at ok
  split at ok
  · rename_i goal
    have result := until_iff.mpr ((eventually_iff sep h pos goal ok).mp rfl)
    simpa [Solver.Until,Host.Holds] using result
  · rename_i goal
    obtain ⟨v,eq,hv⟩ := Option.map_eq_some_iff.mp ok
    have no : ¬Possible m n (fun p => Host.Holds m (.neg goal) p) := by
      intro yes
      have := (eventually_iff sep h pos _ eq).mpr yes
      simp [this] at hv
    intro u walk k
    apply Classical.byContradiction
    intro bad
    exact no (until_iff.mp ⟨u,walk,k,bad,fun _ _ => trivial⟩)
  · exact general_sound sep h _ ok

end Fox.Flow.Zone.Independent
namespace Fox.Flow.Zone

-- The outer EF only asks about the initial population. As soon as it
-- lies in the backward search, no larger fixed point is needed. A
-- negative result still requires closure under all predecessors.
def seek (s : System) (x : Sets) : Nat → Option Bool
  | 0 => none
  | fuel+1 =>
    if s.contains x (initial s.model s.count) then some true else
    let more := s.solver.meet s.full (s.solver.step false x)
    if s.solver.subset more x then some false else
    let larger := s.solver.join x more
    if s.solver.fits larger then seek s larger fuel else none

variable {s : System} {rep : Sets → Solver.Predicate → Prop} {b : Bool}

theorem seek_iff (h : s.solver.Logic s.model s.count rep)
    (start : ∀ {x P}, rep x P → (s.contains x (initial s.model s.count) ↔ P (initial s.model s.count)))
    {x : Sets} {P : Solver.Predicate} {fuel : Nat} (hx : rep x P)
    (ok : seek s x fuel = some b) : b ↔ Independent.Possible s.model s.count P := by
  induction fuel generalizing x P with
  | zero => contradiction
  | succ k ih =>
    rw [seek] at ok
    split at ok
    · rename_i hit
      cases ok
      exact iff_of_true rfl ⟨_,.initial,(start hx).mp hit⟩
    rename_i miss
    have more := h.meet h.full (h.step false hx)
    dsimp only at ok
    split at ok
    · rename_i sub
      cases ok
      apply iff_of_false (by decide)
      rintro ⟨p,hp,atP⟩
      apply miss
      apply (start hx).mpr
      induction hp with
      | initial => exact atP
      | next reach edge ih => exact ih (h.subset more hx sub _ reach ⟨trivial,_,.inl edge,atP⟩)
    split at ok
    · rw [ih (h.join hx more) ok]
      constructor
      · rintro ⟨p,hp,hit|⟨_,q,e,hit⟩⟩
        · exact ⟨p,hp,hit⟩
        · exact ⟨q,Solver.reach hp e,hit⟩
      · rintro ⟨p,hp,hit⟩
        exact ⟨p,hp,.inl hit⟩
    · contradiction

def findGoal (s : System) (a : Assertion) : Option Bool := do
  if a == .atom .deadlock && Independent.blocked s.model s.count then return true
  let x ← s.solver.eval 64 a
  seek s x 64

def evaluate (s : System) (a : Assertion) : Option Bool :=
  match a with
  | .eventually false goal => findGoal s goal
  | .always true goal => (findGoal s (.neg goal)).map (!·)
  | other => (s.solver.eval 64 other).map fun x => s.contains x (initial s.model s.count)

theorem evaluate_iff (h : s.solver.Logic s.model s.count rep)
    (start : ∀ {x P}, rep x P → (s.contains x (initial s.model s.count) ↔ P (initial s.model s.count)))
    (a : Assertion)
    (atoms : ∀ o ∈ Solver.observations a, rep (s.solver.atom o) (fun p => Host.Atom s.model p o))
    (ok : evaluate s a = some b) :
    b ↔ Host.Holds s.model a (initial s.model s.count) := by
  have found (g : Assertion) (same : Solver.observations g = Solver.observations a)
      {v : Bool} (res : findGoal s g = some v) :
      v ↔ Independent.Possible s.model s.count (Host.Holds s.model g) := by
    unfold findGoal at res
    split at res
    · rename_i h
      simp only [Bool.and_eq_true,beq_iff_eq] at h
      obtain ⟨rfl,dead⟩ := h
      cases res
      exact iff_of_true rfl (Independent.blocked_sound dead)
    simp [Option.bind_eq_some_iff] at res
    obtain ⟨x,hx,hit⟩ := res
    exact seek_iff h start (h.eval_correct g (same.symm ▸ atoms) hx) hit
  unfold evaluate at ok
  split at ok
  · rename_i goal
    rw [found goal rfl ok,← Independent.until_iff]
    simp [Host.Holds,Solver.Until]
  · rename_i goal
    obtain ⟨v,eq,rfl⟩ := Option.map_eq_some_iff.mp ok
    have no := not_congr (found (.neg goal) rfl eq)
    rw [← Independent.until_iff] at no
    simpa [Host.Holds,Solver.Until,Host.Over,Classical.not_forall] using no
  · obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact start (h.eval_correct _ atoms hx)

end Fox.Flow.Zone
