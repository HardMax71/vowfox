import Boundary

/- Certificates and a terminating comparison for two deterministic finite
   controls. Private states can have different types. Only replies are public. -/
namespace Compare

structure Machine (S E O : Type) where
  states : List S
  move : S → E → S
  emit : S → E → O

variable {L R S E O : Type}

def Machine.trace (m : Machine S E O) (s : S) : List E → List O
  | [] => []
  | e :: xs => m.emit s e :: m.trace (m.move s e) xs

def Machine.Closed (m : Machine S E O) (es : List E) :=
  ∀ s ∈ m.states, ∀ e ∈ es, m.move s e ∈ m.states

structure Problem (L R E O : Type) where
  alphabet : List E
  left : Machine L E O
  right : Machine R E O

namespace Problem
variable (d : Problem L R E O)

def Future (p : L × R) :=
  ∀ xs : List E, (∀ e ∈ xs, e ∈ d.alphabet) →
    d.left.trace p.1 xs = d.right.trace p.2 xs

def Through (n : Nat) (p : L × R) :=
  ∀ xs : List E, (∀ e ∈ xs, e ∈ d.alphabet) → xs.length ≤ n →
    d.left.trace p.1 xs = d.right.trace p.2 xs

def next (p : L × R) (e : E) := (d.left.move p.1 e, d.right.move p.2 e)

def pairs := d.left.states.flatMap fun s => d.right.states.map (s,·)

theorem mem_pairs (p : L × R) :
    p ∈ d.pairs ↔ p.1 ∈ d.left.states ∧ p.2 ∈ d.right.states := by
  cases p
  simp [pairs]

variable [DecidableEq L] [DecidableEq R] [DecidableEq O]

def compatible (r : List (L × R)) (p : L × R) : Bool :=
  d.alphabet.all fun e =>
    decide (d.left.emit p.1 e = d.right.emit p.2 e) && decide (d.next p e ∈ r)

/-- Check the starting pair and every submitted row on the declared alphabet. -/
def check (p : L × R) (r : List (L × R)) : Bool :=
  decide (p ∈ r) && r.all fun q => decide (q ∈ d.pairs) && d.compatible r q

private theorem row (r : List (L × R)) (p : L × R) :
    d.compatible r p = true ↔ ∀ e ∈ d.alphabet,
      d.left.emit p.1 e = d.right.emit p.2 e ∧ d.next p e ∈ r := by
  simp [compatible,List.all_eq_true]

theorem sound {p : L × R} {r : List (L × R)} (ok : d.check p r = true) :
    d.Future p := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,row] at ok
  obtain ⟨start,rows⟩ := ok
  intro xs valid
  induction xs generalizing p with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨out,inside⟩ := (rows p start).2 e (valid e (by simp))
    rw [Machine.trace,Machine.trace,out]
    exact congrArg _ (ih inside (fun x mem => valid x (by simp [mem])))

def prune (r : List (L × R)) := r.filter (d.compatible r)

theorem prune_through {n : Nat} {r : List (L × R)} (prev : ∀ q ∈ r, d.Through n q) :
    ∀ q ∈ d.prune r, d.Through (n+1) q := by
  intro q hq xs valid len
  cases xs with
  | nil => rfl
  | cons e xs =>
    obtain ⟨he,hxs⟩ := List.forall_mem_cons.mp valid
    obtain ⟨eq,mem⟩ := (d.row r q).mp (List.mem_filter.mp hq).2 e he
    rw [Machine.trace,Machine.trace,eq]
    exact congrArg _ (prev _ mem xs hxs (Nat.le_of_succ_le_succ len))

/-- A changing pass deletes at least one pair. -/
def refinePairs : Nat → List (L × R) → List (L × R)
  | 0, r => r
  | fuel + 1, r =>
    let t := d.prune r
    if t.length < r.length then refinePairs fuel t else r

def solve := d.refinePairs d.pairs.length d.pairs

private theorem fixed (fuel : Nat) (r : List (L × R)) (h : r.length ≤ fuel) :
    d.refinePairs fuel r ⊆ r ∧ d.prune (d.refinePairs fuel r) = d.refinePairs fuel r := by
  induction fuel generalizing r with
  | zero =>
    have : r = [] := by simpa using h
    subst r
    exact ⟨fun _ h => h,rfl⟩
  | succ n ih =>
    have sub : (d.prune r).Sublist r := List.filter_sublist
    rw [refinePairs]
    dsimp only
    split
    · obtain ⟨smaller,stable⟩ := ih (d.prune r) (by omega)
      exact ⟨smaller.trans sub.subset,stable⟩
    · exact ⟨fun _ h => h,sub.eq_of_length_le (by omega)⟩

/-- The computed relation can also be submitted to the independent checker. -/
theorem certificate {p : L × R} (h : p ∈ d.solve) : d.check p d.solve = true := by
  have fix : d.solve ⊆ d.pairs ∧ d.prune d.solve = d.solve :=
    d.fixed _ _ (Nat.le_refl _)
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  exact ⟨h,fun q hq => ⟨fix.1 hq,List.filter_eq_self.mp fix.2 q hq⟩⟩

private theorem keep (hl : d.left.Closed d.alphabet) (hr : d.right.Closed d.alphabet)
    (fuel depth : Nat) (r : List (L × R))
    (covers : ∀ q ∈ d.pairs, d.Through depth q → q ∈ r) :
    ∀ q ∈ d.pairs, d.Through (depth + fuel) q → q ∈ d.refinePairs fuel r := by
  induction fuel generalizing depth r with
  | zero => exact covers
  | succ n ih =>
    rw [refinePairs]
    dsimp only
    split
    · rw [show depth + (n+1) = depth + 1 + n by omega]
      apply ih
      intro q hq same
      refine List.mem_filter.mpr ⟨covers q hq (fun xs ok _ => same xs ok (by omega)),
        (d.row _ _).mpr ?_⟩
      intro e he
      have step (xs : List E) (legal : ∀ x ∈ xs, x ∈ d.alphabet) (h : xs.length ≤ depth) :=
        List.cons.inj (same (e :: xs) (List.forall_mem_cons.mpr ⟨he,legal⟩)
          (Nat.succ_le_succ h))
      refine ⟨(step [] (by simp) (Nat.zero_le _)).1,covers _ ((d.mem_pairs _).mpr ?_) ?_⟩
      · obtain ⟨l,r'⟩ := (d.mem_pairs _).mp hq
        exact ⟨hl _ l e he,hr _ r' e he⟩
      · exact fun xs valid h => (step xs valid h).2
    · exact fun q hq same => covers q hq (fun xs ok _ => same xs ok (by omega))

theorem bounded (hl : d.left.Closed d.alphabet) (hr : d.right.Closed d.alphabet)
    {p : L × R} (hp : p ∈ d.pairs) (same : d.Through d.pairs.length p) : p ∈ d.solve := by
  apply d.keep hl hr _ 0 _ (fun _ mem _ => mem) p hp
  simpa using same

theorem solve_iff (hl : d.left.Closed d.alphabet) (hr : d.right.Closed d.alphabet)
    {p : L × R} (hp : p ∈ d.pairs) : p ∈ d.solve ↔ d.Future p :=
  ⟨fun h => d.sound (d.certificate h),
   fun same => d.bounded hl hr hp (fun xs ok _ => same xs ok)⟩

/-- Every inequivalent declared pair has a legal witness of length at most
    the size of the product. The search itself only visits pairs and inputs. -/
theorem distinguish (hl : d.left.Closed d.alphabet) (hr : d.right.Closed d.alphabet)
    {p : L × R} (hp : p ∈ d.pairs) (miss : p ∉ d.solve) :
    ∃ xs : List E, (∀ e ∈ xs, e ∈ d.alphabet) ∧ xs.length ≤ d.pairs.length ∧
      d.left.trace p.1 xs ≠ d.right.trace p.2 xs := by
  apply Classical.byContradiction
  intro noWitness
  apply miss
  apply d.bounded hl hr hp
  exact fun xs ok len => Decidable.byContradiction fun diff => noWitness ⟨xs,ok,len,diff⟩

theorem check_iff (hl : d.left.Closed d.alphabet) (hr : d.right.Closed d.alphabet)
    {p : L × R} (hp : p ∈ d.pairs) :
    (∃ r, d.check p r = true) ↔ d.Future p :=
  ⟨fun ⟨_,ok⟩ => d.sound ok,
   fun same => ⟨d.solve,d.certificate ((d.solve_iff hl hr hp).mpr same)⟩⟩

end Problem
#print axioms Problem.check_iff
#print axioms Problem.solve_iff
#print axioms Problem.distinguish

open Tables Realize Boundary

scoped instance : DecidableEq Visible
  | .error a, .error b => decidable_of_iff (a = b) (by simp)
  | .ok a, .ok b => decidable_of_iff (a = b) (by simp)
  | .error _, .ok _ | .ok _, .error _ => isFalse (by simp)

def machine (ss : List String) (g : TableFn) : Machine String String Visible :=
  ⟨ss,step g,fun s e => observe (answer (g s e))⟩

def tables (es ss ts : List String) (g k : TableFn) : Problem String String String Visible :=
  ⟨es,machine ss g,machine ts k⟩

def visibleRun (ss es ws : List String) (g : TableFn) (s : String) (xs : List String) :=
  (run (program ss es ws g) (bare s) xs).map (List.map observe)

variable {es ss ts ws vs : List String} {g k : TableFn} {s t : String}

theorem run_trace (h : Closed ss es ws g) (hs : s ∈ ss) {xs : List String}
    (legal : Good es xs) :
    visibleRun ss es ws g s xs = .ok ((machine ss g).trace s xs) := by
  unfold visibleRun
  rw [all_traces _ _ _ _ (reachable h) s hs xs legal]
  suffices eq : (reference g s xs).map observe = (machine ss g).trace s xs by
    exact congrArg Except.ok eq
  clear hs legal
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih =>
    rw [reference,List.map_cons,Machine.trace,ih]
    rfl

/-- Two closed, complete Fox tables are interchangeable at the proposed
    states for these observations exactly when some certificate passes. -/
theorem tables_iff (hg : Closed ss es ws g) (hk : Closed ts es vs k)
    (hs : s ∈ ss) (ht : t ∈ ts) :
    (∃ r, (tables es ss ts g k).check (s,t) r = true) ↔
      ∀ xs, Good es xs → visibleRun ss es ws g s xs = visibleRun ts es vs k t xs := by
  let d := tables es ss ts g k
  rw [d.check_iff (reachable hg) (reachable hk) ((d.mem_pairs (s,t)).mpr ⟨hs,ht⟩)]
  constructor
  · intro same xs legal
    rw [run_trace hg hs legal,run_trace hk ht legal]
    exact congrArg Except.ok (same xs legal)
  · intro same xs legal
    have eq := same xs legal
    rw [run_trace hg hs legal,run_trace hk ht legal] at eq
    exact Except.ok.inj eq

#print axioms tables_iff

namespace Draft

def events := ["Open","Edit","Publish"]
def sinks := ["Archive","Notify"]
def small := ["fresh","Ready"]
def large := ["fresh","First","Edited"]

def merged : TableFn
  | "fresh", "Open" => .accept "Ready" []
  | "fresh", _ => .refuse "NotOpen"
  | _, "Open" => .refuse "AlreadyOpen"
  | _, "Edit" => .accept "Ready" []
  | _, _ => .accept "Ready" ["Archive","Notify"]

def split (changeReason reverseWork : Bool) : TableFn
  | "fresh", "Open" => .accept "First" []
  | "fresh", _ => .refuse "NotOpen"
  | s, "Open" => .refuse (if s == "Edited" && changeReason then "AlreadyEdited" else "AlreadyOpen")
  | _, "Edit" => .accept "Edited" []
  | s, _ => .accept "First" (if s == "Edited" && reverseWork
                              then ["Notify","Archive"] else ["Archive","Notify"])

theorem small_closed : Closed small events sinks merged := by
  refine ⟨by decide,by decide,by decide,by decide,⟨"Open",by decide,"Ready",[],rfl⟩,?_⟩
  intro s hs e he
  simp [small,events] at hs he
  rcases hs with rfl | rfl <;> rcases he with rfl | rfl | rfl <;>
    simp [merged] <;> decide

theorem large_closed (a b : Bool) : Closed large events sinks (split a b) := by
  refine ⟨by decide,by decide,by decide,by decide,⟨"Open",by decide,"First",[],rfl⟩,?_⟩
  intro s hs e he
  simp [large,events] at hs he
  rcases hs with rfl | rfl | rfl <;> rcases he with rfl | rfl | rfl <;>
    cases a <;> cases b <;> simp [split] <;> decide

def test (a b : Bool) := tables events small large merged (split a b)
def start := ("fresh","fresh")
def witness := [start,("Ready","First"),("Ready","Edited")]

theorem passes : (test false false).check start witness = true := by decide

theorem computed : (test false false).solve = witness := by decide

theorem interchangeable :
    Fox.Correct (program small events sinks merged) ∧
    Fox.Correct (program large events sinks (split false false)) ∧
    ∀ xs, Good events xs →
      visibleRun small events sinks merged "fresh" xs =
      visibleRun large events sinks (split false false) "fresh" xs :=
  ⟨correct small_closed, correct (large_closed false false),
    (tables_iff small_closed (large_closed false false) small_closed.fresh
      (large_closed false false).fresh).mp ⟨witness,passes⟩⟩

/-- Both changes are invisible through two events. Check two rounds on
    the product, without enumerating any histories. -/
theorem short (a b : Bool) : (test a b).Through 2 start := by
  have zero : ∀ p ∈ (test a b).pairs, (test a b).Through 0 p := by
    intro p _ xs _ len
    have : xs = [] := by simpa using len
    subst xs
    rfl
  apply (test a b).prune_through ((test a b).prune_through zero)
  cases a <;> cases b <;> decide

theorem reason :
    visibleRun small events sinks merged "fresh" ["Open","Edit","Open"] =
      .ok [.ok [],.ok [],.error "AlreadyOpen"] ∧
    visibleRun large events sinks (split true false) "fresh" ["Open","Edit","Open"] =
      .ok [.ok [],.ok [],.error "AlreadyEdited"] := by
  have legal : Good events ["Open","Edit","Open"] := by unfold Good; decide
  rw [run_trace small_closed small_closed.fresh legal,
      run_trace (large_closed true false) (large_closed true false).fresh legal]
  exact ⟨rfl,rfl⟩

theorem order :
    visibleRun small events sinks merged "fresh" ["Open","Edit","Publish"] =
      .ok [.ok [],.ok [],.ok ["Archive","Notify"]] ∧
    visibleRun large events sinks (split false true) "fresh" ["Open","Edit","Publish"] =
      .ok [.ok [],.ok [],.ok ["Notify","Archive"]] := by
  have legal : Good events ["Open","Edit","Publish"] := by unfold Good; decide
  rw [run_trace small_closed small_closed.fresh legal,
      run_trace (large_closed false true) (large_closed false true).fresh legal]
  exact ⟨rfl,rfl⟩

theorem rejected : start ∉ (test true false).solve ∧ start ∉ (test false true).solve := by
  decide

#print axioms passes
#print axioms computed
#print axioms interchangeable
#print axioms short
#print axioms reason
#print axioms order
#print axioms rejected
end Draft
end Compare
