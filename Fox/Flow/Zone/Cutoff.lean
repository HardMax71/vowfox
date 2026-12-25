import Fox.Flow.Zone.Deadlock
import Fox.Flow.Zone.Paths
import Fox.Flow.Zone.Next
import Fox.Flow.Zone.Alternation
import Fox.Flow.Zone.Symmetry

/- The cardinality of a local reachability query depends on the number
   of named cases, not the largest case index. Include enough slots for
   batch safety even when the query mentions fewer cases. -/
namespace Fox.Flow.Zone.Cutoff
open Independent

variable {xs : List Nat} {m : Model} {p q : Population} {n k : Nat} {a b : Assertion}

def indices (a : Assertion) := ((Solver.observations a).flatMap Orbit.references).eraseDups

private def slot (xs : List Nat) (i : Nat) :=
  if 0 < i ∧ i-1 ∈ xs then some (xs.idxOf (i-1)+1) else none

private def original (xs : List Nat) (j : Nat) :=
  if j-1 ∈ xs.map xs.idxOf then some (xs[j-1]!+1) else none

private theorem inverse (i j) (hit : slot xs i = some j) : original xs j = some i := by
  simp [slot] at hit
  obtain ⟨⟨lt,mem⟩,rfl⟩ := hit
  have found : xs.idxOf (i-1) ∈ xs.map xs.idxOf := List.mem_map_of_mem mem
  simp only [original,Nat.add_sub_cancel,found,if_true,lookup mem,Nat.sub_add_cancel lt]

private theorem slot_index (i j) (hit : slot xs i = some j) :
    i-1 ∈ xs ∧ xs.idxOf (i-1) = j-1 := by
  simp [slot] at hit
  obtain ⟨⟨_,mem⟩,rfl⟩ := hit
  exact ⟨mem,rfl⟩

private theorem original_index (i j) (hit : original xs i = some j) :
    i-1 ∈ xs.map xs.idxOf ∧ xs[i-1]! = j-1 := by
  unfold original at hit
  split at hit
  · rename_i mem
    cases hit
    exact ⟨mem,rfl⟩
  contradiction

theorem fragment_iff {pos : Bool} (free : idle m)
    (h : xs.Nodup) (bounds : ∀ i ∈ xs, i < n) (fits : xs.length ≤ k)
    (eq : fragment (slot xs) pos a = some b) :
    Host.Holds m a (initial m n) ↔ Host.Holds m b (initial m k) := by
  have forward := fragment_sound (simulation (n := n) (k := k) (xs := xs) (f := xs.idxOf))
    (by
      intro p q rel i j hit
      obtain ⟨mem,h⟩ := slot_index _ _ hit
      rw [← h,rel.2.2.same _ mem]) eq
    (p := initial m n) (q := initial m k) ⟨.initial,.initial,initial_view free (compact h bounds fits)⟩
  have back := fragment_sound (simulation (n := k) (k := n) (xs := xs.map xs.idxOf)
      (f := fun j => xs[j]!))
    (by
      intro p q rel j i hit
      obtain ⟨mem,h⟩ := original_index _ _ hit
      rw [← h,rel.2.2.same _ mem]) (fragment_inverse inverse eq)
    (p := initial m k) (q := initial m n) ⟨.initial,.initial,initial_view free (expand h bounds fits)⟩
  cases pos <;> simp [signed] at forward back <;> grind

-- Top-level Boolean combinations may mix existential and universal
-- branches. Each branch has its own path from the same fresh state.
def translate (xs : List Nat) : Assertion → Option Assertion
  | .neg a => return .neg (← translate xs a)
  | .meet a b => return .meet (← translate xs a) (← translate xs b)
  | .join a b => return .join (← translate xs a) (← translate xs b)
  | .implies a b => return .implies (← translate xs a) (← translate xs b)
  | a => fragment (slot xs) true a <|> fragment (slot xs) false a

theorem translate_iff (free : idle m)
    (h : xs.Nodup) (bounds : ∀ i ∈ xs, i < n) (fits : xs.length ≤ k)
    (eq : translate xs a = some b) :
    Host.Holds m a (initial m n) ↔ Host.Holds m b (initial m k) := by
  have leaf {a b} (r : (fragment (slot xs) true a <|> fragment (slot xs) false a) = some b) :
      Host.Holds m a (initial m n) ↔ Host.Holds m b (initial m k) := by
    cases e : fragment (slot xs) true a with
    | none => rw [e] at r; exact fragment_iff (pos := false) free h bounds fits r
    | some x =>
      rw [e] at r
      change some x = some b at r
      cases r
      exact fragment_iff free h bounds fits e
  induction a generalizing b with
  | neg a ih =>
    simp [translate,Option.bind_eq_some_iff] at eq
    obtain ⟨_,ha,rfl⟩ := eq
    simp [Host.Holds,ih ha]
  | meet a b ih il | join a b ih il | implies a b ih il =>
    simp [translate,Option.bind_eq_some_iff] at eq
    obtain ⟨_,ha,_,hb,rfl⟩ := eq
    simp [Host.Holds,ih ha,il hb]
  | _ => exact leaf eq

def nextQuery (xs : List Nat) : Assertion → Option Assertion
  | .next all a => (fragment (slot xs) (!all) a).map (.next all)
  | _ => none

def needed (xs : List Nat) : Assertion → Nat
  | .next .. => xs.length + 1
  | _ => xs.length

theorem next_iff (free : idle m)
    (h : xs.Nodup) (bounds : ∀ i ∈ xs, i < n) (fits : needed xs a ≤ k) (lt : k < n)
    (eq : nextQuery xs a = some b) :
    Host.Holds m a (initial m n) ↔ Host.Holds m b (initial m k) := by
  unfold nextQuery at eq
  split at eq
  · rename_i all a
    obtain ⟨b,ha,rfl⟩ := Option.map_eq_some_iff.mp eq
    change xs.length < k at fits
    have forward := first_map (all := all) free (compact h bounds (k := k) (Nat.le_of_lt fits))
      (by omega) fits slot_index ha
    have back := first_map (all := all) free (expand h bounds (k := k) (Nat.le_of_lt fits))
      (by omega) (by rw [List.length_map]; omega) original_index (fragment_inverse inverse ha)
    rw [first_iff,first_iff]
    split
    · exact not_congr ⟨forward,back⟩
    exact ⟨forward,back⟩
  contradiction

private theorem enough (xs : List Nat) (a : Assertion) : xs.length ≤ needed xs a := by
  cases a <;> simp [needed]

private def limit : Table (Nat × List Endpoint) → Nat
  | [] => 1
  | (_,c,_) :: cs => max (c+1) (limit cs)

private theorem covers_limit (m : Model) (r : Nat) :
    0 < max r (limit m.capacities) ∧
    ∀ item ∈ m.capacities, item.2.1 < max r (limit m.capacities) := by
  induction m.capacities with
  | nil => simp [limit]; omega
  | cons item rest ih =>
    obtain ⟨_,c,_⟩ := item
    simp only [limit,List.mem_cons] at *
    refine ⟨by omega,?_⟩
    rintro item (rfl|mem)
    · simp; omega
    · have := ih.2 item mem; omega

def reserve (m : Model) := if mayExpire m then limit m.capacities else 1

private theorem covers (m : Model) (r : Nat) : Covers m (max r (reserve m)) := by
  unfold reserve
  split
  · exact ⟨(covers_limit m r).1,fun _ => (covers_limit m r).2⟩
  · rename_i h; exact ⟨by omega,fun a => (h a).elim⟩

private def freshExtra : Assertion → Nat
  | .eventually true (.atom (.finished none)) | .always false (.neg (.atom (.finished none))) => 1
  | _ => 0

private def progress (m : Model) (xs : List Nat) : Assertion → Option Assertion
  | .eventually false (.atom .deadlock) =>
    if releases m then some (.eventually false (.atom .deadlock)) else none
  | .always true (.neg (.atom .deadlock)) =>
    if releases m then some (.always true (.neg (.atom .deadlock))) else none
  | .always true (.eventually false (.atom (.finished none))) =>
    if releases m then some (.always true (.eventually false (.atom (.finished none)))) else none
  | .always true p => (response (slot xs) p).map (.always true)
  | .eventually true (.atom (.finished none)) =>
    if releases m then some (.eventually true (.atom (.finished none))) else none
  | .always false (.neg (.atom (.finished none))) =>
    if releases m then some (.always false (.neg (.atom (.finished none)))) else none
  | p => paths (slot xs) p

private theorem progress_iff (free : idle m)
    (h : xs.Nodup) (bounds : ∀ i ∈ xs, i < n)
    (slots : xs.length + freshExtra a + capacitySum m + 1 ≤ k) (lt : k < n)
    (eq : progress m xs a = some b) :
    Host.Holds m a (initial m n) ↔ Host.Holds m b (initial m k) := by
  have room : xs.length + capacitySum m + 1 ≤ k := by omega
  have never (valid : releases m) (need : capacitySum m + 2 ≤ k) :
      Forever m (fun x => ¬x.all m.finished) (initial m n) ↔
      Forever m (fun x => ¬x.all m.finished) (initial m k) :=
    ⟨never_finish_map free valid need,never_finish_map free valid (by omega)⟩
  have dead (valid : releases m) : Dead m n ↔ Dead m k :=
    ⟨dead_map free valid (by omega) (by omega),dead_map free valid (by omega) (by omega)⟩
  unfold progress at eq
  split at eq
  · split at eq
    · rename_i valid
      cases eq
      have reach (d : Nat) : Host.Holds m (.eventually false (.atom .deadlock)) (initial m d) ↔ Dead m d := by
        simpa [Dead,Host.Holds,Host.Atom,Solver.Until] using
          (until_iff (m := m) (n := d) (P := fun x => Host.Atom m x .deadlock))
      exact (reach n).trans ((dead valid).trans (reach k).symm)
    contradiction
  · split at eq
    · rename_i valid
      cases eq
      rw [always_iff,always_iff]
      simpa [Host.Holds,Host.Atom,Dead,Possible] using not_congr (dead valid)
    contradiction
  · split at eq
    · rename_i valid
      cases eq
      rw [always_iff,always_iff]
      have finish : CanFinish m n ↔ CanFinish m k :=
        ⟨finish_more free valid (by omega),finish_more free valid (by omega)⟩
      simpa [CanFinish,Eventually,Solver.Until,Host.Holds,Host.Atom,reads] using finish
    contradiction
  · obtain ⟨_,e,rfl⟩ := Option.map_eq_some_iff.mp eq
    refine response_iff free (compact h bounds (k := k) (by omega)) room (by omega)
      slot_index ?_ inverse e
    intro i j hit
    obtain ⟨mem,fixed⟩ := original_index _ _ hit
    obtain ⟨t,ht,he⟩ := List.mem_map.mp mem
    rw [← he,lookup ht] at fixed
    rw [← fixed]
    exact ⟨ht,he⟩
  · split at eq
    · rename_i valid
      cases eq
      rw [af_iff,af_iff]
      exact not_congr (never valid (by simp only [freshExtra] at slots; omega))
    contradiction
  · split at eq
    · rename_i valid
      cases eq
      exact never valid (by simp only [freshExtra] at slots; omega)
    contradiction
  exact paths_iff free h bounds room lt slot_index eq

def reduce (m : Model) (claim : Nat × Assertion) : Nat × Assertion := Id.run do
  let (n,a) := claim
  if !idle m then return claim
  let xs := indices a
  let k := max (needed xs a) (reserve m)
  if k < n ∧ xs.Nodup ∧ (∀ i ∈ xs, i < n) then
    if let some b := translate xs a then return (k,b)
    if let some b := nextQuery xs a then return (k,b)
    if globalCheck m a then return (k,a)
    if let some b := (if separate m then alternate (slot xs) a else none) then return (k,b)
    let j := xs.length + freshExtra a + capacitySum m + 1
    if j < n then
      if let some b := progress m xs a then return (j,b)
  return claim

def Safe (m : Model) (n : Nat) := ∀ p, Host.Reachable m n p → Host.Total m p

theorem reduce_sound (m : Model) (n : Nat) (a : Assertion) :
    let (k,b) := reduce m (n,a)
    (Safe m k → Safe m n) ∧ (Host.Holds m a (initial m n) ↔ Host.Holds m b (initial m k)) := by
  simp only [reduce,Id.run,pure,bind]
  split
  · exact ⟨id,Iff.rfl⟩
  rename_i h
  have free : idle m := by simpa using h
  split
  · rename_i ok
    have bound := covers m (needed (indices a) a)
    have safe : Safe m (max (needed (indices a) a) (reserve m)) → Safe m n :=
      fun small _ hp => total free bound small hp
    split
    · rename_i eq
      exact ⟨safe,translate_iff free ok.2.1 ok.2.2
        (Nat.le_trans (enough _ _) (Nat.le_max_left ..)) eq⟩
    split
    · rename_i eq
      exact ⟨safe,next_iff free ok.2.1 ok.2.2 (Nat.le_max_left ..) ok.1 eq⟩
    split
    · rename_i yes
      exact ⟨safe,global_iff free (Nat.lt_trans bound.1 ok.1) bound.1 yes⟩
    split
    · rename_i eq
      split at eq
      · rename_i sep
        exact ⟨safe,alternate_iff free sep ok.2.1 ok.2.2
          (Nat.le_trans (enough _ _) (Nat.le_max_left ..)) slot_index eq⟩
      contradiction
    split
    · rename_i lt
      split
      · rename_i eq
        exact ⟨fun small _ hp => total free (capacity_bound m _) small hp,
          progress_iff free ok.2.1 ok.2.2 (Nat.le_refl _) lt eq⟩
      exact ⟨id,Iff.rfl⟩
    exact ⟨id,Iff.rfl⟩
  · exact ⟨id,Iff.rfl⟩

end Fox.Flow.Zone.Cutoff
