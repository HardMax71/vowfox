import Fox.Flow.Zone.Progress

namespace Fox.Flow.Zone.Cutoff

variable {m : Model} {p q : Population} {n k : Nat} {xs : List Nat} {f : Nat → Nat}
  {a b : Assertion} {rename : Nat → Option Nat}

-- Dropping an unselected step preserves current indexed observations.
-- A temporal subformula would need a separate continuation argument.
def localTest (rename : Nat → Option Nat) : Assertion → Option Assertion
  | .atom o => fragment rename true (.atom o)
  | .neg a => return .neg (← localTest rename a)
  | .meet a b => return .meet (← localTest rename a) (← localTest rename b)
  | .join a b => return .join (← localTest rename a) (← localTest rename b)
  | .implies a b => return .implies (← localTest rename a) (← localTest rename b)
  | _ => none

private theorem current (same : ∀ i j, rename i = some j → p[i-1]! = q[j-1]!)
    (eq : localTest rename a = some b) : Host.Holds m a p ↔ Host.Holds m b q := by
  induction a generalizing b with
  | atom o =>
    cases o with
    | deadlock => contradiction
    | finished i =>
      cases i with
      | none => contradiction
      | some i =>
        simp [localTest,fragment] at eq
        obtain ⟨_,h,rfl⟩ := eq
        simp [Host.Holds,Host.Atom,reads,same _ _ h]
    | state i role tag =>
      simp [localTest,fragment] at eq
      obtain ⟨_,h,rfl⟩ := eq
      simp [Host.Holds,Host.Atom,reads,same _ _ h]
  | neg a ih =>
    simp [localTest,Option.bind_eq_some_iff] at eq
    obtain ⟨_,ha,rfl⟩ := eq
    simp [Host.Holds,ih ha]
  | meet a b ih il | join a b ih il | implies a b ih il =>
    simp [localTest,Option.bind_eq_some_iff] at eq
    obtain ⟨_,ha,_,hb,rfl⟩ := eq
    simp [Host.Holds,ih ha,il hb]
  | _ => contradiction

theorem af_iff :
    Host.Holds m (.eventually true a) p ↔ ¬Forever m (fun x => ¬Host.Holds m a x) p := by
  simp [Host.Holds,Host.Over,Forever,Classical.not_forall]

-- A strong-until violation is either an infinite avoidance path or a
-- finite prefix that breaks the guard before the first hit.
private theorem au_iff :
    Host.Holds m (.untilOp true a b) p ↔
      Host.Holds m (.eventually true b) p ∧
        ¬Solver.Until m false (fun x => ¬Host.Holds m b x)
          (fun x => ¬Host.Holds m a x ∧ ¬Host.Holds m b x) p := by
  simp only [Host.Holds,Host.Over,Bool.false_eq_true,ite_false,ite_true,Solver.Until]
  constructor
  · intro h
    refine ⟨fun w hw => ?_,?_⟩
    · obtain ⟨d,hb,_⟩ := h w hw
      exact ⟨d,hb⟩
    rintro ⟨w,hw,t,⟨bad,no⟩,prior⟩
    obtain ⟨d,hb,good⟩ := h w hw
    by_cases e : d = t
    · exact no (e ▸ hb)
    by_cases lt : d < t
    · exact prior _ lt hb
    exact bad (good _ (by omega))
  · rintro ⟨hit,safe⟩ w hw
    obtain ⟨d,hb⟩ := hit w hw
    have least (k : Nat) (ok : Host.Holds m b (w k)) :
        ∃ j, Host.Holds m b (w j) ∧ ∀ t < j, ¬Host.Holds m b (w t) := by
      induction k using Nat.strongRecOn with
      | ind k ih =>
        by_cases earlier : ∃ t < k, Host.Holds m b (w t)
        · obtain ⟨t,ht,yes⟩ := earlier
          exact ih _ ht yes
        exact ⟨k,ok,fun t ht yes => earlier ⟨t,ht,yes⟩⟩
    obtain ⟨j,hj,before⟩ := least d hb
    refine ⟨j,hj,fun t ht => Classical.byContradiction (fun no => ?_)⟩
    exact safe ⟨w,hw,t,⟨no,before _ ht⟩,fun i hi => before i (by omega)⟩

def paths (rename : Nat → Option Nat) : Assertion → Option Assertion
  | .eventually true a => (localTest rename a).map (.eventually true)
  | .always false a => (localTest rename a).map (.always false)
  | .untilOp true a b => return .untilOp true (← localTest rename a) (← localTest rename b)
  | _ => none

theorem paths_iff (free : idle m) (h : xs.Nodup) (bounds : ∀ i ∈ xs, i < n)
    (room : xs.length + capacitySum m + 1 ≤ k) (lt : k < n)
    (index : ∀ i j, rename i = some j → i-1 ∈ xs ∧ xs.idxOf (i-1) = j-1)
    (eq : paths rename a = some b) :
    Host.Holds m a (initial m n) ↔ Host.Holds m b (initial m k) := by
  have small := compact h bounds (k := k) (by omega)
  have large := expand h bounds (k := k) (by omega)
  let Same := fun (x y : Population) => ∀ i j, rename i = some j → x[i-1]! = y[j-1]!
  have fwd (x y : Population) (same : ∀ i ∈ xs, y[xs.idxOf i]! = x[i]!) : Same x y := by
    intro i j hit
    obtain ⟨mem,e⟩ := index _ _ hit
    rw [← e,same _ mem]
  have rev (y x : Population) (same : ∀ i ∈ xs.map xs.idxOf, x[xs[i]!]! = y[i]!) : Same x y := by
    intro i j hit
    obtain ⟨mem,e⟩ := index _ _ hit
    have eq := same _ (List.mem_map_of_mem mem)
    rwa [lookup mem,e] at eq
  have eg {P Q : Population → Prop} (yes : ∀ x y, Same x y → (P x ↔ Q y)) :
      Forever m P (initial m n) ↔ Forever m Q (initial m k) :=
    ⟨indexed_map free small (by omega) room (fun x y s => (yes x y (fwd _ _ s)).mp),
     indexed_map free large (by omega) (by rw [List.length_map]; omega)
      (fun y x s => (yes x y (rev _ _ s)).mpr)⟩
  have af {c d : Assertion} (hit : localTest rename c = some d) :
      Host.Holds m (.eventually true c) (initial m n) ↔ Host.Holds m (.eventually true d) (initial m k) := by
    rw [af_iff,af_iff]
    exact not_congr (eg (fun _ _ same => not_congr (current same hit)))
  unfold paths at eq
  split at eq
  · obtain ⟨_,e,rfl⟩ := Option.map_eq_some_iff.mp eq
    exact af e
  · obtain ⟨_,e,rfl⟩ := Option.map_eq_some_iff.mp eq
    exact eg (fun _ _ same => current same e)
  · simp [Option.bind_eq_some_iff] at eq
    obtain ⟨_,a',_,b',rfl⟩ := eq
    rw [au_iff,au_iff,af b']
    apply and_congr_right
    intro _
    apply not_congr
    have v (x y) (rel : Related m n k xs xs.idxOf x y) : Same x y := fwd _ _ rel.2.2.same
    have u (y x) (rel : Related m k n (xs.map xs.idxOf) (fun i => xs[i]!) y x) : Same x y :=
      rev _ _ rel.2.2.same
    constructor
    · exact simulation.until (fun _ _ r => mt (current (v _ _ r) b').mpr)
        (fun _ _ r z => ⟨mt (current (v _ _ r) a').mpr z.1,mt (current (v _ _ r) b').mpr z.2⟩)
        ⟨.initial,.initial,initial_view free small⟩
    exact simulation.until (fun _ _ r => mt (current (u _ _ r) b').mp)
      (fun _ _ r z => ⟨mt (current (u _ _ r) a').mp z.1,mt (current (u _ _ r) b').mp z.2⟩)
      ⟨.initial,.initial,initial_view free large⟩
  contradiction

end Fox.Flow.Zone.Cutoff
