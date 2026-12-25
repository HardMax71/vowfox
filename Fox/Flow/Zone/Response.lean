import Fox.Flow.Zone.Support

/- At an arbitrary state retain the cases that can block an answer.
   A request and its possible response use opposite projections. -/
namespace Fox.Flow.Zone.Cutoff
open Independent

variable {m : Model} {p q : Population} {n k : Nat} {xs : List Nat} {f : Nat → Nat}
  {a b : Assertion} {rename undo : Nat → Option Nat}

theorem always_iff :
    Host.Holds m (.always true a) (initial m n) ↔
      ∀ p, Host.Reachable m n p → Host.Holds m a p := by
  have neg := not_congr (until_iff (m := m) (n := n) (P := fun p => ¬Host.Holds m a p))
  simpa [Solver.Until,Host.Over,Host.Holds,Possible,Classical.not_forall] using neg

def response (rename : Nat → Option Nat) : Assertion → Option Assertion
  | .implies a b => return .implies (← fragment rename true a) (← fragment rename true b)
  | a => fragment rename true a

private theorem forward
    (index : ∀ i j, rename i = some j → i-1 ∈ xs ∧ f (i-1) = j-1)
    (rel : Related m n k xs f p q) (eq : fragment rename true a = some b) :
    Host.Holds m a p → Host.Holds m b q := by
  apply fragment_sound (simulation (n := n) (k := k) (xs := xs) (f := f)) _ eq rel
  intro u v r i j hit
  obtain ⟨mem,same⟩ := index _ _ hit
  rw [← same,r.2.2.same _ mem]

theorem response_iff (free : idle m) (sel : Selection n k xs f)
    (room : xs.length + capacitySum m + 1 ≤ k) (space : xs.length + capacitySum m + 1 ≤ n)
    (index : ∀ i j, rename i = some j → i-1 ∈ xs ∧ f (i-1) = j-1)
    (back : ∀ i j, undo i = some j → j-1 ∈ xs ∧ f (j-1) = i-1)
    (inv : ∀ i j, rename i = some j → undo j = some i)
    (eq : response rename a = some b) :
    Host.Holds m (.always true a) (initial m n) ↔ Host.Holds m (.always true b) (initial m k) := by
  rw [always_iff,always_iff]
  obtain ⟨g,rev,left⟩ := sel.back
  constructor
  · intro holds q hq
    obtain ⟨p,ys,u,v,qp,pq,agree⟩ := paired free hq rev (by simpa using space) (by omega)
    have toP (i j) (h : undo i = some j) : i-1 ∈ ys ∧ u (i-1) = j-1 := by
      obtain ⟨mem,e⟩ := back _ _ h
      rw [← e]
      have mem' := List.mem_map_of_mem (f := f) mem
      obtain ⟨hy,same,_⟩ := agree _ mem'
      exact ⟨hy,same.trans (left _ mem)⟩
    have toQ (i j) (h : rename i = some j) : i-1 ∈ ys.map u ∧ v (i-1) = j-1 := by
      obtain ⟨mem,e⟩ := index _ _ h
      obtain ⟨hy,same,r⟩ := agree _ (List.mem_map_of_mem (f := f) mem)
      have hit := same.trans (left _ mem)
      rw [hit,e] at r
      exact ⟨hit ▸ List.mem_map_of_mem (f := u) hy,r⟩
    specialize holds _ qp.2.1
    unfold response at eq
    split at eq
    · simp [Option.bind_eq_some_iff] at eq
      obtain ⟨_,ha,_,hb,rfl⟩ := eq
      simp only [Host.Holds] at holds ⊢
      exact fun yes => forward toQ pq hb
        (holds (forward toP qp (fragment_inverse inv ha) yes))
    exact forward toQ pq eq holds
  · intro holds p hp
    obtain ⟨q,ys,u,v,pq,qp,agree⟩ := paired free hp sel room (by omega)
    have toQ (i j) (h : rename i = some j) : i-1 ∈ ys ∧ u (i-1) = j-1 := by
      obtain ⟨mem,e⟩ := index _ _ h
      obtain ⟨hy,same,_⟩ := agree _ mem
      exact ⟨hy,same.trans e⟩
    have toP (i j) (h : undo i = some j) : i-1 ∈ ys.map u ∧ v (i-1) = j-1 := by
      obtain ⟨mem,e⟩ := back _ _ h
      rw [← e]
      obtain ⟨hy,same,r⟩ := agree _ mem
      rw [← same]
      exact ⟨List.mem_map_of_mem hy,r⟩
    specialize holds _ pq.2.1
    unfold response at eq
    split at eq
    · simp [Option.bind_eq_some_iff] at eq
      obtain ⟨_,ha,_,hb,rfl⟩ := eq
      simp only [Host.Holds] at holds ⊢
      exact fun yes => forward toP qp (fragment_inverse inv hb)
        (holds (forward toQ pq ha yes))
    exact forward toP qp (fragment_inverse inv eq) holds

end Fox.Flow.Zone.Cutoff
