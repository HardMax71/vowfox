import Fox.Flow.Zone.Simulation

/- A first-step witness may be a case mentioned nowhere in the query.
   Keep one spare slot, choosing its identity after seeing the step.
   Subsequent reachability can again skip unselected steps. -/
namespace Fox.Flow.Zone.Cutoff
open Independent

variable {xs : List Nat} {f : Nat → Nat} {n k i : Nat} {m : Model} {p : Population}

theorem spare (uniq : xs.Nodup) (short : xs.length < k) : ∃ j < k, j ∉ xs := by
  apply Classical.byContradiction
  intro no
  have sub : List.range k ⊆ xs := by
    intro j h
    exact Classical.byContradiction fun out => no ⟨j,List.mem_range.mp h,out⟩
  have le := (selected_sum (fun _ => 1) List.nodup_range uniq sub).1
  simp [List.map_const',List.sum_replicate_nat] at le
  omega

theorem extend (sel : Selection n k xs f) (room : xs.length < k) (hi : i < n) :
    ∃ ys g, Selection n k ys g ∧ i ∈ ys ∧ (∀ j ∈ xs, j ∈ ys ∧ g j = f j) ∧ ys.length ≤ xs.length + 1 := by
  by_cases mem : i ∈ xs
  · exact ⟨_,_,sel,mem,(fun _ h => ⟨h,rfl⟩),by omega⟩
  obtain ⟨j,hj,out⟩ := spare (distinct sel.unique sel.inj) (by simpa using room)
  have ne (a) (ha : a ∈ xs) : f a ≠ j := fun eq => out (List.mem_map.mpr ⟨_,ha,eq⟩)
  let g := fun a => if a = i then j else f a
  have same (a) (ha : a ∈ xs) : g a = f a := ite_eq_right (by rintro rfl; contradiction)
  refine ⟨i :: xs,g,⟨List.nodup_cons.mpr ⟨mem,sel.unique⟩,?_,?_,?_⟩,List.mem_cons_self,
    (fun a ha => ⟨List.mem_cons_of_mem _ ha,same a ha⟩),by simp⟩
  · simpa using And.intro hi sel.src
  · intro a ha
    rcases List.mem_cons.mp ha with rfl|h
    · simpa [g] using hj
    rw [same _ h]; exact sel.dst _ h
  · intro a ha b hb eq
    rcases List.mem_cons.mp ha with rfl|ina <;> rcases List.mem_cons.mp hb with rfl|inb
    · rfl
    · rw [same _ inb] at eq
      exact (ne _ inb (by simpa [g] using eq.symm)).elim
    · rw [same _ ina] at eq
      exact (ne _ ina (by simpa [g] using eq)).elim
    · rw [same _ ina,same _ inb] at eq
      exact sel.inj _ ina _ inb eq

private theorem match_step (free : idle m) (sel : Selection n k xs f) (room : xs.length < k)
    (step : Host.Step m (initial m n) p) :
    ∃ q ys g, Host.Step m (initial m k) q ∧ View m ys g p q ∧
      ∀ j ∈ xs, j ∈ ys ∧ g j = f j := by
  obtain ⟨i,c,e,ok,b,hb,safe,good,rfl⟩ := step_iff.mp step
  obtain ⟨ys,g,sel',mem,same,_⟩ := extend sel room (i := i) (by simpa [initial] using (access ok).1)
  have v := initial_view free sel'
  have w := v.update mem (result m c b)
  exact ⟨_,ys,g,step_iff.mpr ⟨_,_,_,v.permit (one_due .initial) (one_due .initial) mem ok,
    b,hb,safe,w.admissible good,rfl⟩,w,same⟩

private theorem stuck (free : idle m) (pos : 0 < n) (h : Host.Stuck m (initial m n)) (k : Nat) :
    Host.Stuck m (initial m k) := by
  rintro ⟨p,step⟩
  have sel : Selection k n [] id := by constructor <;> simp
  obtain ⟨q,_,_,s,_⟩ := match_step free sel pos step
  exact h ⟨q,s⟩

def first (m : Model) (n : Nat) (all : Bool) (a : Assertion) :=
  ∃ p, Host.Move m (initial m n) p ∧ signed (!all) m a p

theorem first_iff (m : Model) (n : Nat) (all : Bool) (a : Assertion) :
    Host.Holds m (.next all a) (initial m n) ↔
      (if all then ¬ first m n all a else first m n all a) := by
  cases all <;> simp [first,signed,Host.Holds]

theorem first_map {all : Bool} {a b : Assertion} {rename : Nat → Option Nat}
    (free : idle m) (sel : Selection n k xs f) (pos : 0 < n) (room : xs.length < k)
    (index : ∀ i j, rename i = some j → i-1 ∈ xs ∧ f (i-1) = j-1)
    (eq : fragment rename (!all) a = some b) :
    first m n all a → first m k all b := by
  rintro ⟨p,move,hp⟩
  have matchMove : ∃ q ys g, Host.Move m (initial m k) q ∧ View m ys g p q ∧
      ∀ j ∈ xs, j ∈ ys ∧ g j = f j := by
    rcases move with step|⟨no,rfl⟩
    · obtain ⟨q,ys,g,h,v,same⟩ := match_step free sel room step
      exact ⟨q,ys,g,.inl h,v,same⟩
    exact ⟨_,_,_,.inr ⟨stuck free pos no k,rfl⟩,initial_view free sel,fun _ h => ⟨h,rfl⟩⟩
  obtain ⟨q,ys,g,mv,v,same⟩ := matchMove
  refine ⟨q,mv,fragment_sound (simulation (n := n) (k := k) (xs := ys) (f := g)) ?_ eq
    ⟨Solver.reach .initial move,Solver.reach .initial mv,v⟩ hp⟩
  intro x y rel i j hit
  obtain ⟨mem,e⟩ := index _ _ hit
  obtain ⟨h,keep⟩ := same _ mem
  rw [← e,← keep,rel.2.2.same _ h]

end Fox.Flow.Zone.Cutoff
