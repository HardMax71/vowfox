import Fox.Flow.Zone.Response

/- Replay a continuation, changing only the selected slots. This is
   stronger than knowing that the other slots have zero load. -/
namespace Fox.Flow.Zone.Cutoff
open Independent

variable {m : Model} {p q : Population} {n k i : Nat} {xs : List Nat} {f : Nat → Nat}

def Outside (xs : List Nat) (saved : Nat → Case) (q : Population) :=
  ∀ j < q.size, j ∉ xs → q[j]! = saved j

theorem framed (saved : Nat → Case) :
    Simulation m (fun p q => Related m n k xs f p q ∧ Outside (xs.map f) saved q) where
  advance := by
    rintro p q y ⟨⟨hp,hq,v⟩,rest⟩ (step|⟨_,rfl⟩)
    · obtain ⟨i,c,e,ok,b,hb,safe,good,rfl⟩ := step_iff.mp step
      have hy := hp.next (step_iff.mpr ⟨_,_,_,ok,b,hb,safe,good,rfl⟩)
      by_cases mem : i ∈ xs
      · have w := v.update mem (result m c b)
        have h := step_iff.mpr ⟨_,_,_,v.permit (one_due hp) (one_due hq) mem ok,
          b,hb,safe,w.admissible good,rfl⟩
        refine ⟨_,.inr h,⟨hy,hq.next h,w⟩,?_⟩
        intro j hj out
        have lt : j < q.size := by simpa using hj
        have ne : f i ≠ j := by rintro rfl; exact out (List.mem_map_of_mem mem)
        rw [set_get _ lt,ite_eq_right ne,rest _ lt out]
      refine ⟨q,.inl rfl,⟨hy,hq,by simpa using v.sel,?_,v.other⟩,rest⟩
      intro j hj
      have ne : i ≠ j := by rintro rfl; contradiction
      rw [set_get _ (v.sel.src j hj),ite_eq_right ne,v.same _ hj]
    exact ⟨q,.inl rfl,⟨hp,hq,v⟩,rest⟩

abbrev Eventually (m : Model) (P : Population → Prop) :=
  Solver.Until m false (fun _ => True) P

theorem continue_from {P Q : Population → Prop}
    (h : Eventually m P p) (hp : Host.Reachable m n p)
    (next : ∀ t, Host.Reachable m n t → P t → Eventually m Q t) : Eventually m Q p := by
  obtain ⟨w,walk,d,goal,_⟩ := h
  induction d generalizing p w with
  | zero => exact next _ hp (walk.1 ▸ goal)
  | succ d ih =>
    have step : Host.Move m p (w 1) := walk.1 ▸ walk.2 0
    exact Solver.later trivial ⟨_,step,ih (Solver.reach hp step)
      (fun i => w (i+1)) ⟨rfl,fun i => walk.2 (i+1)⟩ goal (fun _ _ => trivial)⟩

theorem unfinished (no : ¬p.all m.finished) :
    ∃ i < p.size, ¬m.finished p[i]! := by
  simp only [Array.all_eq_true,Classical.not_forall] at no
  obtain ⟨i,hi,h⟩ := no
  exact ⟨i,hi,by rwa [getElem!_pos p _ hi]⟩

theorem pivot (valid : releases m) (hp : Host.Reachable m n p) (no : ¬p.all m.finished) :
    ∃ i < p.size, ¬m.finished p[i]! ∧ ClearExcept m p i := by
  cases h : Host.lock m p with
  | none =>
    obtain ⟨i,hi,neg⟩ := unfinished no
    exact ⟨i,hi,neg,fun j hj _ => (unlocked ..).mp h _ hj⟩
  | some i =>
    obtain ⟨hi,due,_⟩ := (locked ..).mp h
    exact ⟨i,hi,fun done => due (neutral_finish valid done).1,(gate hi (one_due hp)).mp (.inr h)⟩

def CanFinish (m : Model) (n : Nat) :=
  ∀ p, Host.Reachable m n p → Eventually m (fun q => q.all m.finished) p

-- Finish all current holders and at least one unfinished case. Repeat
-- on the remaining unfinished indices. No fairness premise is needed.
theorem finish_more (free : idle m) (valid : releases m) (room : capacitySum m < k)
    (small : CanFinish m k) : CanFinish m n := by
  have finish (fuel : Nat) (todo : List Nat) (len : todo.length = fuel) (x : Population) (hx : Host.Reachable m n x)
      (rem : ∀ j < x.size, ¬m.finished x[j]! → j ∈ todo) :
      Eventually m (fun q => q.all m.finished) x := by
    induction fuel using Nat.strongRecOn generalizing todo x with
    | ind fuel ih =>
      subst fuel
      by_cases done : x.all m.finished
      · exact Solver.now done
      obtain ⟨i,hi,neg,clear⟩ := pivot valid hx done
      obtain ⟨ys,s,mem⟩ := select (invariant free hx).2 (xs := []) (k := k)
        (by simp) (by simp) (by simpa) hi clear
      obtain ⟨y,hy,_,rev⟩ := s.pair free hx
      let g : Nat → Nat := fun j => ys[j]!
      have partialGoal : Eventually m
          (fun z => ∀ j < z.size, ¬m.finished z[j]! → j ∈ todo.erase i) x := by
        apply (framed (xs := ys.map ys.idxOf) (f := g) (n := k) (k := n)
          (fun j => x[j]!)).until (fun _ _ _ => id) _ ⟨⟨hy,hx,rev⟩,fun _ _ _ => rfl⟩ (small _ hy)
        rintro u z ⟨⟨_,hz,w⟩,rest⟩ complete j hj unfinished
        have out : j ∉ (ys.map ys.idxOf).map g := by
          intro h
          obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
          apply unfinished
          rw [w.same _ hl,getElem!_pos u _ (w.sel.src _ hl)]
          exact Array.all_eq_true.mp complete _ _
        have ne : j ≠ i := by
          rintro rfl
          exact out (List.mem_map.mpr ⟨_,List.mem_map_of_mem mem,lookup mem⟩)
        rw [rest j hj out] at unfinished
        have lt : j < x.size := by rwa [(invariant free hx).1,← (invariant free hz).1]
        exact List.mem_erase_of_ne ne |>.mpr (rem j lt unfinished)
      exact continue_from partialGoal hx (fun z hz h =>
        ih (todo.erase i).length (by rw [List.length_erase_of_mem (rem i hi neg)]; have := List.length_pos_of_mem (rem i hi neg); omega) (todo.erase i) rfl z hz h)
  exact fun p hp => finish _ (List.range p.size) rfl p hp (fun _ h _ => List.mem_range.mpr h)

end Fox.Flow.Zone.Cutoff
