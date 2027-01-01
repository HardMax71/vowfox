import Fox.Flow.Zone.Continuation

/- No fairness. A counterexample to AF either reaches a sink or has
   infinitely many successful batches. In the latter case some one case
   takes infinitely many steps. Keep that case even for a self-loop. -/
namespace Fox.Flow.Zone.Cutoff
open Independent

variable {m : Model} {p q : Population} {n k i : Nat} {xs ys : List Nat} {f : Nat → Nat}
  {P Q : Population → Prop}

def Forever (m : Model) (P : Population → Prop) (x : Population) :=
  ∃ w, Host.Walk m x w ∧ ∀ d, P (w d)

private theorem stay {I : Population → Prop} (start : I p)
    (closed : ∀ x, I x → P x ∧ ∃ y, Host.Move m x y ∧ I y) : Forever m P p := by
  let next (x : Subtype I) : Subtype I :=
    ⟨(closed _ x.property).2.choose,(closed _ x.property).2.choose_spec.2⟩
  let path : Nat → Subtype I := Nat.rec (motive := fun _ => Subtype I) ⟨p,start⟩ (fun _ x => next x)
  exact ⟨fun d => (path d).val,⟨rfl,fun d => (closed _ (path d).property).2.choose_spec.1⟩,
    fun d => (closed _ (path d).property).1⟩

private theorem prefix_stay (h : Solver.Until m false P (Forever m P) p) : Forever m P p := by
  obtain ⟨w,walk,d,goal,prior⟩ := h
  induction d generalizing p w with
  | zero => exact walk.1 ▸ goal
  | succ d ih =>
    have step : Host.Move m p (w 1) := walk.1 ▸ walk.2 0
    obtain ⟨u,hu,ok⟩ := ih (p := w 1) (fun i => w (i+1)) ⟨rfl,fun i => walk.2 (i+1)⟩
      goal (fun i hi => prior (i+1) (by omega))
    let v := fun i => match i with | 0 => p | j+1 => u j
    refine ⟨v,⟨rfl,?_⟩,?_⟩
    · intro j
      cases j with
      | zero => exact (show Host.Move m p (u 0) by rwa [hu.1])
      | succ j => exact hu.2 j
    intro j
    cases j with
    | zero => change P p; exact walk.1 ▸ prior 0 (by omega)
    | succ j => exact ok j

-- If every index stopped after some time, taking the maximum over
-- this finite list would give a time after which no step was possible.
private theorem often (act : Nat → Nat → Prop)
    (moves : ∀ d, ∃ i < n, act d i) :
    ∃ i < n, ∀ d, ∃ l, act (d+l) i := by
  apply Classical.byContradiction
  intro no
  have stop (i) (hi : i < n) : ∃ t, ∀ d ≥ t, ¬act d i := by
    have h : ¬∀ d, ∃ l, act (d+l) i := fun yes => no ⟨_,hi,yes⟩
    obtain ⟨t,off⟩ := Classical.not_forall.mp h
    exact ⟨t,fun d hd yes => off ⟨d-t,by rwa [Nat.add_sub_of_le hd]⟩⟩
  have bound (j) (hj : j ≤ n) : ∃ t, ∀ d ≥ t, ∀ i < j, ¬act d i := by
    induction j with
    | zero => exact ⟨0,by simp⟩
    | succ j ih =>
      obtain ⟨t,ht⟩ := ih (by omega)
      obtain ⟨u,hu⟩ := stop j hj
      refine ⟨max t u,fun d hd i hi => ?_⟩
      by_cases e : i = j
      · subst i; exact hu d (by omega)
      exact ht d (by omega) i (by omega)
  obtain ⟨t,h⟩ := bound n (Nat.le_refl _)
  obtain ⟨i,hi,on⟩ := moves t
  exact h t (Nat.le_refl _) i hi on

private def Acts (m : Model) (p q : Population) (i : Nat) :=
  ∃ c e, Host.Permitted m p ⟨i,c,e⟩ ∧
    ∃ b, proposal m c e = .ok (some b) ∧ (dense m && !onTime m c b.watch) ≠ true ∧
      allowed m q ∧ q = p.set! i (result m c b)

private def Tracking (m : Model) (n k : Nat) (xs : List Nat) (f : Nat → Nat)
    (p q : Population) :=
  Related m n k xs f p q ∧ Outside (xs.map f) (fun _ => fresh m) q

private theorem start (free : idle m) (sel : Selection n k xs f) :
    Tracking m n k xs f (initial m n) (initial m k) :=
  ⟨⟨.initial,.initial,initial_view free sel⟩,fun j hj _ => initial_get m (by simpa [initial] using hj)⟩

private theorem next_kept {w : Nat → Population} {d : Nat} (walk : Host.Walk m (initial m n) w)
    (track : Tracking m n k xs f (w d) q) (mem : i ∈ xs) (l : Nat) (act : Acts m (w (d+l)) (w (d+l+1)) i) :
    ∃ z, Host.Step m q z ∧ ∃ e, Tracking m n k xs f (w e) z := by
  induction l generalizing d with
  | zero =>
    obtain ⟨c,e,ok,b,hb,safe,good,eq⟩ := act
    obtain ⟨⟨hp,hq,v⟩,rest⟩ := track
    have step := step_iff.mpr ⟨_,_,_,ok,b,hb,safe,good,eq⟩
    rw [eq] at good
    have view := v.update mem (result m c b)
    have edge := step_iff.mpr ⟨_,_,_,v.permit (one_due hp) (one_due hq) mem ok,
      b,hb,safe,view.admissible good,rfl⟩
    refine ⟨_,edge,d+1,⟨hp.next step,hq.next edge,by rw [eq]; exact view⟩,?_⟩
    intro j hj out
    have lt : j < q.size := by simpa using hj
    have ne : f i ≠ j := by rintro rfl; exact out (List.mem_map_of_mem mem)
    rw [set_get _ lt,ite_eq_right ne,rest _ lt out]
  | succ l ih =>
    obtain ⟨z,rfl|h,rel⟩ := (framed (fun _ => fresh m)).advance track (walk.2 d)
    · apply ih rel
      rwa [show d+1+l = d+l.succ by omega]
    exact ⟨_,h,d+1,rel⟩

private theorem infinite_path {w : Nat → Population} (free : idle m)
    (walk : Host.Walk m (initial m n) w) (sel : Selection n k xs f)
    (mem : i ∈ xs) (busy : ∀ d, ∃ l, Acts m (w (d+l)) (w (d+l+1)) i)
    (pres : ∀ d q, Tracking m n k xs f (w d) q → Q q) :
    Forever m Q (initial m k) := by
  refine stay (I := fun q => ∃ d, Tracking m n k xs f (w d) q)
    ⟨0,by rw [walk.1]; exact start free sel⟩ ?_
  rintro q ⟨d,h⟩
  obtain ⟨l,a⟩ := busy d
  obtain ⟨z,step,r⟩ := next_kept walk h mem l a
  exact ⟨pres d q h,z,.inl step,r⟩

-- At a projected sink the extra slots may still act. Each such move
-- projects back to no change in the stuck population.
private theorem after_sink (h : Related m n k xs f p q) (stuck : Host.Stuck m q)
    (hold : ∀ x, Related m n k xs f x q → P x) : Forever m P p := by
  refine stay (I := fun x => Related m n k xs f x q) h ?_
  intro x r
  refine ⟨hold _ r,?_⟩
  by_cases no : Host.Stuck m x
  · exact ⟨x,.inr ⟨no,rfl⟩,r⟩
  obtain ⟨z,step⟩ := Classical.byContradiction (fun h : Host.Stuck m x => no h)
  obtain ⟨y,rfl|edge,rel⟩ := simulation.advance r (.inl step)
  · exact ⟨_,.inl step,rel⟩
  exact (stuck ⟨_,edge⟩).elim

private def Matches (xs : List Nat) (f : Nat → Nat) (p q : Population) :=
  ∀ i ∈ xs, q[f i]! = p[i]!

private theorem track_match {g : Nat → Nat} (t : Tracking m n k ys g p q)
    (same : ∀ i ∈ xs, i ∈ ys ∧ g i = f i) : Matches xs f p q := by
  intro i hi
  rw [← (same _ hi).2,t.1.2.2.same _ (same _ hi).1]

private theorem fresh_slot {r : Nat} (t : Tracking m n k xs f p q) (free : idle m)
    (room : xs.length + r ≤ k) (need : 0 < r) : ∃ j < q.size, q[j]! = fresh m := by
  have v := t.1.2.2
  obtain ⟨j,hj,out⟩ := spare (k := q.size) (distinct v.sel.unique v.sel.inj)
    (by rw [List.length_map,(invariant free t.1.2.1).1]; omega)
  exact ⟨j,hj,t.2 j hj out⟩

private theorem forever_map (free : idle m) (sel : Selection n k xs f) {r : Nat}
    (room : xs.length + capacitySum m + 1 + r ≤ k)
    (pres : ∀ x y, Matches xs f x y → (0 < r → ∃ j < y.size, y[j]! = fresh m) → P x → Q y)
    (last : ∀ x, Host.Reachable m n x → P x →
      ∃ i < x.size, ClearExcept m x i ∧
        ∀ y, Matches xs f x y → (∃ j < y.size, y[j]! = x[i]!) → Q y)
    (bad : Forever m P (initial m n)) : Forever m Q (initial m k) := by
  obtain ⟨w,walk,always⟩ := bad
  have reach (d : Nat) : Host.Reachable m n (w d) := by
    induction d with
    | zero => rw [walk.1]; exact .initial
    | succ d ih => exact Solver.reach ih (walk.2 d)
  by_cases terminal : ∃ d, Host.Stuck m (w d)
  · obtain ⟨d,stuck⟩ := terminal
    obtain ⟨i,hi,clear,finish⟩ := last _ (reach d) (always d)
    obtain ⟨size,ok⟩ := invariant free (reach d)
    obtain ⟨bs,s,mem⟩ := select ok (xs := []) (k := capacitySum m + 1) (by simp) (by simp) (by simp) hi clear
    obtain ⟨ys,g,sel',sub,agree,sz⟩ := extendList (ys := bs) sel (by have := s.fits; omega)
      (by rw [← size]; exact s.src)
    obtain ⟨u,rev,inv⟩ := sel'.back
    have path : Solver.Until m false P (· = w d) (initial m n) :=
      ⟨w,walk,d,rfl,fun j _ => always j⟩
    apply prefix_stay
    refine (framed (n := n) (k := k) (xs := ys) (f := g) (fun _ => fresh m)).until
      (fun x y t => pres x y (track_match t agree) (fresh_slot t free (by have := s.fits; omega)))
      ?_ (start free sel') path
    rintro x y t rfl
    have reverse : Related m k n (ys.map g) u y (w d) := by
      obtain ⟨⟨hx,hy,v⟩,_⟩ := t
      refine ⟨hy,hx,by rw [(invariant free hy).1,size]; exact rev,?_,?_⟩
      · intro j hj
        obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hj
        rw [inv _ hl,v.same _ hl]
      intro j hj out
      exact s.omitted _ hj (fun h => out (List.mem_map.mpr ⟨_,List.mem_map_of_mem (sub h),inv j (sub h)⟩))
    apply after_sink reverse stuck
    intro z rel
    have v := rel.2.2
    have matchAt (j) (hj : j ∈ ys) : z[g j]! = (w d)[j]! := by
      rw [← v.same _ (List.mem_map_of_mem hj),inv _ hj]
    refine finish z ?_ ⟨_,v.sel.src _ (List.mem_map_of_mem (sub mem)),matchAt i (sub mem)⟩
    intro j hj
    rw [← (agree _ hj).2,matchAt _ (agree _ hj).1]
  · have all (d) : ∃ j < n, Acts m (w d) (w (d+1)) j := by
      rcases walk.2 d with edge | ⟨stop,_⟩
      · obtain ⟨i,c,e,ok,b,h⟩ := step_iff.mp edge
        exact ⟨i,by rw [← (invariant free (reach d)).1]; exact (access ok).1,c,e,ok,b,h⟩
      exact (terminal ⟨d,stop⟩).elim
    obtain ⟨i,hi,busy⟩ := often (n := n) (fun d j => Acts m (w d) (w (d+1)) j) all
    obtain ⟨ys,g,sel',mem,agree,sz⟩ := extend sel (by omega) hi
    exact infinite_path free walk sel' mem busy fun d q t =>
      pres _ q (track_match t agree) (fresh_slot t free (by omega)) (always d)

theorem never_finish_map (free : idle m) (valid : releases m)
    (room : capacitySum m + 2 ≤ k)
    (bad : Forever m (fun x => ¬x.all m.finished) (initial m n)) :
    Forever m (fun y => ¬y.all m.finished) (initial m k) := by
  have freshOpen : ¬m.finished (fresh m) := by
    obtain ⟨w,walk,always⟩ := bad
    have no := always 0
    rw [walk.1] at no
    obtain ⟨i,hi,neg⟩ := unfinished no
    rwa [initial_get m (by simpa [initial] using hi)] at neg
  have sel : Selection n k [] id := by constructor <;> simp
  refine forever_map free sel (r := 1) (by simpa) ?_ ?_ bad
  · intro x y _ extra _ done
    obtain ⟨j,hj,e⟩ := extra (by decide)
    apply freshOpen
    rw [← e,getElem!_pos y j hj]
    exact Array.all_eq_true.mp done _ _
  intro x hx no
  obtain ⟨i,hi,neg,clear⟩ := pivot valid hx no
  refine ⟨i,hi,clear,?_⟩
  rintro y _ ⟨j,hj,e⟩ done
  apply neg
  rw [← e,getElem!_pos y j hj]
  exact Array.all_eq_true.mp done _ _

theorem indexed_map (free : idle m) (sel : Selection n k xs f) (pos : 0 < n)
    (room : xs.length + capacitySum m + 1 ≤ k)
    (pres : ∀ x y, (∀ i ∈ xs, y[f i]! = x[i]!) → P x → Q y)
    (bad : Forever m P (initial m n)) : Forever m Q (initial m k) := by
  refine forever_map free sel (r := 0) room (fun x y same _ => pres x y same) ?_ bad
  intro x hx no
  have size := (invariant free hx).1
  cases h : Host.lock m x with
  | none => exact ⟨0,by omega,fun j hj _ => (unlocked ..).mp h _ hj,fun y same _ => pres x y same no⟩
  | some i =>
    have hi := ((locked ..).mp h).1
    exact ⟨i,hi,(gate hi (one_due hx)).mp (.inr h),fun y same _ => pres x y same no⟩

end Fox.Flow.Zone.Cutoff
