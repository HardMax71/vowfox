import Lower

/- Restrict any implementing table to the origin and one state per residual
   reached after a commit. Redirect commit targets using equivalent futures. -/
namespace Minimum
open Fox Tables Realize Boundary

variable {es ss ws : Word} {f : Demand} {g : TableFn} {reps : List Word}

def Match (es : Word) (g : TableFn) (reps : List Word) (t r : String) : Prop :=
  r ∈ reps.map (finish g) ∧ ∀ z, Good es z → out g t z = out g r z

noncomputable def target (es : Word) (g : TableFn) (reps : List Word)
    (t : String) : String := by
  classical
  exact if h : ∃ r, Match es g reps t r then Classical.choose h else t

noncomputable def smaller (es : Word) (g : TableFn) (reps : List Word) : TableFn :=
  fun s e => match g s e with
  | .refuse why => .refuse why
  | .accept t work => .accept (target es g reps t) work

theorem redirect (ok : Implements es f ss ws g) (b : Basis es f reps)
    {s e t : String} {work : Word}
    (m : s ∈ keep g reps) (he : e ∈ es) (action : g s e = .accept t work) :
    Match es g reps t (target es g reps t) := by
  have reached : ∃ h, Good es h ∧ finish g h = s := by
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨[],by simp [Good],rfl⟩
    obtain ⟨h,mh,eq⟩ := List.mem_map.mp m
    exact ⟨h,(b.live h mh).1,eq⟩
  obtain ⟨h,hh,eq⟩ := reached
  have legal : Good es [e] := by simpa [Good] using he
  have op : Opened es f (h ++ [e]) := by
    refine ⟨join hh legal,work,?_⟩
    rw [expected_cat,List.nil_append,← suffix ok hh legal,eq]
    apply List.mem_append.mpr
    right
    simp [out,reference,action,answer,observe,bare,List.map_map,Function.comp_def]
  have atNext : finish g (h ++ [e]) = t := by
    change h.foldl (step g) "fresh" = s at eq
    simp [finish,List.foldl_append,eq,step,action,after]
  obtain ⟨k,mk,same⟩ := b.total _ op
  have witness : ∃ r, Match es g reps t r := by
    refine ⟨finish g k,List.mem_map.mpr ⟨k,mk,rfl⟩,?_⟩
    intro z hz
    rw [← atNext,suffix ok op.1 hz,suffix ok (b.live k mk).1 hz,same z hz]
  rw [target,dite_eq_left witness]
  exact Classical.choose_spec witness

theorem small_closed (ok : Implements es f ss ws g) (b : Basis es f reps) :
    Closed (keep g reps) es ws (smaller es g reps) := by
  have k := kept ok b.toSeparate
  refine ⟨k.1,ok.1.events,ok.1.sinks,by simp [keep],?_,?_⟩
  · obtain ⟨e,he,t,w,op⟩ := ok.1.opens
    exact ⟨e,he,target es g reps t,w,by simp [smaller,op]⟩
  · intro s hs e he
    have old := ok.1.cells s (k.2 hs) e he
    unfold smaller
    cases how : g s e with
    | refuse why =>
      rw [how] at old
      exact old
    | accept t work =>
      rw [how] at old
      have new := (redirect ok b hs he how).1
      refine ⟨List.mem_cons_of_mem _ new,?_,old.2.2⟩
      intro eq
      rw [eq] at new
      exact (List.nodup_cons.mp k.1).1 new

theorem preserve (ok : Implements es f ss ws g) (b : Basis es f reps)
    (s : String) (m : s ∈ keep g reps) {z : Word} (hz : Good es z) :
    out (smaller es g reps) s z = out g s z := by
  induction z generalizing s with
  | nil => rfl
  | cons e z ih =>
    have he := hz e (by simp)
    have tail : Good es z := fun x mx => hz x (by simp [mx])
    let small := smaller es g reps
    change observe (answer (small s e)) :: out small (after s (small s e)) z =
      observe (answer (g s e)) :: out g (after s (g s e)) z
    cases how : g s e with
    | refuse why =>
      have keepReply : small s e = .refuse why := by simp [small,smaller,how]
      rw [keepReply]
      exact congrArg (List.cons _) (ih _ m tail)
    | accept t work =>
      have mt := redirect ok b m he how
      have move : small s e = .accept (target es g reps t) work := by simp [small,smaller,how]
      rw [move]
      exact congrArg (List.cons (observe (answer (.accept t work))))
        ((ih _ (List.mem_cons_of_mem _ mt.1) tail).trans (mt.2 z tail).symm)

theorem upper (fits : Boundary.Fits es f) (b : Basis es f reps) :
    Uses es f (reps.length + 1) := by
  obtain ⟨ss,ws,g,c,right,trace⟩ := fits
  have ok : Implements es f ss ws g := ⟨c,right,trace⟩
  have closed := small_closed ok b
  refine ⟨keep g reps,ws,smaller es g reps,⟨closed,correct closed,?_⟩,by simp [keep]⟩
  intro xs hx
  rw [all_traces _ _ _ _ (reachable closed) _ closed.fresh _ hx]
  exact congrArg Except.ok ((preserve ok b _ closed.fresh hx).trans (full ok hx))

/-- The basis exists for every representable demand. For any basis its size
    plus one is attained and is a lower bound for all implementations. -/
theorem exact_minimum (fits : Boundary.Fits es f) :
    (∃ r, Basis es f r) ∧ ∀ r, Basis es f r →
      Uses es f (r.length + 1) ∧ ∀ n, Uses es f n → r.length + 1 ≤ n := by
  exact ⟨representatives fits,fun _ b => ⟨upper fits b,fun _ => lower b.toSeparate⟩⟩

theorem basis_size (fits : Boundary.Fits es f) {a b : List Word}
    (ha : Basis es f a) (hb : Basis es f b) : a.length = b.length := by
  have le := lower ha.toSeparate (upper fits hb)
  have ge := lower hb.toSeparate (upper fits ha)
  omega

#print axioms preserve
#print axioms exact_minimum
#print axioms basis_size
end Minimum
