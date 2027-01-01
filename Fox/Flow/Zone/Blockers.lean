import Fox.Flow.Zone.Projection

/- A capacity-blocked expiry is a batch error. It might involve none
   of the cases named by a claim. A witness needs the selected case
   and the current holders of just one exceeded capacity. -/
namespace Fox.Flow.Zone.Cutoff

variable {m : Model} {p q : Population} {n k i : Nat}

theorem length_le {xs : List Nat} (w : Nat → Nat) (pos : ∀ i ∈ xs, w i ≠ 0) :
    xs.length ≤ (xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    have := pos i List.mem_cons_self
    have := ih (fun j hj => pos _ (List.mem_cons_of_mem _ hj))
    omega

-- Also check inlets on raw models. The surface syntax alone cannot
-- justify a theorem quantified over arbitrary Host.Permitted inputs.
def mayExpire (m : Model) :=
  m.roles.any (fun (_,r) => !r.program.timers.isEmpty) ||
  m.offers.any (·.2.tag == "after") || m.accepts.any (·.2 == "after") ||
  m.edits.any (·.kind == "after")

theorem untimed (quiet : ¬mayExpire m) (x : Case) : firstDue m x = none := by
  simp only [mayExpire,Bool.or_eq_true,not_or,List.any_eq_true] at quiet
  apply (due_none ..).mpr
  intro j _
  unfold lag overdue
  dsimp only
  cases h : m.roles.lookup x[j]!.1 with
  | none => exact Nat.sub_self _
  | some r =>
    have empty : r.program.timers.isEmpty := by
      apply Classical.byContradiction; intro active
      apply quiet.1.1.1
      obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp h
      exact ⟨(x[j]!.1,r),by simp [eq],by simpa using active⟩
    simp [List.isEmpty_iff.mp empty]

private theorem expiry {c : Case} {e : Delivery}
    (ok : Host.Permitted m p ⟨i,c,e⟩) (tag : e.2.tag == "after") : mayExpire m := by
  apply Classical.byContradiction; intro no
  have clear := untimed no
  simp only [mayExpire,Bool.or_eq_true,not_or,List.any_eq_true] at no
  have solo := ((Independent.permission (access ok).1).mp ok).2
  simp [Host.Permitted,Host.lock,clear] at solo
  obtain ⟨_,input⟩ := solo
  rcases input with off | ⟨ep,mem,_,_,rfl⟩
  · rcases List.mem_append.mp off with offered | edits
    · exact no.1.1.2 ⟨e,offered,tag⟩
    obtain ⟨item,h,inlet⟩ := List.mem_flatMap.mp edits
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp inlet
    have ne : item.kind ≠ "after" := fun h' => no.2 ⟨item,h,by simp [h']⟩
    simp only [Edit.inputs,Id.run,pure] at hv
    split at hv
    · split at hv <;> simp_all
    · split at hv
      · split at hv
        · contradiction
        obtain ⟨_,_,_,_,rfl⟩ := (by simpa only [List.mem_flatMap,List.mem_map] using hv)
        exact ne (beq_iff_eq.mp tag)
      · contradiction
  · exact no.1.2 ⟨ep,mem,tag⟩

def Covers (m : Model) (k : Nat) :=
  0 < k ∧ (mayExpire m → ∀ item ∈ m.capacities, item.2.1 < k)

theorem support (covers : Covers m k) (ok : allowed m p) (hi : i < p.size)
    (t : Case) : ∃ xs, xs.Nodup ∧ (∀ j ∈ xs, j < p.size) ∧ xs.length ≤ k ∧ i ∈ xs ∧
      ∀ f q, View m xs f p q → (allowed m (p.set! i t) ∨ mayExpire m) →
        allowed m (q.set! (f i) t) = allowed m (p.set! i t) := by
  by_cases good : allowed m (p.set! i t)
  · refine ⟨[i],by simp,by simpa, covers.1,by simp,?_⟩
    intro f q v _
    exact ((v.update (by simp) t).admissible good).trans good.symm
  by_cases active : mayExpire m
  case neg => exact ⟨[i],by simp,by simpa,covers.1,by simp,fun _ _ _ h => (active (h.resolve_left good)).elim⟩
  have bad := mt allowed_iff.mpr good
  simp only [Classical.not_forall] at bad
  obtain ⟨item,mem,over⟩ := bad
  let w := usage p item.2.2
  let holders := (List.range p.size).filter (fun j => j != i && w j != 0)
  have parts : ∀ j ∈ holders, j < p.size ∧ j ≠ i ∧ w j ≠ 0 := by simp [holders]
  have sub : holders ⊆ List.range p.size := List.filter_sublist.subset
  have uniq : holders.Nodup := List.nodup_range.sublist List.filter_sublist
  have limit := Nat.le_trans (length_le w (fun j hj => (parts j hj).2.2))
    (Nat.le_trans (selected_sum w uniq List.nodup_range sub).1 (allowed_iff.mp ok item mem))
  have distinct : (i :: holders).Nodup :=
    List.nodup_cons.mpr ⟨fun h => (parts _ h).2.1 rfl,uniq⟩
  have fits := covers.2 active item mem
  refine ⟨i :: holders,distinct,?_,by simp; omega,List.mem_cons_self,?_⟩
  · intro j hj
    rcases List.mem_cons.mp hj with rfl|h
    · exact hi
    exact (parts _ h).1
  intro f q v _
  apply Bool.eq_iff_iff.mpr
  refine ⟨fun h => False.elim (over ?_),fun h => False.elim (good h)⟩
  have bound := allowed_iff.mp h item mem
  rw [(v.update List.mem_cons_self t).usage_eq mem] at bound
  have sel : i :: holders ⊆ List.range (p.set! i t).size := by
    simpa using (show i :: holders ⊆ List.range p.size from List.cons_subset.mpr ⟨List.mem_range.mpr hi,sub⟩)
  rw [← (selected_sum (usage (p.set! i t) item.2.2) distinct List.nodup_range sel).2 ?_]
  · exact bound
  intro j hj out
  have lt : j < p.size := by simpa using hj
  have ne : j ≠ i := fun eq => out (by simp [eq])
  rw [usage,Independent.set_get _ lt,ite_eq_right (Ne.symm ne)]
  apply Classical.byContradiction
  intro active
  exact out (List.mem_cons_of_mem _ (List.mem_filter.mpr
    ⟨List.mem_range.mpr lt,by simp [ne,show w j ≠ 0 from active]⟩))

theorem total (free : idle m) (covers : Covers m k)
    (small : ∀ q, Host.Reachable m k q → Host.Total m q)
    (hp : Host.Reachable m n p) : Host.Total m p := by
  rintro ⟨i,c,e⟩ ok
  have hi := (access ok).1
  obtain ⟨size,admitted⟩ := invariant free hp
  let t := match proposal m c e with
    | .ok (some b) => result m c b
    | _ => c
  obtain ⟨xs,uniq,src,fits,mem,same⟩ := support covers admitted hi t
  have sel := compact uniq (n := n) (by rwa [← size]) fits
  obtain ⟨q,hq,v⟩ := project free sel hp
  have permit := v.permit (one_due hp) (one_due hq) mem ok
  obtain ⟨r,hr⟩ := small _ hq _ permit
  specialize same _ _ v
  dsimp only at hr ⊢
  rw [batch_rule permit] at hr
  rw [batch_rule ok]
  cases h : proposal m c e with
  | error msg => rw [h] at hr; contradiction
  | ok r =>
    cases r with
    | none => exact ⟨_,rfl⟩
    | some b =>
      simp only [t,h] at same
      by_cases need : allowed m (p.set! i (result m c b)) ∨ mayExpire m
      case neg =>
        have closed := not_or.mp need
        exact ⟨none,by simp only [ite_eq_right closed.1,ite_eq_right (mt (expiry ok) closed.2)]⟩
      specialize same need
      simp only [h,same] at hr
      dsimp only
      split <;> split <;> first | exact ⟨_,rfl⟩ | (simp_all only [↓reduceIte]; contradiction)

end Fox.Flow.Zone.Cutoff
