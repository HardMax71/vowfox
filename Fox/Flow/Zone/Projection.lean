import Fox.Flow.Zone.Selection

namespace Fox.Flow.Zone.Cutoff
open Independent

variable {xs : List Nat} {m : Model} {p q : Population} {i k n : Nat} {f : Nat → Nat}
  {c : Case} {e : Delivery}

-- Separate the case-local proposal from the only population-dependent
-- decision. Both the exact graph and the clock solver use this rule.
def proposal (m : Model) (c : Case) (e : Delivery) :=
  if closedPort m c (e.1,e.2.tag) then .ok none
  else localBatch m (if dense m then strip c else c) e

def result (m : Model) (c : Case) (b : Batch) :=
  if dense m then stamp m c b.population[0]! b.reset else b.population[0]!

private theorem flat_ok (m : Model) (p : Population) : allowed m (flat p) = allowed m p := by
  simp only [allowed,flat,Array.toList_map,List.map_map,Function.comp_def,strip,List.countP_map]

private theorem capacity (m : Model) (p : Population) (i : Nat) (c : Case) (b : Batch) :
    allowed m ((flat p).set! i b.population[0]!) = allowed m (applyBatch m p i c b) := by
  rw [← flat_ok m (applyBatch ..),flat_batch,← flat_ok m ((flat p).set! i b.population[0]!)]
  simp [flat,Array.set!_eq_setIfInBounds,Array.map_setIfInBounds,Array.map_map,Function.comp_def]

private theorem decide_open (openPort : ¬closedPort m p[i]! (e.1,e.2.tag)) :
    decision m p i e = (do
      let some b ← localBatch m p[i]! e | return none
      admitted m p i e b) := by
  rw [decision,ite_eq_right openPort]
  split
  · rename_i h
    cases hb : localBatch m p[i]! e with
    | error => rfl
    | ok r =>
      cases r <;> simp [bind,Except.bind,admitted,allowed,List.isEmpty_iff.mp h,pure,Except.pure]
  rfl

theorem batch_rule
    (ok : Host.Permitted m p ⟨i,c,e⟩) :
    batch m p i c e =
    match proposal m c e with
    | .error msg => .error msg
    | .ok none => .ok none
    | .ok (some b) =>
      if allowed m (p.set! i (result m c b)) then
        if dense m && !onTime m c b.watch then .error "delivery to overdue participant"
        else .ok (some {b with population := p.set! i (result m c b)})
      else if e.2.tag == "after" then .error "capacity blocks expiry" else .ok none := by
  by_cases closed : closedPort m c (e.1,e.2.tag)
  · rw [batch,ite_eq_left closed,proposal,ite_eq_left closed]
  rw [proposal,ite_eq_right closed]
  cases wide : dense m with
  | false =>
    rw [batch,ite_eq_right closed,ite_eq_right (by simp [wide]),ite_eq_right (by simp)]
    unfold deliverBatch
    cases h : localBatch m c e with
    | error => rfl
    | ok r =>
      cases r with
      | none => rfl
      | some b =>
        simp only [result,wide,Bool.false_eq_true,ite_false,Bool.false_and]
        simp only [bind,Except.bind,admitted]
        cases allowed m (p.set! i b.population[0]!) <;> cases e.2.tag == "after" <;> rfl
  | true =>
    obtain ⟨_,_,d,_,eq,allow⟩ := permitted wide ok
    change c = Host.advance m p[i]! d at eq
    subst c
    change Allowed m p[i]! d e at allow
    have port : closedPort m (flat p)[i]! (e.1,e.2.tag) ≠ true := by
      rw [flat_get,← strip_advance m p[i]! d]
      simpa only [closedPort,strip_state] using closed
    rw [batch_eq wide allow,decide_open port,ite_eq_left rfl,
      flat_get,strip_advance]
    cases h : localBatch m (strip p[i]!) e with
    | error => rfl
    | ok r =>
      cases r with
      | none => rfl
      | some b =>
        simp only [result,wide,ite_true,Bool.true_and]
        simp only [bind,Except.bind,admitted]
        rw [capacity m p i (Host.advance m p[i]! d) b]
        unfold applyBatch
        cases allowed m (p.set! i (stamp m (Host.advance m p[i]! d) b.population[0]! b.reset)) <;>
          cases e.2.tag == "after" <;> cases htime : onTime m (Host.advance m p[i]! d) b.watch <;> simp [pure,Except.pure,throw,throwThe,MonadExceptOf.throw,htime]

theorem access (ok : Host.Permitted m p ⟨i,c,e⟩) : i < p.size ∧ Access m p i := by
  cases h : Host.lock m p with
  | none => exact ⟨(show i < p.size ∧ _ from by simpa only [Host.Permitted,h] using ok).1,.inl h⟩
  | some j =>
    have eq : i = j := by simp only [Host.Permitted,h] at ok; exact ok.1
    subst j
    exact ⟨((locked ..).mp h).1,.inr h⟩

theorem step_iff :
    Host.Step m p q ↔ ∃ i c e, Host.Permitted m p ⟨i,c,e⟩ ∧
      ∃ b, proposal m c e = .ok (some b) ∧ (dense m && !onTime m c b.watch) ≠ true ∧
        allowed m q ∧ q = p.set! i (result m c b) := by
  constructor
  · rintro ⟨⟨i,c,e⟩,ok,b,hb,rfl⟩
    refine ⟨i,c,e,ok,?_⟩
    dsimp only at hb
    rw [batch_rule ok] at hb
    split at hb
    · contradiction
    · cases hb
    · split at hb
      · rename_i b' eq good
        split at hb
        · contradiction
        · rename_i safe
          cases hb
          exact ⟨_,eq,safe,good,rfl⟩
      · split at hb <;> cases hb
  · rintro ⟨i,c,e,ok,b,hb,safe,good,rfl⟩
    exact ⟨_,ok,{b with population := p.set! i (result m c b)},by
      dsimp only
      rw [batch_rule ok,hb]
      simp only [good,safe,ite_true,Bool.false_eq_true,ite_false],rfl⟩

theorem one_due (hp : Host.Reachable m n p) :
    Exclusive m p := by
  apply exclusive_of_steps _ hp
  intro x y step
  obtain ⟨i,c,e,h,_,_,_,_,eq⟩ := step_iff.mp step
  exact ⟨i,(access h).1,(access h).2,_,eq⟩

theorem invariant (free : idle m)
    (hp : Host.Reachable m n p) : p.size = n ∧ allowed m p := by
  induction hp with
  | initial =>
    refine ⟨by simp [initial],allowed_iff.mpr ?_⟩
    intro item mem
    have zero : load item.2.2 (fresh m) = 0 := beq_iff_eq.mp (List.all_eq_true.mp free item mem)
    have h : ((List.range (initial m n).size).map (usage (initial m n) item.2.2)).sum = 0 := by
      apply List.sum_eq_zero_iff_forall_eq_nat.mpr
      intro _ hh
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hh
      rw [usage,initial_get m (by simpa [initial] using hi),zero]
    exact h ▸ Nat.zero_le _
  | next _ step ih =>
    obtain ⟨_,_,_,_,_,_,_,ok,rfl⟩ := step_iff.mp step
    exact ⟨by simpa using ih.1,ok⟩

theorem View.permit (v : View m xs f p q) (ex : Exclusive m p) (eq : Exclusive m q) (hi : i ∈ xs)
    (ok : Host.Permitted m p ⟨i,c,e⟩) : Host.Permitted m q ⟨f i,c,e⟩ := by
  obtain ⟨gateP,solo⟩ := (permission (v.sel.src i hi)).mp ok
  have clear := (gate (v.sel.src i hi) ex).mp gateP
  apply (permission (v.sel.dst i hi)).mpr
  rw [v.same i hi]
  refine ⟨?_,solo⟩
  apply (gate (v.sel.dst i hi) eq).mpr
  · intro j hj ne
    by_cases h : j ∈ xs.map f
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      rw [v.same _ ha]
      exact clear a (v.sel.src a ha) (fun eq => ne (congrArg f eq))
    exact (v.other j hj h).1

theorem initial_view (free : idle m) (sel : Selection n k xs f) :
    View m xs f (initial m n) (initial m k) := by
  refine ⟨by simpa [initial] using sel,?_,?_⟩
  · intro i hi
    rw [initial_get m (sel.src i hi),initial_get m (sel.dst i hi)]
  · intro j hj _
    rw [initial_get m (by simpa [initial] using hj)]
    exact neutral_fresh free

def Acts (m : Model) (p q : Population) (i : Nat) :=
  ∃ c e, Host.Permitted m p ⟨i,c,e⟩ ∧
    ∃ b, proposal m c e = .ok (some b) ∧ (dense m && !onTime m c b.watch) ≠ true ∧
      allowed m q ∧ q = p.set! i (result m c b)

def Outside (xs : List Nat) (saved : Nat → Case) (q : Population) :=
  ∀ j < q.size, j ∉ xs → q[j]! = saved j

-- Even a self-loop at a selected slot must produce a step. Keep this
-- evidence separate from the case where projection drops the move.
theorem View.selected {y} (v : View m xs f p q)
    (hp : Host.Reachable m n p) (hq : Host.Reachable m k q) (mem : i ∈ xs)
    (act : Acts m p y i) :
    ∃ z, Host.Step m q z ∧ View m xs f y z ∧
      ∀ saved, Outside (xs.map f) saved q → Outside (xs.map f) saved z := by
  obtain ⟨c,e,ok,b,hb,safe,good,rfl⟩ := act
  have w := v.update mem (result m c b)
  have edge := step_iff.mpr ⟨_,_,_,v.permit (one_due hp) (one_due hq) mem ok,
    b,hb,safe,w.admissible good,rfl⟩
  refine ⟨_,edge,w,?_⟩
  intro saved rest j hj out
  have lt : j < q.size := by simpa using hj
  have ne : f i ≠ j := by rintro rfl; exact out (List.mem_map_of_mem mem)
  rw [set_get _ lt,ite_eq_right ne,rest _ lt out]

theorem View.skipped {y} (v : View m xs f p q) (mem : i ∉ xs) (act : Acts m p y i) :
    View m xs f y q := by
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := act
  refine ⟨by simpa using v.sel,?_,v.other⟩
  intro j hj
  have ne : i ≠ j := by rintro rfl; contradiction
  rw [set_get _ (v.sel.src j hj),ite_eq_right ne,v.same _ hj]

-- Dropping an unselected step preserves observations but can remove
-- an edge. A path property using next cannot use this simulation.
theorem View.advance {y} (v : View m xs f p q)
    (hp : Host.Reachable m n p) (hq : Host.Reachable m k q) (step : Host.Step m p y) :
    ∃ z, (z = q ∨ Host.Step m q z) ∧ View m xs f y z ∧
      ∀ saved, Outside (xs.map f) saved q → Outside (xs.map f) saved z := by
  obtain ⟨i,act⟩ := step_iff.mp step
  by_cases mem : i ∈ xs
  · obtain ⟨z,h,w,keep⟩ := v.selected hp hq mem act
    exact ⟨z,.inr h,w,keep⟩
  exact ⟨q,.inl rfl,v.skipped mem act,fun _ => id⟩

theorem project (free : idle m)
    (sel : Selection n k xs f) (hp : Host.Reachable m n p) :
    ∃ q, Host.Reachable m k q ∧ View m xs f p q := by
  induction hp with
  | initial => exact ⟨_,.initial,initial_view free sel⟩
  | @next x y hx step ih =>
    obtain ⟨q,hq,v⟩ := ih
    obtain ⟨z,rfl|h,w,_⟩ := v.advance hx hq step
    · exact ⟨_,hq,w⟩
    exact ⟨_,hq.next h,w⟩

end Fox.Flow.Zone.Cutoff
