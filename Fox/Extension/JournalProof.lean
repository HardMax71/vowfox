import Fox.Extension.Journal

namespace Fox.Journal

-- Instantiate the aggregate checks with the actual receipt table. Only a
-- present, positive receipt may be replaced, and its ID stays in the table.
inductive Ledger.Adjusted (b : Ledger) (high : Nat) (ρ : Assignment) : Adjustment → Ledger → Prop where
  | amend {qty} :
      (ρ.lookup "quantity").getD 0 = qty → 0 < qty → qty ≤ high → qty ≠ b.total →
      (ρ.lookup "otherCredits").getD 0 = (b.credits.map Prod.snd).sum →
      Adjusted b high ρ .amend (b.amend qty)
  | correct {target old qty} :
      (ρ.lookup "quantity").getD 0 = qty → 0 < qty → qty ≤ high → qty ≠ old →
      (ρ.lookup "receipt").getD 0 = old → (target,old) ∈ b.credits → 0 < old →
      (ρ.lookup "otherCredits").getD 0 + old = (b.credits.map Prod.snd).sum →
      Adjusted b high ρ .correct (b.replace target old qty)
  | reverse {target old} :
      (ρ.lookup "receipt").getD 0 = old → (target,old) ∈ b.credits → 0 < old →
      (ρ.lookup "otherCredits").getD 0 + old = (b.credits.map Prod.snd).sum →
      Adjusted b high ρ .reverse (b.replace target old 0)

private theorem credit_nonnegative {b : Ledger} (h : b.Reachable) :
    ∀ x ∈ b.credits, (0 : Int) ≤ x.2 := by
  induction h with
  | issue => simp
  | count _ _ _ less ih =>
    simp only [Ledger.progress,List.forall_mem_cons]
    exact ⟨by omega,ih⟩
  | amendment _ _ ih => exact ih
  | correction _ _ _ nonnegative _ _ ih =>
    simp only [Ledger.replace,List.forall_mem_map]
    intro x hx
    split
    · exact nonnegative
    · exact ih x hx

private theorem credit_bound {target old} {cs : Table Int}
    (entry : (target,old) ∈ cs) (nonnegative : ∀ x ∈ cs, 0 ≤ x.2) :
    old ≤ (cs.map Prod.snd).sum := by
  have positive (xs : Table Int) (pos : ∀ x ∈ xs, 0 ≤ x.2) :
      0 ≤ (xs.map Prod.snd).sum := by
    induction xs with
    | nil => simp
    | cons _ xs ih =>
      rw [List.forall_mem_cons] at pos
      simp only [List.map_cons,List.sum_cons]
      exact Int.add_nonneg pos.1 (ih pos.2)
  induction cs with
  | nil => simp at entry
  | cons x cs ih =>
    rw [List.forall_mem_cons] at nonnegative
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp entry with rfl | mem
    · exact Int.le_add_of_nonneg_right (positive cs nonnegative.2)
    · have := ih mem nonnegative.2
      omega

private theorem Ledger.Adjusted.others {b : Ledger} {high ρ mode next} (h : b.Reachable)
    (step : b.Adjusted high ρ mode next) : 0 ≤ (ρ.lookup "otherCredits").getD 0 := by
  cases step with
  | amend _ _ _ _ agg =>
    have := Ledger.accounting h
    omega
  | correct _ _ _ _ _ entry _ agg | reverse _ entry _ agg =>
    have := credit_bound entry (credit_nonnegative h)
    omega

/-- An accepted ledger edit preserves the process invariant under simultaneous
    replacement of the balance fields and accounts for every receipt. -/
theorem Safe.ledger {m j} (safe : Safe m j) {s b mode ρ next}
    (pending : s ∈ j.duty.pending) (prior : Ledger.Reachable b)
    (bounds : (m.bounds ((m.states.lookup s).getD [])
      (variables "state" ((m.states.lookup s).getD []))).Holds ρ)
    (inv : (m.inv s).Holds ρ)
    (left : (ρ.lookup ("state_" ++ j.qty.left)).getD 0 = b.left)
    (total : (ρ.lookup ("state_" ++ j.qty.total)).getD 0 = b.total)
    (posted : b.Adjusted j.high ρ mode next)
    (positive : 0 < next.left) (bounded : next.left ≤ j.high) (room : next.left ≤ next.total) :
    next.Reachable ∧
    (m.inv s).Holds (("state_" ++ j.qty.total,next.total) :: ("state_" ++ j.qty.left,next.left) :: ρ) ∧
      next.left + (next.credits.map Prod.snd).sum = next.total := by
  have accounting := Ledger.accounting prior
  have preserved := safe s pending mode ρ
  unfold Adjustment.Preserves at preserved
  have valid := preserved bounds inv (posted.others prior)
  suffices next.Reachable ∧
      (m.inv s).Holds (("state_" ++ j.qty.total,next.total) :: ("state_" ++ j.qty.left,next.left) :: ρ) from
    ⟨this.1,this.2,(Ledger.accounting this.1).2.2.2⟩
  cases posted with
  | amend qty pos high ne agg =>
    refine ⟨.amendment prior positive,?_⟩
    simp only [left,total,qty,agg] at valid
    exact (valid ⟨pos,high⟩ ne accounting.2.2.2 ⟨positive,bounded⟩ room).1
  | correct qty pos high ne receipt entry credit agg =>
    refine ⟨.correction prior entry credit (Int.le_of_lt pos) positive room,?_⟩
    simp only [left,total,qty,receipt,agg] at valid
    exact (valid credit ⟨pos,high⟩ ne accounting.2.2.2 ⟨positive,bounded⟩ room).1
  | reverse receipt entry credit agg =>
    refine ⟨.correction prior entry credit (Int.le_refl _) positive room,?_⟩
    simp only [left,total,receipt,agg] at valid
    simp only [Ledger.replace,Int.sub_zero] at positive bounded room ⊢
    exact (valid credit accounting.2.2.2 ⟨positive,bounded⟩ room).1

end Fox.Journal
