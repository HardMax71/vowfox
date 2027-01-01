import Fox.History.Fair

/- Successive payload slots are independent. Changing a future slot preserves
   every committed decision, including its emitted records. -/
namespace Fox.History
open Expr

def userName (k : String) : Bool := k.toList.head? != some 'v'

def clean (x : Expr) := x.names.all userName

def cleanRecord (r : Record) := r.fields.all fun f => clean f.2

def cleanBranch (b : Rule) :=
  clean b.enabled && match b.result with
  | .reject _ => true
  | .commit t ws => cleanRecord t && ws.all cleanRecord

def cleanProgram (m : Program) :=
  m.routes.all fun r => clean r.domain && r.rules.all cleanBranch

theorem val_eq {x : Expr} {α β : Assignment}
    (h : ∀ k ∈ x.names, α.lookup k = β.lookup k) : x.val α = x.val β := by
  induction x with
  | num | truth => rfl
  | var k => simp only [val,h k (by simp [names])]
  | choose p x y ip ix iy =>
    simp only [names,List.mem_eraseDups,List.mem_append] at h
    simp only [val,ip (fun k hk => h k (.inl (.inl hk))), ix (fun k hk => h k (.inl (.inr hk))),
      iy (fun k hk => h k (.inr hk))]
  | op sym a b ih il =>
    simp only [names,List.mem_eraseDups,List.mem_append] at h
    exact op_val_congr sym (ih fun k hk => h k (.inl hk)) (il fun k hk => h k (.inr hk))

def Agree (α β : Assignment) := ∀ k, userName k → α.lookup k = β.lookup k

theorem Agree.prefix {α β} (agree : Agree α β) (p : Assignment) :
    Agree (p ++ α) (p ++ β) := by
  intro k hk
  simp only [List.lookup_append,agree k hk]

theorem Agree.holds {α β x} (agree : Agree α β) (ok : clean x) :
    x.Holds α ↔ x.Holds β := by
  unfold Holds
  rw [val_eq (fun k hk => agree k (List.all_eq_true.mp ok k hk))]

theorem Agree.record {α β r} (agree : Agree α β) (ok : cleanRecord r) :
    r.evaluate α = r.evaluate β := by
  unfold Record.evaluate
  congr 1
  apply List.map_congr_left
  rintro ⟨k,v⟩ h
  have cleanV : clean v := List.all_eq_true.mp ok _ h
  simp only [val_eq (x := v) (fun x hx => agree x (List.all_eq_true.mp cleanV x hx))]

private theorem slot_private (i k) : ¬ userName (slot i k) := by
  cases i <;> simp [userName,slot,String.toList_append,show "v".toList = ['v'] by decide,
    show "v_".toList = ['v','_'] by decide]

private theorem slot_inj {i j k v} (h : slot i k = slot j v) : i = j ∧ k = v := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simpa [slot] using h
    | succ j =>
      have := congrArg String.toList h
      cases j <;> simp [slot,String.toList_append,show "v".toList = ['v'] by decide,
        show "v_".toList = ['v','_'] by decide] at this
  | succ i ih =>
    cases j with
    | zero =>
      have := congrArg String.toList h
      cases i <;> simp [slot,String.toList_append,show "v".toList = ['v'] by decide,
        show "v_".toList = ['v','_'] by decide] at this
    | succ j =>
      obtain ⟨rfl,rfl⟩ := ih (j := j) (by simpa [slot] using h)
      exact ⟨rfl,rfl⟩

def patch (n : Nat) (vs ρ : Assignment) := vs.map (fun x => (slot n x.1,x.2)) ++ ρ

theorem patch_agree (n vs ρ) : Agree ρ (patch n vs ρ) := by
  intro k hk
  let tape := vs.map fun x : String × Int => (slot n x.1,x.2)
  have miss : tape.lookup k = none := by
    refine List.lookup_eq_none_iff.mpr ?_
    intro x h
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
    exact bne_iff_ne.mpr fun eq => slot_private n y.1 (by rw [← show k = slot n y.1 from eq]; exact hk)
  unfold patch
  rw [List.lookup_append]
  rw [miss]; rfl

private theorem older {j n} (lt : j < n) (k vs ρ) :
    (patch n vs ρ).lookup (slot j k) = ρ.lookup (slot j k) := by
  let tape := vs.map fun x : String × Int => (slot n x.1,x.2)
  have miss : tape.lookup (slot j k) = none := by
    refine List.lookup_eq_none_iff.mpr ?_
    intro x h
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
    exact bne_iff_ne.mpr fun eq => (Nat.ne_of_lt lt) (slot_inj eq).1
  unfold patch
  rw [List.lookup_append]
  rw [miss]; rfl

theorem at_slot {k vs w} (n ρ) (h : vs.lookup k = some w) :
    (patch n vs ρ).lookup (slot n k) = some w := by
  induction vs with
  | nil => simp at h
  | cons p vs ih =>
    rcases p with ⟨a,b⟩
    simp only [patch,List.map_cons,List.cons_append,List.lookup_cons] at *
    by_cases eq : k = a
    · simpa [eq] using h
    · have ne : slot n k ≠ slot n a := fun e => eq (slot_inj e).2
      simpa [beq_eq_false_iff_ne.mpr ne] using ih (by simpa [beq_eq_false_iff_ne.mpr eq] using h)

theorem Agree.commit {α β} {r : Route} {target ws}
    (agree : Agree α β) (cleanR : r.rules.all cleanBranch)
    (answer : r.handler.Answers α (.commit target ws)) :
    r.handler.Answers β (.commit target ws) := by
  obtain ⟨a,ha,en,eq⟩ := (Core.compilation_preserves_semantics ..).mpr answer
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  have cleanB := Bool.and_eq_true_iff.mp (List.all_eq_true.mp cleanR _ hb)
  apply (Core.compilation_preserves_semantics ..).mp
  refine ⟨Rule.denote _ b,List.mem_map.mpr ⟨b,hb,rfl⟩,(agree.holds cleanB.1).mp en,?_⟩
  cases he : b.result with
  | reject => simp [Rule.denote,he,evaluateAnswer] at eq
  | commit t ws =>
    simp only [Rule.denote,he,evaluateAnswer] at eq ⊢
    have both := cleanB.2
    simp only [he,Bool.and_eq_true,List.all_eq_true] at both
    rw [← agree.record both.1, ← List.map_congr_left
      (fun w hw => agree.record (both.2 w hw))]
    exact eq

theorem replay_patch {m ρ l n} (ok : cleanProgram m) (reach : Reached m ρ l)
    (vs : Assignment) (le : l.events.length ≤ n) : Reached m (patch n vs ρ) l := by
  induction reach with
  | fresh => exact .fresh
  | @next l t prev step ih =>
    cases step with
    | @commit r target ws hr tag dom answer =>
      simp only [List.length_append,List.length_cons,List.length_nil] at le
      have agree : Agree (input m ρ l r.event) (input m (patch n vs ρ) l r.event) := by
        simp only [input,payload,List.map_map,Function.comp_def,val,older (show l.events.length < n by omega)]
        exact (patch_agree n vs ρ).prefix _
      have cleanR := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ hr)
      refine .next (ih (by omega)) (.commit hr tag ((agree.holds cleanR.1).mp dom) ?_)
      exact agree.commit cleanR.2 answer

end Fox.History
