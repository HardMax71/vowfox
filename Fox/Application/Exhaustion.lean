import Fox.Application.Schedules

/- A completed traversal proves that every admissible schedule has the
   requested verdict. A counterexample candidate must be completed and
   checked independently. Running out of work or fuel proves nothing. -/
namespace Fox.Placement.Exhaustion
open Schedules Flow.Zone Fox.Runtime

variable {S E W : Type}

structure Problem (S E W : Type) where
  machine : Machine S E W
  obs : Nat → Observation S E W
  pre : Before
  size : Nat
  budget : Nat

variable (q : Problem S E W)

def Goal (p : Position S) (xs : List Nat) (z : Matrix) (want : Bool) :=
  All q.machine q.obs q.pre (some p) xs z want

structure Entry (want : Bool) where
  pos : Position S
  ids : List Nat
  zone : Matrix
  done : Goal q pos ids zone want

structure Counts where
  regions : Nat := 0
  reused : Nat := 0
  stable : Nat := 0
  simultaneous : Nat := 0
  deriving Inhabited

structure State (want : Bool) extends Counts where
  cache : Std.HashMap (List Nat) (List (Entry q want)) := {}

structure Proposal where
  time : Nat → Nat
  prefixRev : List Nat
  rest : List Nat

inductive Trial (σ : Type) (P : Prop) where
  | proven (s : σ) (proof : P)
  | counter (s : σ) (proposal : Proposal)
  | stopped (s : σ) (why : String)

private def each {α σ : Type} (P : α → Prop) (visit : ∀ a, σ → Trial σ (P a)) :
    (xs : List α) → σ → Trial σ (∀ x ∈ xs, P x)
  | [],s => .proven s (by simp)
  | a::tail,s =>
    match visit a s with
    | .counter t c => .counter t c
    | .stopped t msg => .stopped t msg
    | .proven t head =>
      match each P visit tail t with
      | .proven u rest => .proven u (List.forall_mem_cons.mpr ⟨head,rest⟩)
      | .counter u c => .counter u c
      | .stopped u msg => .stopped u msg

variable [DecidableEq S]

private def same (p r : Position S) :=
  decide (p.frame.current = r.frame.current ∧ p.frame.stack = r.frame.stack ∧
    p.origin.index = r.origin.index ∧ p.origin.initial = r.origin.initial)

private theorem eq_of_same {p r : Position S} (ok : same p r) : p = r := by
  obtain ⟨⟨_,_⟩,⟨_,_⟩⟩ := p
  obtain ⟨⟨_,_⟩,⟨_,_⟩⟩ := r
  simp [same] at ok
  obtain ⟨rfl,rfl,rfl,rfl⟩ := ok
  rfl

-- The lookup is only a hint. Recheck all components of the key and
-- containment. Never close a large dense matrix merely to try a hit.
private def cached {want} (p : Position S) (xs : List Nat) (z : Matrix) :
    List (Entry q want) → Option (PLift (Goal q p xs z want))
  | [] => none
  | e::es =>
    if h : xs = e.ids ∧ same p e.pos then
      if sub : inside z e.zone then
        some ⟨by
          rw [h.1,eq_of_same h.2]
          exact fun v ys perm order valid => e.done v ys perm order (inside_sound sub valid)⟩
      else if sub : q.size ≤ 12 ∧ covered q.size z [e.zone] then
        some ⟨by
          rw [h.1,eq_of_same h.2]
          exact reuse _ _ _ sub.2 (by simpa [Goal] using e.done)⟩
      else cached p xs z es
    else cached p xs z es

-- A suffix whose observations all preserve the very same position for
-- every feasible time can be checked once per call, even on a large tie.
private def quietCell (p : Position S) (i : Nat) (c : Matrix) :=
  match solve q.size c with
  | .empty _ => true
  | .unknown => false
  | .point t _ _ =>
    match advance q.machine q.obs p i (fun j => t j) with
    | none => false
    | some next => same p next

private def cells (p : Position S) (i : Nat) (z : Matrix) :=
  split (cuts p.origin i (q.machine.delay p.frame.current) (q.obs i).age) z

def quiet (p : Position S) (xs : List Nat) (z : Matrix) :=
  xs.all fun i => (cells q p i z).all (quietCell q p i)

theorem quiet_sound {p xs z} (ok : quiet q p xs z) : Goal q p xs z true := by
  intro v ys perm ord valid
  have stableAt (i : Nat) (mem : i ∈ xs) :
      advance q.machine q.obs p i v = some p := by
    obtain ⟨c,cell,sat⟩ := (split_iff (cuts p.origin i (q.machine.delay p.frame.current)
      (q.obs i).age) z v).mpr valid
    have test := List.all_eq_true.mp (List.all_eq_true.mp ok _ mem) c cell
    unfold quietCell at test
    generalize solve q.size c = res at test
    cases res with
    | empty empty => exact (empty _ sat).elim
    | unknown => contradiction
    | point t _ point =>
      have eq : advance q.machine q.obs p i v =
          advance q.machine q.obs p i (fun j => t j) := by
        unfold Schedules.advance effect
        simp only [stable q.machine p.frame (q.obs i).input cell sat point]
      rw [eq]
      dsimp only at test
      split at test
      · contradiction
      next r h => rw [h,eq_of_same test]
  have sub : ∀ i ∈ ys, i ∈ xs := fun _ h => perm.mem_iff.mp h
  clear perm ord
  induction ys with
  | nil => rfl
  | cons i ys ih =>
    rw [Schedules.replay,stableAt i (sub i List.mem_cons_self)]
    exact ih fun _ h => sub _ (List.mem_cons_of_mem _ h)

def search (want : Bool) : Nat → (p : Position S) → (xs : List Nat) → (z : Matrix) →
    List Nat → State q want → Trial (State q want) (Goal q p xs z want)
  | 0,_,_,_,_,s => .stopped s "Incomplete enumeration."
  | fuel+1,p,xs,z,path,s =>
    if empty : xs = [] then
      if h : want = true then
        .proven s (by
          intro v ys perm _ _
          subst xs want
          rw [← List.Perm.nil_eq perm.symm]
          rfl)
      else .stopped s "Empty suffix requires a witness."
    else if fast : want = true ∧ xs.length ≥ 4 ∧ quiet q p xs z then
      .proven {s with stable := s.stable + xs.length} (fast.1.symm ▸ quiet_sound q fast.2.2)
    else
      let checkCell := fun i (rest : List Nat) c (s : State q want) =>
        (show Trial (State q want) (Checked q.machine q.obs q.pre q.size p i rest c want) from
          if s.regions ≥ q.budget then .stopped s "Region limit reached."
          else
            let t := {s with regions := s.regions + 1}
            match eq : solve q.size c with
            | .empty _ => .proven t (by simp [Checked,eq])
            | .unknown => .stopped t "No checked clock assignment."
            | .point times _ _ =>
              let v : Valuation := fun j => times j
              let proposal := Proposal.mk times (i::path) rest
              match move : advance q.machine q.obs p i v with
              | none =>
                if h : want = false then
                  .proven t (by
                    unfold Checked
                    rw [eq]
                    change All _ _ _ (advance q.machine q.obs p i v) _ _ _
                    rw [move,h]
                    intro _ _ _ _ _
                    simp [Schedules.replay])
                else .counter t proposal
              | some next =>
                if last : rest = [] then
                  if h : want = true then
                    .proven t (by
                      unfold Checked
                      rw [eq]
                      change All _ _ _ (advance q.machine q.obs p i v) _ _ _
                      rw [move,last,h]
                      intro _ ys perm _ _
                      rw [← List.Perm.nil_eq perm.symm]
                      rfl)
                  else .counter t proposal
                else
                  let old := t.cache.getD rest []
                  let suffix : Trial (State q want) (Goal q next rest c want) :=
                    match cached q next rest c old with
                    | some proof => .proven {t with reused := t.reused+1} proof.down
                    | none => search want fuel next rest c (i::path) t
                  match suffix with
                  | .counter u w => .counter u w
                  | .stopped u msg => .stopped u msg
                  | .proven u proved =>
                    let u := if q.size > 12 then u else
                      {u with cache := u.cache.insert rest (⟨next,rest,c,proved⟩ :: old)}
                    .proven u (by
                      unfold Checked
                      rw [eq]
                      change All _ _ _ (advance q.machine q.obs p i v) _ _ _
                      rw [move]
                      exact proved))
      let test := fun i => ready q.pre (xs.erase i) i →
        ∀ c ∈ parts q.machine q.obs p i (xs.erase i) z,
          Checked q.machine q.obs q.pre q.size p i (xs.erase i) c want
      let visit := fun i t =>
        (show Trial (State q want) (test i) from
          if enabled : ready q.pre (xs.erase i) i then
            match each _ (checkCell i (xs.erase i)) (parts q.machine q.obs p i (xs.erase i) z) t with
            | .counter u w => .counter u w
            | .stopped u msg => .stopped u msg
            | .proven u proof => .proven u (fun _ => proof)
          else .proven t (fun h => (enabled h).elim))
      match each test visit xs s with
      | .proven u proof => .proven u (samples _ _ _ empty proof)
      | .counter u w => .counter u w
      | .stopped u msg => .stopped u msg

end Fox.Placement.Exhaustion
