import Fox.Application.Evidence
import Fox.Application.Exhaustion

namespace Fox.Placement.Exhaustion
open Schedules Flow.Zone

variable {S E W : Type} (q : Problem S E W) (p : Position S) (e : Evidence)

structure Schedule where
  times : Nat → Nat
  ids : List Nat

def Schedule.val (w : Schedule) : Valuation := fun i => w.times i
def observes (w : Schedule) := replay q.machine q.obs w.val (some p) w.ids

-- The public meaning uses the input windows and explicit precedence.
-- Neither the feasibility procedure nor its search budget occurs here.
def Admits (e : Evidence) (w : Schedule) :=
  w.times 0 = 0 ∧ w.ids.Perm e.ids ∧ ordered e.explicit w.val w.ids ∧ e.bounds w.val

def Possible (b : Bool) := ∃ w, Admits e w ∧ observes q p w = b

structure Certified (b : Bool) where
  schedule : Schedule
  ok : Admits e schedule
  matchesClaim : observes q p schedule = b

private def inOrder (pre : Before) (v : Valuation) : List Nat → Bool
  | [] => true
  | i::ys => (ys.all fun j => !pre j i && v i ≤ v j) && inOrder pre v ys

private theorem inOrder_iff (pre : Before) (v : Valuation) (ys : List Nat) :
    inOrder pre v ys ↔ ordered pre v ys := by
  induction ys with
  | nil => simp [inOrder,ordered]
  | cons i ys ih => simp [inOrder,ordered,List.all_eq_true,ih]

def certify (w : Schedule) (b : Bool) : Option (Certified q p e b) :=
  if zero : w.times 0 = 0 then
    if perm : w.ids.mergeSort = e.ids then
      if ord : inOrder e.indexed w.val w.ids then
        if valid : e.compile.all (fun a => decide (w.val a.i - w.val a.j ≤ a.k)) then
          if matchClaim : observes q p w = b then
            some ⟨w,⟨zero,by
              rw [←perm]
              exact (List.mergeSort_perm _ _).symm,
              (inOrder_iff ..).mp (by rwa [e.indexed_eq] at ord),(e.compile_iff w.val).mp fun a h => by
                unfold Bound.holds
                exact of_decide_eq_true (List.all_eq_true.mp valid a h)⟩,matchClaim⟩
          else none
        else none
      else none
    else none
  else none

inductive Verdict where
  | uniform (b : Bool) (w : Certified q p e b)
      (proof : Goal q p e.ids e.compile b)
  | mixed (yes : Certified q p e true) (no : Certified q p e false)

variable {q p e}

def Verdict.includes (r : Verdict q p e) (b : Bool) : Bool :=
  match r with
  | .uniform a .. => a == b
  | .mixed .. => true

theorem Verdict.exactly (r : Verdict q p e) (pre : q.pre = e.pre) (b : Bool) :
    r.includes b ↔ Possible q p e b := by
  cases r with
  | uniform a w proof =>
    simp only [includes,beq_iff_eq]
    constructor
    · rintro rfl
      exact ⟨_,w.ok,w.matchesClaim⟩
    · rintro ⟨s,⟨_,perm,order,sat⟩,obs⟩
      have ord := (e.order_iff sat (fun _ m => perm.mem_iff.mp m)).mpr order
      rw [← pre] at ord
      exact (proof _ _ perm ord ((e.compile_iff _).mpr sat)).symm.trans obs
  | mixed yes no =>
    constructor
    · intro _
      cases b
      · exact ⟨_,no.ok,no.matchesClaim⟩
      · exact ⟨_,yes.ok,yes.matchesClaim⟩
    · intro _
      rfl

-- Each case has its own schedule. The joint observation holds precisely
-- when both component observations hold. Never use this for shared calls.
structure Outcomes where
  admits : Bool → Prop
  includes : Bool → Bool
  exactly : ∀ b, includes b ↔ admits b
  feasible : ∃ b, admits b

def Verdict.outcomes (r : Verdict q p e) (pre : q.pre = e.pre) : Outcomes :=
  ⟨Possible q p e,r.includes,r.exactly pre,by
    cases r with
    | uniform b w _ => exact ⟨b,_,w.ok,w.matchesClaim⟩
    | mixed w _ => exact ⟨true,_,w.ok,w.matchesClaim⟩⟩

def Outcomes.unit : Outcomes :=
  ⟨fun b => b = true,id,by intro b; rfl,⟨true,rfl⟩⟩

-- Store both bits eagerly. Reusing an unevaluated fold here would
-- re-run the entire prefix for each combination at every new case.
@[noinline] def Outcomes.materialize (o : Outcomes) : Outcomes :=
  let yes := o.includes true
  let no := o.includes false
  ⟨o.admits,fun b => if b then yes else no,by
    intro b
    cases b <;> exact o.exactly _,o.feasible⟩

def Outcomes.independent (l r : Outcomes) : Outcomes where
  admits b := ∃ x y, l.admits x ∧ r.admits y ∧ (x && y) = b
  includes b := [true,false].any fun x => [true,false].any fun y =>
    l.includes x && r.includes y && (x && y) == b
  exactly b := by
    simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq,l.exactly,r.exactly]
    constructor
    · rintro ⟨x,_,y,_,⟨a,c⟩,eq⟩
      exact ⟨x,y,a,c,eq⟩
    · rintro ⟨x,y,a,c,eq⟩
      exact ⟨x,by cases x <;> simp,y,by cases y <;> simp,⟨a,c⟩,eq⟩
  feasible := by
    obtain ⟨x,hx⟩ := l.feasible
    obtain ⟨y,hy⟩ := r.feasible
    exact ⟨x && y,x,y,hx,hy,rfl⟩

-- A report describes a nonempty set of replay results. An impossible
-- timeline and an interrupted search cannot be classified here.
inductive Classification where
  | consistent
  | ambiguous
  | inconsistent

def Classification.permits : Classification → Bool → Bool
  | .consistent => id
  | .ambiguous => fun _ => true
  | .inconsistent => Bool.not

def Outcomes.classify (o : Outcomes) : Classification :=
  if o.includes true then
    if o.includes false then .ambiguous else .consistent
  else .inconsistent

theorem Outcomes.classify_exact (o : Outcomes) (b : Bool) :
    o.classify.permits b ↔ o.admits b := by
  obtain ⟨a,ha⟩ := o.feasible
  have someResult := (o.exactly a).mpr ha
  rw [← o.exactly]
  cases a <;> cases b <;> simp [classify,Classification.permits,someResult] <;>
    split <;> simp_all

end Fox.Placement.Exhaustion
