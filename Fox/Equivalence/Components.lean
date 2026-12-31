import Fox.Equivalence.Composition
import Fox.Equivalence.Explore

/- Keep the correlation between deliveries through a relay without
   enumerating the unrelated desks in the same case. Each public input
   starts one FIFO. Its component must cover the entire queue. Capacity
   and forbidden combinations are still checked on the actual records. -/
namespace Fox.Equivalence.Components
open Flow Composition

local instance : BEq Slot := instBEqOfDecidableEq

abbrev Owner := String → String
abbrev State := String × Case

def groups (m : Flow.Model) (owner : Owner) := ((names m).map owner).eraseDups

def project (owner : Owner) (g : String) (c : Case) := c.filter fun z => owner z.1 == g

private def put (c : Case) (k : String) (t : Slot) : Case :=
  c.map fun z => (z.1,if z.1 == k then t else z.2)

-- A matching refusal stops the cascade. Its intermediate state is never
-- saved. Finish, cycle, undo and other early exits are shared by the real
-- Cascade.run on both sides, so checking beyond them is conservative.
private def walk (a b : Flow.Model) (owner : Owner) (g : String) (root c : Case)
    (q : List Delivery) : Nat → Option Case
  | 0 => if q.isEmpty then some c else none
  | n+1 =>
    match q with
    | [] => some c
    | (k,e) :: tail =>
      if owner k = g then
        match turnAt a c (k,e), turnAt b c (k,e) with
        | .ok l, .ok r =>
          if l = r then
            match l with
            | .reject _ => some root
            | .commit t ws => walk a b owner g root (put c k t) (tail ++ forward a.links k ws) n
          else none
        | _,_ => none
      else none

private def root (a : Flow.Model) (owner : Owner) (g : String) : State :=
  (g,project owner g (blank a))

private def offers (a : Flow.Model) (owner : Owner) (g : String) :=
  a.offers.filter fun e => owner e.1 == g

-- Every connected part has its own root. One graph of labelled local
-- states shares the search budget without taking a Cartesian product.
def graph (a b : Flow.Model) (owner : Owner) : Graph State Delivery where
  start := root a owner ((groups a owner).headD "")
  valid s := s.2.all fun z => concrete z.2
  moves s := offers a owner s.1
  next s e := (walk a b owner s.1 s.2 s.2 [e] 256).map (s.1,·)

def fits (a : Flow.Model) (owner : Owner) (d : List State) (c : Case) :=
  decide (c.map Prod.fst = names a) &&
    (groups a owner).all fun g => decide ((g,project owner g c) ∈ d)

def compatible (a b : Flow.Model) :=
  context a b && a.offers.all fun e => decide (e.1 ∈ names a)

variable {a b : Flow.Model} {owner : Owner} {d : List State} {c : Case} {k g : String}

private theorem lookup_project (owner : Owner) (k : String) (c : Case) :
    (project owner (owner k) c).lookup k = c.lookup k := by
  induction c with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨j,w⟩ := z
    by_cases h : k = j
    · simp [project,h]
    · simp only [project,List.filter_cons] at *
      split <;> simp [List.lookup_cons,beq_eq_false_iff_ne.mpr h,ih]

private theorem put_here (owner : Owner) (k : String) (c : Case) (t : Slot) :
    project owner (owner k) (put c k t) = put (project owner (owner k) c) k t := by
  simp [project,put,List.filter_map,Function.comp_def]

private theorem put_elsewhere (ne : owner k ≠ g) (c : Case) (t : Slot) :
    project owner g (put c k t) = project owner g c := by
  unfold project put
  rw [List.filter_map]
  apply (List.map_congr_left (g := id) ?_).trans (List.map_id _)
  rintro ⟨j,w⟩ h
  have eq : owner j = g := beq_iff_eq.mp (List.mem_filter.mp h).2
  have diff : j ≠ k := fun he => ne (he ▸ eq)
  simp [diff]

-- During a run keep the unconsumed suffix of the checked local walk.
-- Every other component remains at its original boundary.
private def Pending (a b : Flow.Model) (owner : Owner) (d : List State)
    (c : Case) (q : List Delivery) : Prop :=
  c.map Prod.fst = names a ∧ ∃ g root n t, (g,t) ∈ d ∧
    walk a b owner g root (project owner g c) q n = some t ∧
    ∀ j ∈ groups a owner, g ≠ j → (j,project owner j c) ∈ d

private theorem step {e : Record} {tail : List Delivery}
    (hc : Pending a b owner d c ((k,e)::tail)) :
    ∃ answer, turnAt a c (k,e) = .ok answer ∧ turnAt b c (k,e) = .ok answer ∧
      ∀ t ws, answer = .commit t ws → ∀ out,
        Pending a b owner d (put c k t) (Cascade.route a.links k ws tail out).1 := by
  obtain ⟨order,g,root,n,y,mem,path,others⟩ := hc
  cases n with
  | zero => contradiction
  | succ n =>
    rw [walk] at path
    split at path <;> try contradiction
    subst g
    simp only [turnAt,lookup_project] at path
    split at path <;> try contradiction
    rename_i l r left right
    split at path <;> try contradiction
    subst r
    refine ⟨l,left,right,?_⟩
    rintro t ws rfl out
    refine ⟨?_,owner k,root,n,y,mem,?_,?_⟩
    · simpa only [put,List.map_map,Function.comp_def] using order
    · rw [fifo,put_here]
      exact path
    · intro j hj ne
      rw [put_elsewhere ne]
      exact others j hj ne

private theorem member (owner : Owner) (hk : k ∈ names a) : owner k ∈ groups a owner :=
  List.mem_eraseDups.mpr (List.mem_map_of_mem hk)

theorem locality (ctx : compatible a b) (ok : (graph a b owner).check d)
    (fresh : fits a owner d (blank a)) : Composition.Local a b (fits a owner d) := by
  simp only [compatible,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ctx
  obtain ⟨ctx,publicInputs⟩ := ctx
  have closed := (Graph.closed ok).2
  have agreement : Agreement a b (fits a owner d) (Pending a b owner d) := by
    refine ⟨shared ctx,?_,step,?_⟩
    · intro s e hs he
      simp only [fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hs
      have g := member owner (publicInputs e he)
      have edges := (closed _ (hs.2 _ g)).2
      obtain ⟨t,mem,path⟩ := edges e (List.mem_filter.mpr ⟨he,by simp⟩)
      obtain ⟨u,walked,rfl⟩ := Option.map_eq_some_iff.mp path
      exact ⟨hs.1,owner e.1,_,256,u,mem,walked,fun j hj _ => hs.2 j hj⟩
    · intro s hs
      obtain ⟨order,g,root,n,t,mem,path,others⟩ := hs
      have saved (j) (hj : j ∈ groups a owner) : (j,project owner j s) ∈ d := by
        by_cases eq : g = j
        · subst j
          have same : project owner g s = t := by cases n <;> simpa [walk] using path
          exact same.symm ▸ mem
        exact others j hj eq
      have fixed : Flow.normalize s = s := by
        apply normalize_concrete
        intro z hz
        have g' := member owner (show z.1 ∈ names a from order ▸ List.mem_map_of_mem hz)
        have valid := (closed _ (saved _ g')).1
        exact List.all_eq_true.mp valid z (List.mem_filter.mpr ⟨hz,by simp⟩)
      rw [fixed]
      simp only [fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
      exact ⟨order,saved⟩
  exact ⟨agreement.stable,fresh⟩

-- The grouping is a search hint. A link can have a nested alias, so
-- merge every matching prefix with the destination. The checked walk
-- rejects any delivery that actually leaves the proposed component.
def partition (m : Flow.Model) : Owner :=
  let keys := names m
  let parts := m.links.foldl (fun (parts : Table String) link =>
    let target := (parts.lookup link.2.1).getD link.2.1
    let sources := parts.filterMap fun (k,g) =>
      if link.1.startsWith (k ++ ".") then some g else none
    parts.map fun (k,g) => (k,if sources.contains g then target else g))
    (keys.map fun k => (k,k))
  fun k => (parts.lookup k).getD k

structure Stats where
  participants : List String
  states : Nat
  transitions : Nat

def prove (a b : Flow.Model) :
    Option (List Stats × {P : Case → Bool // Composition.Local a b P}) := do
  guard (a.roles.length ≤ stateLimit && a.offers.length ≤ payloadLimit)
  if ctx : compatible a b then
    let owner := partition a
    let parts := groups a owner
    guard (parts.length > 1)
    let (_,d) ← exploreTogether (graph a b owner) (parts.tail.map (root a owner))
    if fresh : fits a owner d.val (blank a) then
      let stats := parts.map fun g =>
        let participants := (names a).filter fun k => owner k == g
        let states := d.val.countP fun s => s.1 == g
        {participants,states,transitions := states * (offers a owner g).length : Stats}
      return (stats,⟨fits a owner d.val,locality ctx d.property fresh⟩)
  none

open Portable.Linked in
theorem fromFresh (ok : (prove a b).isSome) (n : Nat) (xs : List Input) :
    turns (attempt a) (initial a n) xs = turns (attempt b) (initial b n) xs :=
  ((prove a b).get ok).2.property.fromFresh n xs

end Fox.Equivalence.Components
