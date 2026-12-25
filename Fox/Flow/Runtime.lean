import Fox.Flow.Zone.Projection

/- Persistent runtime state. One successful batch changes one case.
   Resource totals therefore need two local counts per resource. Only
   the selected case can have pending work after the step. -/
namespace Fox.Flow.Host
open Zone Zone.Independent Zone.Cutoff

structure Counter where
  members : List Endpoint
  limit : Nat
  used : Nat

def totalUsage (p : Population) (members : List Endpoint) :=
  ((List.range p.size).map (usage p members)).sum

def counts (m : Model) (p : Population) : List Counter :=
  m.capacities.map fun (_,limit,members) => ⟨members,limit,totalUsage p members⟩

private def adjust (old next : Case) (cs : List Counter) := cs.map fun c =>
  {c with used := c.used - load c.members old + load c.members next}

private def fits (cs : List Counter) := cs.all fun c => c.used ≤ c.limit

variable {m : Model} {p : Population} {n i : Nat} {a : Attempt}

theorem total_set (hi : i < p.size) (t : Case) (members : List Endpoint) :
    totalUsage (p.set! i t) members =
    totalUsage p members - load members p[i]! + load members t := by
  have mem := List.mem_range.mpr hi
  have other : ((List.range p.size).erase i).map (usage (p.set! i t) members) =
      ((List.range p.size).erase i).map (usage p members) := by
    refine List.map_congr_left ?_
    intro j hj
    obtain ⟨ne,inRange⟩ := List.nodup_range.mem_erase_iff.mp hj
    rw [usage,set_get _ (List.mem_range.mp inRange),if_neg (Ne.symm ne)]
    rfl
  unfold totalUsage
  rw [show (p.set! i t).size = p.size by simp,split_sum _ mem,split_sum (usage p members) mem,
    other,usage,usage,set_get _ hi,if_pos rfl]
  omega

private theorem adjust_eq (m : Model) (hi : i < p.size) (t : Case) :
    adjust p[i]! t (counts m p) = counts m (p.set! i t) := by
  simp only [counts,adjust,List.map_map,Function.comp_def,total_set hi]

private theorem fits_eq (m : Model) (p : Population) : fits (counts m p) = allowed m p := by
  apply Bool.eq_iff_iff.mpr
  rw [allowed_iff]
  simp [fits,counts,totalUsage]

private def pending (m : Model) (i : Nat) (t : Case) :=
  if (firstDue m t).isSome then some i else none

private theorem pending_eq (hp : Reachable m n p) (ok : Permitted m p a) (t : Case) :
    pending m a.index t = lock m (p.set! a.index t) := by
  obtain ⟨i,c,e⟩ := a
  obtain ⟨hi,active⟩ := access ok
  have clear := (gate hi (one_due hp)).mp active
  have other (j : Nat) (hj : j < p.size) (ne : j ≠ i) :
      firstDue m (p.set! i t)[j]! = none := by
    rw [set_get _ hj,if_neg (Ne.symm ne)]
    exact clear _ hj ne
  dsimp only [pending]
  symm
  split
  · rename_i due
    exact (locked ..).mpr ⟨by simpa using hi,by rw [set_get _ hi,if_pos rfl]; simpa [Option.isSome_iff_ne_none] using due,
      fun j hj => other j (by omega) (by omega)⟩
  · rename_i none
    apply (unlocked ..).mpr
    intro j hj
    by_cases h : j = i
    · subst j; rw [set_get _ hi,if_pos rfl]; simpa using none
    exact other _ (by simpa using hj) h

structure Runtime (m : Model) where
  population : Population
  counters : List Counter
  nextDue : Option Nat
  reached : ∃ n, Reachable m n population
  totals : counters = counts m population
  priority : nextDue = lock m population

namespace Runtime

def start (m : Model) (n : Nat) : Runtime m where
  population := initial m n
  counters := m.capacities.map fun (_,limit,members) => ⟨members,limit,n * load members (fresh m)⟩
  nextDue := none
  reached := ⟨n,.initial⟩
  totals := by
    unfold counts
    apply List.map_congr_left
    rintro ⟨name,limit,members⟩ _
    dsimp only
    have eq : (List.range (initial m n).size).map (usage (initial m n) members) =
        List.replicate n (load members (fresh m)) := by
      apply List.ext_getElem
      · simp [initial]
      intro j hj _
      rw [List.getElem_map,List.getElem_range,List.getElem_replicate,usage,
        initial_get m (by simpa [initial] using hj)]
    rw [totalUsage,eq,List.sum_replicate_nat]
  priority := by
    symm
    apply (unlocked ..).mpr
    intro i hi
    rw [initial_get m (by simpa [initial] using hi),fresh_ready]

def availableAt (s : Runtime m) (i dt : Nat) :=
  candidates m s.population s.nextDue i dt

theorem availableAt_eq (s : Runtime m) (i dt : Nat) :
    s.availableAt i dt = Host.availableAt m s.population i dt := by
  rw [availableAt,s.priority]; rfl

private structure Update where
  batch : Batch
  counters : List Counter
  nextDue : Option Nat

private def describe (m : Model) (b : Batch) : Update :=
  ⟨b,counts m b.population,lock m b.population⟩

private def run (s : Runtime m) (a : Attempt) : Check (Option Update) :=
  let old := s.population[a.index]?.getD []
  if a ∈ s.availableAt a.index (elapsed m old a.sampled) then
    match proposal m a.sampled a.input with
    | .error msg => .error msg
    | .ok none => .ok none
    | .ok (some b) =>
      let t := result m a.sampled b
      let cs := adjust old t s.counters
      if fits cs then
        if dense m && !onTime m a.sampled b.watch then .error "delivery to overdue participant"
        else .ok (some ⟨{b with population := s.population.set! a.index t},cs,pending m a.index t⟩)
      else if a.input.2.tag == "after" then .error "capacity blocks expiry" else .ok none
  else .error "Input not permitted in this population"

private theorem run_eq (s : Runtime m) (a : Attempt) :
    s.run a = (Host.dispatch m s.population a).map (Option.map (describe m)) := by
  simp only [run,availableAt_eq,Host.dispatch,selected]
  split
  · rename_i h
    obtain ⟨n,hp⟩ := s.reached
    have ok : Permitted m s.population a := selected_iff.mp h
    obtain ⟨i,c,e⟩ := a
    have hi := (access ok).1
    dsimp only
    rw [batch_rule ok]
    cases dec : proposal m c e with
    | error => rfl
    | ok r =>
      cases r with
      | none => rfl
      | some b =>
        dsimp only
        rw [Array.getElem?_eq_getElem hi,Option.getD_some,← getElem!_pos s.population i hi,
          s.totals,adjust_eq m hi,fits_eq]
        have eq := pending_eq hp ok (result m c b)
        dsimp only at eq ⊢
        rw [eq]
        split <;> split <;> rfl
  rfl

structure Commit (m : Model) where
  state : Runtime m
  work : List Delivery
  reset : List String
  watch : List String

def Commit.batch (x : Commit m) : Batch :=
  ⟨x.state.population,x.work,x.reset,x.watch⟩

private theorem correct {s : Runtime m} {u : Update} (h : s.run a = .ok (some u)) :
    Host.dispatch m s.population a = .ok (some u.batch) ∧ u = describe m u.batch := by
  rw [run_eq] at h
  cases eq : Host.dispatch m s.population a with
  | error => rw [eq] at h; contradiction
  | ok r =>
    rw [eq] at h
    cases r with
    | none => cases h
    | some b => cases h; exact ⟨rfl,rfl⟩

def dispatch (s : Runtime m) (a : Attempt) : Check (Option (Commit m)) :=
  match h : s.run a with
  | .error msg => .error msg
  | .ok none => .ok none
  | .ok (some u) =>
    have ok := correct h
    let next : Runtime m := {
      population := u.batch.population
      counters := u.counters
      nextDue := u.nextDue
      reached := s.reached.elim fun n hp => ⟨n,hp.next (dispatch_step ok.1)⟩
      totals := congrArg Update.counters ok.2
      priority := congrArg Update.nextDue ok.2 }
    .ok (some ⟨next,u.batch.work,u.batch.reset,u.batch.watch⟩)

-- Includes refused inputs, work in order, and all error messages.
theorem dispatch_eq (s : Runtime m) (a : Attempt) :
    (s.dispatch a).map (Option.map Commit.batch) = Host.dispatch m s.population a := by
  have eq := run_eq s a
  unfold dispatch
  split
  · rename_i h; rw [h] at eq
    cases d : Host.dispatch m s.population a <;> rw [d] at eq <;> cases eq <;> rfl
  · rename_i h; rw [h] at eq
    cases d : Host.dispatch m s.population a with
    | error => rw [d] at eq; contradiction
    | ok r => rw [d] at eq; cases r <;> cases eq; rfl
  · rename_i h; exact (correct h).1.symm

theorem dispatch_step {s : Runtime m} {b : Commit m} (ok : s.dispatch a = .ok (some b)) :
    Step m s.population b.state.population := by
  have eq := s.dispatch_eq a
  rw [ok] at eq
  exact Host.dispatch_step (b := b.batch) eq.symm

end Runtime
end Fox.Flow.Host
