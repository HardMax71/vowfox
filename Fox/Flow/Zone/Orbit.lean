import Fox.Flow.Zone.Symmetry
import Fox.Flow.Zone.Search

/- A row represents every allowed renaming, including orderings of equal
   records with different ages. No unique ordering of the ages is needed. -/
namespace Fox.Flow.Zone.Orbit

variable {m : Model} {cs : Array Control} {n : Nat} {pins : List Nat} {p q r : Population}
  {x : Sets} {P : Solver.Predicate}

structure Related (m : Model) (cs : Array Control) (n : Nat) (pins : List Nat)
    (p q : Population) : Prop where
  reached : Host.Reachable m n p
  row : known cs (flat q)
  named : ∃ f, Renaming pins p q f

def Represents (m : Model) (cs : Array Control) (n : Nat) (pins : List Nat)
    (x : Sets) (P : Solver.Predicate) :=
  ∀ p q, Related m cs n pins p q → ((system m cs n).Mem x q ↔ P p)

theorem initial_rel (h : valid m cs n (some pins)) :
    Related m cs n pins (initial m n) (initial m n) :=
  ⟨.initial,(valid_parts h).2.1,_,Renaming.identity ..⟩

theorem next_row (h : valid m cs n (some pins)) (hc : known cs (flat q)) (step : Host.Step m q r) :
    known cs (flat (sorted pins r)) := by
  rw [flat_sorted]
  exact destination h hc step

theorem forward (h : valid m cs n (some pins)) (a : Related m cs n pins p q)
    (step : Host.Step m p r) :
    ∃ t, Host.Step m q t ∧ Related m cs n pins r (sorted pins t) := by
  obtain ⟨_,perm⟩ := a.named
  have wide := (valid_parts h).1
  obtain ⟨t,move,ren⟩ := perm.forward wide (Independent.exclusive wide a.reached) step
  exact ⟨t,move,a.reached.next step,next_row h a.row move,_,ren.comp (sorting pins t)⟩

theorem backward (h : valid m cs n (some pins)) (a : Related m cs n pins p q)
    (step : Host.Step m q r) :
    ∃ t, Host.Step m p t ∧ Related m cs n pins t (sorted pins r) := by
  obtain ⟨_,perm⟩ := a.named
  have wide := (valid_parts h).1
  obtain ⟨t,move,ren⟩ := perm.backward wide (Independent.exclusive wide a.reached) step
  exact ⟨t,move,a.reached.next move,next_row h a.row step,_,ren.comp (sorting pins r)⟩

theorem represented (h : valid m cs n (some pins)) (hp : Host.Reachable m n p) :
    ∃ q, Related m cs n pins p q := by
  induction hp with
  | initial => exact ⟨_,initial_rel h⟩
  | next _ step ih =>
    obtain ⟨_,a⟩ := ih
    obtain ⟨_,_,rel⟩ := forward h a step
    exact ⟨_,rel⟩

theorem pred (h : valid m cs n (some pins)) (hc : known cs (flat q)) (x : Sets) :
    (system m cs n).Mem (predecessors m.roles.length cs (system m cs n).full x) q ↔
      ∃ t, Host.Step m q t ∧ (system m cs n).Mem x (sorted pins t) := by
  rw [pred_at h hc]
  simp only [aligned,System.Mem,System.index,flat_sorted,ages_sorted,system]

theorem stuck (h : valid m cs n (some pins)) (hc : known cs (flat q)) :
    (system m cs n).Mem (system m cs n).stuck q ↔ Host.Stuck m q := by
  let s := system m cs n
  change s.Mem (diff _ s.full (predecessors _ cs s.full s.full)) q ↔ _
  rw [System.diff_iff,and_iff_right (domain_at h hc),pred h hc]
  exact ⟨fun no ⟨_,e⟩ => no ⟨_,e,domain_at h (next_row h hc e)⟩,fun halt ⟨_,e,_⟩ => halt ⟨_,e⟩⟩

theorem complement (h : valid m cs n (some pins)) (hx : Represents m cs n pins x P) :
    Represents m cs n pins ((system m cs n).neg x) (fun p => ¬P p) := by
  intro p q a
  rw [System.neg,System.diff_iff,and_iff_right (domain_at h a.row),hx p q a]

theorem some_step (h : valid m cs n (some pins)) (hx : Represents m cs n pins x P) :
    Represents m cs n pins ((system m cs n).step false x) (fun p => ∃ r, Host.Move m p r ∧ P r) := by
  intro p q a
  have wide := (valid_parts h).1
  obtain ⟨_,perm⟩ := a.named
  simp only [System.step,Bool.false_eq_true,if_false,System.union_iff,System.intersection_iff,
    stuck h a.row,perm.stuck wide (Independent.exclusive wide a.reached),hx p q a]
  refine (or_congr (pred h a.row x) Iff.rfl).trans ?_
  constructor
  · rintro (⟨t,move,mem⟩ | ⟨halt,mem⟩)
    · obtain ⟨r,e,b⟩ := backward h a move
      exact ⟨r,.inl e,(hx _ _ b).mp mem⟩
    · exact ⟨_,.inr ⟨halt,rfl⟩,mem⟩
  · rintro ⟨r,e|⟨halt,rfl⟩,mem⟩
    · obtain ⟨t,move,b⟩ := forward h a e
      exact .inl ⟨t,move,(hx _ _ b).mpr mem⟩
    · exact .inr ⟨halt,mem⟩

theorem logic (h : valid m cs n (some pins)) :
    (system m cs n).solver.Logic m n (Represents m cs n pins) where
  congr := fun ha eq p q a => (ha p q a).trans (eq p a.reached)
  full := fun _ _ a => iff_true_intro (domain_at h a.row)
  neg := complement h
  meet := fun ha hb p q a => (System.intersection_iff ..).trans (and_congr (ha p q a) (hb p q a))
  join := fun ha hb p q a => (System.union_iff ..).trans (or_congr (ha p q a) (hb p q a))
  step := by
    intro b x P hx
    cases b
    · exact some_step h hx
    · have equiv := complement h (some_step h (complement h hx))
      intro p q a
      exact (equiv p q a).trans (by simp [Solver.Next])
  subset := by
    intro x y P Q hx hy sub p hp hit
    obtain ⟨q,a⟩ := represented h hp
    apply (hy p q a).mp
    apply Classical.byContradiction
    intro no
    exact System.empty_of_all (s := system m cs n) sub q
      ((System.diff_iff ..).mpr ⟨(hx p q a).mpr hit,no⟩)

theorem check_iff (h : valid m cs n (some pins)) {a : Assertion} {b : Bool}
    (keep : ∀ o ∈ Solver.observations a, ∀ i ∈ references o, i ∈ pins)
    (ok : Zone.evaluate (system m cs n) a = some b) :
    b ↔ Host.Holds m a (initial m n) := by
  refine evaluate_iff (s := system m cs n) (logic h) ?_ a ?_ ok
  · intro x P hx
    exact (System.contains_iff ..).trans (hx _ _ (initial_rel h))
  intro o ho p q r
  obtain ⟨_,perm⟩ := r.named
  have wide := (valid_parts h).1
  exact (atom_at h r.row (stuck h r.row) o).trans (perm.atom wide (Independent.exclusive wide r.reached) (keep o ho))

theorem total (h : valid m cs n (some pins)) (safe : (system m cs n).safe = some true)
    (hp : Host.Reachable m n p) : Host.Total m p := by
  let s := system m cs n
  have errors : Represents m cs n pins s.errors (Failure m) := by
    intro p q r
    obtain ⟨_,perm⟩ := r.named
    have wide := (valid_parts h).1
    exact (error_at h r.row).trans (perm.fault wide (Independent.exclusive wide r.reached))
  suffices ¬ Failure m p by
    intro a ha
    cases eq : batch m p a.index a.sampled a.input with
    | ok r => exact ⟨r,rfl⟩
    | error msg => exact (this ⟨a,ha,msg,eq⟩).elim
  intro bad
  change s.excludes s.errors = some true at safe
  unfold System.excludes at safe
  dsimp only at safe
  split at safe
  · rename_i empty
    obtain ⟨q,a⟩ := represented h hp
    exact System.empty_of_all (s := s) empty q ((errors p q a).mpr bad)
  · cases eq : s.solver.iterate false s.full s.errors 64 with
    | none => simp [eq] at safe
    | some out =>
      simp [eq] at safe
      have actual := (logic h).until_correct (logic h).full errors eq _ _ (initial_rel h)
      have reached := Independent.until_iff.mpr (show Independent.Possible m n (Failure m) from ⟨p,hp,bad⟩)
      exact Bool.eq_false_iff.mp safe ((s.contains_iff ..).mpr (actual.mpr reached))

end Fox.Flow.Zone.Orbit
