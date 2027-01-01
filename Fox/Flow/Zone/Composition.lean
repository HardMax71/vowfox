import Fox.Flow.Zone.Rectangle

namespace Fox.Flow.Zone.Independent

variable {n : Nat} {m : Model} {cs : Array Control} {p : Population}

def full (s : System) (n : Nat) : Family n := [tabulate fun _ => s.full]

def available (s : System) : Sets :=
  s.cs.map fun r => [[(0,ready r.active[0]!)]]

def prior (s : System) (x : Rect n) (i : Fin n) : Rect n :=
  let k := s.model.roles.length
  let clear := available s
  tabulate fun j =>
    if i = j then predecessors k s.cs s.full (x i)
    else intersection k (x j) clear

def pre (s : System) (xs : Family n) : Family n :=
  prune s.model.roles.length <| xs.flatMap fun x =>
    (List.finRange n).flatMap fun i => singleton (prior s x i)

theorem available_iff (h : valid m cs 1) {c : Case} (hp : Host.Reachable m 1 #[c]) :
    (system m cs).Mem (available (system m cs)) #[c] ↔ firstDue m c = none := by
  obtain ⟨r,hi,same,hr⟩ := row h (reached h hp)
  have active := (row_parts hr).1
  rw [same] at active
  have ts : r.active[0]! = timers m (strip c) := by
    rw [active,active_get m #[c] 0 (by simp)]
    simp
  change Member ((cs.map _)[locate cs (flat #[c])]?.getD []) _ ↔ _
  simp [Array.getElem?_map,hi,ts,System.ages,ready_now]

theorem full_iff (h : valid m cs 1) (f : Factors m n p) :
    Mem (system m cs) (full (system m cs) n) p := by
  refine ⟨_,List.mem_singleton_self _,fun i => ?_⟩
  rw [column]
  apply full_mem h (f.each _ ?_)
  rw [f.size]
  exact i.isLt

theorem prior_iff (sep : Local m) (h : valid m cs 1) (f : Factors m n p)
    (x : Rect n) (i : Fin n) :
    Accept (system m cs) (prior (system m cs) x i) p ↔
      Access m p i.val ∧ ∃ t, Host.Step m #[p[i.val]!] #[t] ∧
        Accept (system m cs) x (p.set! i.val t) := by
  let s := system m cs
  have lt (j : Fin n) : j.val < p.size := f.size.symm ▸ j.isLt
  have others (j : Fin n) (hne : i ≠ j) :
      s.Mem (prior s x i j) #[p[j.val]!] ↔ s.Mem (x j) #[p[j.val]!] ∧
        firstDue m p[j.val]! = none := by
    rw [prior,column,ite_eq_right hne,System.intersection_iff,available_iff h (f.each _ (lt j))]
  have chosen : s.Mem (prior s x i i) #[p[i.val]!] ↔
      ∃ q, Host.Step m #[p[i.val]!] q ∧ s.Mem (x i) q := by
    rw [prior,column,ite_eq_left rfl]
    exact pred_exact h (f.each _ (lt i)) _
  rw [gate (lt i) f.exclusive]
  constructor
  · intro hx
    obtain ⟨q,step,mem⟩ := chosen.mp (hx i)
    obtain ⟨t,rfl⟩ := single sep step
    refine ⟨?_,t,step,?_⟩
    · intro j hj ne
      let k : Fin n := ⟨j,by rwa [← f.size]⟩
      exact ((others k (fun eq => ne (congrArg Fin.val eq.symm))).mp (hx k)).2
    · intro j
      rw [set_get _ (lt j)]
      split
      · rename_i eq
        rwa [← Fin.ext eq]
      · rename_i ne
        exact ((others j (fun eq => ne (congrArg Fin.val eq))).mp (hx j)).1
  · rintro ⟨clear,t,step,hx⟩ j
    specialize hx j
    rw [set_get _ (lt j)] at hx
    by_cases eq : i = j
    · subst j
      rw [ite_eq_left rfl] at hx
      exact chosen.mpr ⟨_,step,hx⟩
    have ne : i.val ≠ j.val := fun e => eq (Fin.ext e)
    rw [ite_eq_right ne] at hx
    exact (others j eq).mpr ⟨hx,clear j.val (lt j) (Ne.symm ne)⟩

theorem pre_iff (sep : Local m) (h : valid m cs 1) (hp : Host.Reachable m n p)
    (xs : Family n) :
    Mem (system m cs) (pre (system m cs) xs) p ↔
      ∃ q, Host.Step m p q ∧ Mem (system m cs) xs q := by
  have f := factors sep hp
  simp only [pre,prune_iff,mem_flatMap,singleton_iff,List.mem_finRange,true_and,prior_iff sep h f]
  constructor
  · rintro ⟨x,mem,i,access,t,step,hx⟩
    exact ⟨_,(steps sep).mpr ⟨i.val,by rw [f.size]; exact i.isLt,access,t,step,rfl⟩,x,mem,hx⟩
  · rintro ⟨q,e,x,mem,hx⟩
    obtain ⟨i,hi,access,t,step,rfl⟩ := (steps sep).mp e
    exact ⟨x,mem,⟨i,by rwa [← f.size]⟩,access,t,step,hx⟩

def neg (s : System) (xs : Family n) := minus s.model.roles.length (full s n) xs

-- With a free scheduler every case must be stuck. With a backlog it
-- suffices that the sole overdue case is stuck. This avoids taking the
-- complement of a union of one predecessor rectangle per case.
def stuck (s : System) (n : Nat) : Family n :=
  let blocked := diff s.model.roles.length s.stuck (available s)
  singleton (tabulate fun _ => s.stuck) ++ (List.finRange n).flatMap fun i =>
    singleton (tabulate fun j => if i = j then blocked else s.full)

def someStep (s : System) (halt xs : Family n) : Family n :=
  let k := s.model.roles.length
  prune k (pre s xs ++ meet k halt xs)

def step (s : System) (halt : Family n) (all : Bool) (xs : Family n) :=
  if all then neg s (someStep s halt (neg s xs)) else someStep s halt xs

theorem neg_iff (h : valid m cs 1) (f : Factors m n p) (xs : Family n) :
    Mem (system m cs) (neg (system m cs) xs) p ↔ ¬Mem (system m cs) xs p := by
  rw [neg,minus_iff,and_iff_right (full_iff h f)]

theorem stuck_iff (sep : Local m) (h : valid m cs 1) (hp : Host.Reachable m n p) :
    Mem (system m cs) (stuck (system m cs) n) p ↔ Host.Stuck m p := by
  let s := system m cs
  have f := factors sep hp
  have lt (i : Fin n) : i.val < p.size := by rw [f.size]; exact i.isLt
  have blocked (i : Fin n) : s.Mem s.stuck #[p[i.val]!] ↔ Host.Stuck m #[p[i.val]!] :=
    stuck_exact h (f.each _ (lt i))
  have noStep (halt : Host.Stuck m p) (i : Fin n) (access : Access m p i.val) :
      s.Mem s.stuck #[p[i.val]!] := by
    apply (blocked i).mpr
    rintro ⟨q,e⟩
    obtain ⟨t,rfl⟩ := single sep e
    exact halt ⟨_,(steps sep).mpr ⟨_,lt i,access,t,e,rfl⟩⟩
  simp only [stuck,mem_append,singleton_iff,mem_flatMap,List.mem_finRange,true_and,Accept,column]
  constructor
  · rintro halt ⟨q,e⟩
    obtain ⟨i,hi,access,t,localStep,rfl⟩ := (steps sep).mp e
    let j : Fin n := ⟨i,by rwa [← f.size]⟩
    rcases halt with all | ⟨k,owner⟩
    · exact (blocked j).mp (all j) ⟨_,localStep⟩
    specialize owner k
    rw [ite_eq_left rfl,System.diff_iff,available_iff h (f.each _ (lt k))] at owner
    by_cases eq : k.val = i
    · rw [← eq] at localStep
      exact (blocked k).mp owner.1 ⟨_,localStep⟩
    exact owner.2 ((gate hi f.exclusive).mp access _ (lt k) eq)
  · intro halt
    cases lock : Host.lock m p with
    | none => exact .inl fun i => noStep halt i (.inl lock)
    | some j =>
      have facts := (locked ..).mp lock
      let i : Fin n := ⟨j,by rw [← f.size]; exact facts.1⟩
      refine .inr ⟨i,fun k => ?_⟩
      split
      · subst k
        rw [System.diff_iff,available_iff h (f.each _ (lt i))]
        exact ⟨noStep halt i (.inr lock),facts.2.1⟩
      · exact full_mem h (f.each _ (lt k))

theorem some_iff (sep : Local m) (h : valid m cs 1) (hp : Host.Reachable m n p)
    (xs : Family n) :
    Mem (system m cs) (someStep (system m cs) (stuck (system m cs) n) xs) p ↔
      ∃ q, Host.Move m p q ∧ Mem (system m cs) xs q := by
  rw [someStep,prune_iff,mem_append,pre_iff sep h hp,meet_iff,stuck_iff sep h hp]
  constructor
  · rintro (⟨q,e,mem⟩|⟨halt,mem⟩)
    · exact ⟨q,.inl e,mem⟩
    · exact ⟨p,.inr ⟨halt,rfl⟩,mem⟩
  · rintro ⟨q,e|⟨halt,rfl⟩,mem⟩
    · exact .inl ⟨q,e,mem⟩
    · exact .inr ⟨halt,mem⟩

def focus (s : System) (n i : Nat) (a : Observation) : Family n :=
  if i < n then
    let selected := s.solver.atom a
    singleton (tabulate fun j => if i = j.val then selected else s.full)
  else if reads s.model #[[]] false a then full s n else []

def finished (s : System) (n : Nat) : Family n :=
  let done := s.solver.atom (.finished none)
  singleton (tabulate fun _ => done)

def atom (s : System) (halt : Thunk (Family n)) : Observation → Family n
  | .finished none => finished s n
  | .finished (some k) => focus s n (k-1) (.finished none)
  | .state k role tag => focus s n (k-1) (.state 1 role tag)
  | .deadlock => minus s.model.roles.length halt.get (finished s n)

theorem finished_iff (h : valid m cs 1) (f : Factors m n p) :
    Mem (system m cs) (finished (system m cs) n) p ↔ p.all m.finished := by
  rw [finished,singleton_iff,Accept,Array.all_eq_true]
  simp only [column]
  have atCase (i : Fin n) (hi : i.val < p.size) :
      (system m cs).Mem ((system m cs).solver.atom (.finished none)) #[p[i.val]!] ↔
        m.finished p[i.val] := by
    rw [atom_exact h (f.each _ hi)]
    simp [Host.Atom,reads,hi]
  constructor
  · intro done i hi
    let j : Fin n := ⟨i,by rwa [← f.size]⟩
    exact (atCase j hi).mp (done j)
  · intro done i
    have hi : i.val < p.size := by rw [f.size]; exact i.isLt
    exact (atCase i hi).mpr (done _ hi)

theorem focus_iff (h : valid m cs 1) (f : Factors m n p) (i : Nat) (a : Observation)
    (localRead : ∀ c, Host.Atom m #[c] a ↔ reads m #[c] false a) :
    Mem (system m cs) (focus (system m cs) n i a) p ↔ reads m #[p[i]!] false a := by
  unfold focus
  split
  · rename_i hi
    dsimp only
    rw [singleton_iff]
    have lt : i < p.size := by rwa [f.size]
    rw [← localRead,← atom_exact h (f.each i lt)]
    constructor
    · intro hx
      specialize hx ⟨i,hi⟩
      rw [column] at hx
      simpa using hx
    · intro mem j
      rw [column]
      split
      · subst i; exact mem
      · exact full_mem h (f.each _ (by rw [f.size]; exact j.isLt))
  · rename_i hi
    rw [getElem!_neg p i (by rwa [f.size])]
    change Mem _ (if reads m #[[]] false a then _ else _) _ ↔ reads m #[[]] false a
    split <;> simp_all [full_iff h f]

theorem atom_iff (sep : Local m) (h : valid m cs 1) (hp : Host.Reachable m n p) (a : Observation) :
    Mem (system m cs) (atom (system m cs) (Thunk.mk fun _ => stuck (system m cs) n) a) p ↔ Host.Atom m p a := by
  have f := factors sep hp
  cases a with
  | finished idx =>
    cases idx with
    | none => exact finished_iff h f
    | some k =>
      rw [atom,focus_iff h f _ _ (by intro; rfl)]
      simp [Host.Atom,reads]
  | state k role tag =>
    rw [atom,focus_iff h f _ _ (by intro; rfl)]
    simp [Host.Atom,reads]
  | deadlock =>
    rw [atom,minus_iff,Thunk.get,stuck_iff sep h hp,finished_iff h f]
    rfl

def solver (s : System) (n : Nat) : Solver (Family n) :=
  let k := s.model.roles.length
  let halt := Thunk.mk fun _ => stuck s n
  { full := full s n
    atom := atom s halt
    neg := neg s
    meet := meet k
    join := fun x y => prune k (x ++ y)
    step := fun b xs => step s halt.get b xs
    subset := fun x y => (minus k x y).isEmpty
    fits := fun xs => xs.length ≤ 4096 }

theorem sound (sep : Local m) (h : valid m cs 1) :
    (solver (system m cs) n).Sound m n (Mem (system m cs)) where
  full := fun _ hp => full_iff h (factors sep hp)
  atom := fun _ hp a => atom_iff sep h hp a
  neg := fun _ hp x => neg_iff h (factors sep hp) x
  meet := fun _ _ x y => meet_iff _ x y
  join := by
    intro p hp x y
    simp only [solver,prune_iff,mem_append]
  subset := by
    intro x y le p _ mem
    have empty : minus m.roles.length x y = [] := List.isEmpty_iff.mp le
    apply Classical.byContradiction
    intro no
    have bad := (minus_iff m.roles.length x y).mpr ⟨mem,no⟩
    rw [empty] at bad
    exact mem_nil bad
  step := by
    intro p hp all x
    cases all
    · exact some_iff sep h hp x
    simp only [solver,Thunk.get,step,↓reduceIte,Solver.Next,neg_iff h (factors sep hp),some_iff sep h hp]
    constructor
    · intro no q e
      have hq : Host.Reachable m n q := by
        rcases e with step | ⟨_,rfl⟩
        · exact hp.next step
        · exact hp
      exact Classical.byContradiction fun bad =>
        no ⟨q,e,(neg_iff h (factors sep hq) x).mpr bad⟩
    · rintro all ⟨q,e,mem⟩
      exact ((minus_iff ..).mp mem).2 (all q e)

def general (s : System) (n : Nat) (a : Assertion) : Option Bool := do
  let x ← (solver s n).eval 64 a
  return contains s x (initial s.model n)

theorem general_sound (sep : Local m) (h : valid m cs 1) (a : Assertion)
    (ok : general (system m cs) n a = some true) :
    Host.Holds m a (initial m n) := by
  unfold general at ok
  cases eq : (solver (system m cs) n).eval 64 a with
  | none => simp [eq] at ok
  | some x =>
    apply ((sound sep h).eval_correct a eq _ .initial).mp
    apply (contains_iff x).mp
    simp [eq] at ok
    exact ok

end Fox.Flow.Zone.Independent
