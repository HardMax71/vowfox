import Std

/- A small-model argument for comparing two deterministic decision systems.
   Every input has a tag E and one opaque key. The only fresh value on a
   step is the one in that input. Use a joint state S, including any monitor.
   The observable answer comparison can include key-valued output fields. -/
namespace History

def swap (a b x : Nat) : Nat := if x = a then b else if x = b then a else x

structure Product (E S : Type) (k : Nat) where
  literals : List Nat
  live : S → List Nat
  size : ∀ s, (live s).length ≤ k
  agrees : S → E → Nat → Prop
  step : S → E → Nat → S
  copy : ∀ s e x y, y ∈ live (step s e x) → y ∈ live s ∨ y ∈ literals ∨ y = x
  rename : Nat → Nat → S → S
  fixes : ∀ a b s, a ∉ literals → b ∉ literals → a ∉ live s → b ∉ live s →
    rename a b s = s
  output : ∀ a b, a ∉ literals → b ∉ literals → ∀ s e x,
    agrees (rename a b s) e (swap a b x) ↔ agrees s e x
  update : ∀ a b, a ∉ literals → b ∉ literals → ∀ s e x,
    step (rename a b s) e (swap a b x) = rename a b (step s e x)

variable {E S : Type} {k : Nat} (p : Product E S k)

/-- All words up to the indicated depth use keys in the given domain. -/
def Safe (domain : Nat → Prop) : Nat → S → Prop
  | 0, _ => True
  | n+1, s => ∀ e x, domain x → p.agrees s e x ∧ Safe domain n (p.step s e x)

theorem pullback {a b : Nat} (left : a ∉ p.literals) (right : b ∉ p.literals)
    (n : Nat) (s : S) :
    Safe p (fun _ => True) n (p.rename a b s) → Safe p (fun _ => True) n s := by
  induction n generalizing s with
  | zero => intro; trivial
  | succ n ih =>
    intro safe e x _
    obtain ⟨answers,rest⟩ := safe e (swap a b x) trivial
    rw [p.update _ _ left right] at rest
    exact ⟨(p.output _ _ left right s e x).mp answers, ih _ rest⟩

private theorem spare (xs ys : List Nat) (uniq : xs.Nodup) (lt : ys.length < xs.length) :
    ∃ a, a ∈ xs ∧ a ∉ ys := by
  apply Classical.byContradiction
  intro none
  exact Nat.not_le_of_lt lt (uniq.length_le_of_subset fun a mem =>
    Classical.byContradiction fun absent => none ⟨a,mem,absent⟩)

def palette (pool : List Nat) (x : Nat) := x ∈ p.literals ∨ x ∈ pool

/-- Only one spare name beyond the joint bound is needed. Neither the length
    of the word nor the number of forgotten keys appears in the bound. -/
theorem cutoff (pool : List Nat) (uniq : pool.Nodup) (room : k < pool.length)
    (fresh : ∀ a ∈ pool, a ∉ p.literals) (n : Nat) (s : S)
    (fits : ∀ a ∈ p.live s, palette p pool a) :
    Safe p (palette p pool) n s ↔ Safe p (fun _ => True) n s := by
  induction n generalizing s with
  | zero => exact Iff.rfl
  | succ n ih =>
    have inside (e : E) (x : Nat) (hx : palette p pool x) :
        ∀ a ∈ p.live (p.step s e x), palette p pool a := by
      intro a mem
      rcases p.copy s e x a mem with old | lit | rfl
      · exact fits _ old
      · exact .inl lit
      · exact hx
    constructor
    · intro small e x _
      have good (z : Nat) (hz : palette p pool z) :
          p.agrees s e z ∧ Safe p (fun _ => True) n (p.step s e z) := by
        obtain ⟨answer,rest⟩ := small e z hz
        exact ⟨answer,(ih _ (inside e z hz)).mp rest⟩
      by_cases hx : palette p pool x
      · exact good x hx
      obtain ⟨b,hb,unused⟩ := spare pool (p.live s) uniq (Nat.lt_of_le_of_lt (p.size s) room)
      have left : x ∉ p.literals := fun lit => hx (.inl lit)
      have right := fresh b hb
      have fixed := p.fixes x b s left right (fun mem => hx (fits x mem)) unused
      have swapped : swap x b x = b := by simp [swap]
      obtain ⟨answer,rest⟩ := good b (.inr hb)
      refine ⟨(p.output x b left right s e x).mp ?_, pullback p left right _ _ ?_⟩
      · rwa [fixed,swapped]
      · rwa [← p.update _ _ left right,fixed,swapped]
    · intro large e x hx
      obtain ⟨answer,rest⟩ := large e x trivial
      exact ⟨answer,(ih _ (inside e x hx)).mpr rest⟩

#print axioms cutoff

/- A duplicate is refused and does not change the saved record.
   Lists of attempts or commits are stored newest first. -/
abbrev Policy := List Nat → Nat → Bool

def recent (w : Nat) : Policy := fun h x => decide (x ∈ h.take w)
def ever : Policy := fun h x => decide (x ∈ h)

def commits (f : Policy) : List Nat → List Nat
  | [] => []
  | x :: xs =>
    let h := commits f xs
    if f h x then h else x :: h

/-- The non-key state is unrestricted. A one-key probe must treat all values
    outside the constants and the current support identically. -/
structure Recorder (S : Type) (k : Nat) where
  start : S
  literals : List Nat
  live : S → List Nat
  size : ∀ s, (live s).length ≤ k
  duplicate : S → Nat → Bool
  save : S → Nat → S
  blind : ∀ s x y, x ∉ literals → y ∉ literals → x ∉ live s → y ∉ live s →
    duplicate s x = duplicate s y

def stored (m : Recorder S k) : List Nat → S
  | [] => m.start
  | x :: xs =>
    let s := stored m xs
    if m.duplicate s x then s else m.save s x

def Correct (m : Recorder S k) (f : Policy) :=
  ∀ xs x, m.duplicate (stored m xs) x = f (commits f xs) x

def Fits (f : Policy) (k : Nat) := ∃ S : Type, ∃ m : Recorder S k, Correct m f

def window (w : Nat) : Recorder {xs : List Nat // xs.length ≤ w} w where
  start := ⟨[], Nat.zero_le _⟩
  literals := []
  live := Subtype.val
  size := Subtype.property
  duplicate xs x := decide (x ∈ xs.val)
  save xs x := ⟨(x :: xs.val).take w,List.length_take_le _ _⟩
  blind := by intro s x y _ _ hx hy; simp [hx,hy]

private theorem retain (w x : Nat) (xs : List Nat) :
    (x :: xs.take w).take w = (x :: xs).take w := by
  cases w with
  | zero => rfl
  | succ n => simp [List.take_succ_cons,List.take_take]

theorem stored_window (w : Nat) (xs : List Nat) :
    (stored (window w) xs).val = (commits (recent w) xs).take w := by
  induction xs with
  | nil => simp [stored,window,commits]
  | cons x xs ih =>
    simp only [stored,commits]
    have eq : (window w).duplicate (stored (window w) xs) x =
        recent w (commits (recent w) xs) x := by
      change decide (x ∈ (stored (window w) xs).val) = _
      rw [ih]
      rfl
    rw [eq]
    split
    · exact ih
    · change (x :: (stored (window w) xs).val).take w = _
      rw [ih,retain]

theorem positive (w : Nat) : Correct (window w) (recent w) := by
  intro xs x
  change decide (x ∈ (stored (window w) xs).val) = _
  rw [stored_window]
  rfl

private theorem below {x : Nat} {xs : List Nat} (mem : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | rest
    · omega
    · have := ih rest; omega

private theorem commits_distinct (f : Policy)
    (clear : ∀ h x, x ∉ h → f h x = false) (xs : List Nat) (uniq : xs.Nodup) :
    commits f xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp uniq
    simp [commits,ih rest,clear xs x fresh]

/-- A policy agreeing with the entire history up to length k+1 already
    defeats every k-register implementation, with arbitrary literal keys. -/
theorem obstruction (f : Policy) (k : Nat)
    (clear : ∀ h x, x ∉ h → f h x = false)
    (full : ∀ h : List Nat, h.length = k+1 → ∀ x ∈ h, f h x = true) :
    ¬ Fits f k := by
  rintro ⟨T,m,ok⟩
  let xs := List.range' (m.literals.sum+1) (k+1)
  have size : xs.length = k+1 := List.length_range'
  have distinct : xs.Nodup := List.nodup_range'
  let s := stored m xs
  obtain ⟨a,old,lost⟩ := spare xs (m.live s) distinct (by have := m.size s; omega)
  have ordinary : a ∉ m.literals := by
    intro hit
    have := below hit
    obtain ⟨i,_,eq⟩ := List.mem_range'.mp old
    omega
  let b := xs.sum + m.literals.sum + (m.live s).sum + 1
  have unseen : b ∉ xs := by intro hit; have := below hit; unfold b at this; omega
  have free : b ∉ m.literals := by intro hit; have := below hit; unfold b at this; omega
  have absent : b ∉ m.live s := by intro hit; have := below hit; unfold b at this; omega
  have eq := m.blind s a b ordinary free lost absent
  unfold s at eq
  rw [ok,ok,commits_distinct f clear xs distinct,full xs size a old,clear xs b unseen] at eq
  contradiction

theorem no_history (k : Nat) : ¬ Fits ever k := by
  apply obstruction
  · intro h x absent; simp [ever,absent]
  · intro h _ x mem; simp [ever,mem]

theorem lower (w k : Nat) (lt : k < w) : ¬ Fits (recent w) k := by
  apply obstruction
  · intro h x absent
    have miss : x ∉ h.take w := fun hit => absent (List.take_subset _ _ hit)
    simp [recent,miss]
  · intro h size x mem
    have bound : h.length ≤ w := by omega
    simp [recent,List.take_of_length_le bound,mem]

#print axioms positive
#print axioms no_history
#print axioms lower


/- Worst-case necessity of the spare key, even with no literals.
   Compare a constant answer with a table that disagrees exactly when the
   request would be the (k+1)-st distinct key. The table stores the first k. -/
namespace Tight

abbrev Memory (k : Nat) := {xs : List Nat // xs.length ≤ k}

def start (k : Nat) : Memory k := ⟨[], Nat.zero_le _⟩

def insert (s : Memory k) (x : Nat) : Memory k :=
  if h : x ∉ s.val ∧ s.val.length < k then
    ⟨x :: s.val, by simp only [List.length_cons]; omega⟩
  else s

def rename (a b : Nat) (s : Memory k) : Memory k :=
  ⟨s.val.map (swap a b), by simpa using s.property⟩

private theorem inv (a b x : Nat) : swap a b (swap a b x) = x := by
  by_cases left : x = a
  · subst x; by_cases eq : a = b <;> simp [swap, eq, Ne.symm]
  by_cases right : x = b
  · subst x; simp [swap,left]
  simp [swap,left,right]

private theorem member (a b : Nat) (s : Memory k) (x : Nat) :
    swap a b x ∈ (rename a b s).val ↔ x ∈ s.val := by
  refine ⟨fun hit => ?_,fun hit => List.mem_map_of_mem hit⟩
  obtain ⟨y,mem,eq⟩ := List.mem_map.mp hit
  have same := congrArg (swap a b) eq
  rw [inv,inv] at same
  rwa [← same]

def compare (k : Nat) : Product Unit (Memory k) k where
  literals := []
  live := Subtype.val
  size := Subtype.property
  agrees s _ x := x ∈ s.val ∨ s.val.length < k
  step s _ x := insert s x
  copy := by
    intro s _ x y mem
    unfold insert at mem
    split at mem
    · rcases List.mem_cons.mp mem with eq | old
      · exact .inr (.inr eq)
      · exact .inl old
    · exact .inl mem
  rename := rename
  fixes := by
    intro a b s _ _ unused free
    apply Subtype.ext
    change s.val.map (swap a b) = s.val
    refine Eq.trans (List.map_congr_left (g := id) ?_) (List.map_id _)
    intro x mem
    have left : x ≠ a := by rintro rfl; exact unused mem
    have right : x ≠ b := by rintro rfl; exact free mem
    simp [swap,left,right]
  output := by
    intro a b _ _ s _ x
    rw [member]
    simp [rename]
  update := by
    intro a b _ _ s _ x
    have len : (rename a b s).val.length = s.val.length := by simp [rename]
    apply Subtype.ext
    unfold insert
    split <;> split
    · rfl
    · rename_i yes no
      rw [member,len] at yes
      contradiction
    · rename_i yes no
      rw [member,len] at yes
      contradiction
    · rfl

theorem small (pool : List Nat) (bound : pool.length ≤ k) (n : Nat)
    (s : Memory k) (uniq : s.val.Nodup) (sub : s.val ⊆ pool) :
    Safe (compare k) (fun x => x ∈ pool) n s := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
    intro _ x mem
    by_cases duplicate : x ∈ s.val
    · refine ⟨.inl duplicate,?_⟩
      change Safe _ _ n (insert s x)
      rw [insert,dite_eq_right (fun h => h.1 duplicate)]
      exact ih s uniq sub
    · have huniq : (x :: s.val).Nodup := List.nodup_cons.mpr ⟨duplicate,uniq⟩
      have hsub : x :: s.val ⊆ pool := List.cons_subset.mpr ⟨mem,sub⟩
      have room : s.val.length < k :=
        Nat.le_trans (huniq.length_le_of_subset hsub) bound
      refine ⟨.inr room,?_⟩
      change Safe _ _ n (insert s x)
      rw [insert,dite_eq_left ⟨duplicate,room⟩]
      exact ih _ huniq hsub

theorem large (n : Nat) (s : Memory k) (enough : k < n + s.val.length) :
    ¬ Safe (compare k) (fun _ => True) n s := by
  induction n generalizing s with
  | zero => have := s.property; omega
  | succ n ih =>
    intro safe
    let x := s.val.sum + 1
    have fresh : x ∉ s.val := by intro mem; have := below mem; unfold x at this; omega
    obtain ⟨ok,tail⟩ := safe () x trivial
    have room := Or.resolve_left ok fresh
    change Safe _ _ n (insert s x) at tail
    rw [insert,dite_eq_left ⟨fresh,room⟩] at tail
    exact ih _ (by simp only [List.length_cons]; omega) tail

theorem sharp (k : Nat) :
    (∀ pool : List Nat, pool.length ≤ k → ∀ n : Nat,
      Safe (compare k) (fun x => x ∈ pool) n (start k)) ∧
    ¬ Safe (compare k) (fun _ => True) (k+1) (start k) := by
  refine ⟨fun pool bound n => small pool bound n _ (.nil) (List.nil_subset _),?_⟩
  exact large _ _ (by omega)

#print axioms sharp
end Tight
end History
