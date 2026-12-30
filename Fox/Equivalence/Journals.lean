import Fox.Equivalence.Symbolic
import Fox.Equivalence.Bound

/- Compare decisions on the same book, including each accepted (id, revision,
   command) and each credit, even the zero credits left by reversals. Neither
   the number of receipts nor the number of distinct IDs is bounded. -/
namespace Fox.Equivalence.Journals
open Journal Portable Portable.Receipts

-- Only these parts of a resolved duty enter journal execution. In particular
-- a commitment name is not a receipt ID. Compare the actors themselves since
-- a checkpoint decodes previously accepted adjustments using the current roles.
def rules (j k : Spec) :=
  decide (j.duty.pending = k.duty.pending ∧ j.qty = k.qty ∧ j.high = k.high ∧ j.roles = k.roles)

def check (a b : Program) (j k : Spec) :=
  decide (a.toSchemaSet = b.toSchemaSet ∧ a.invs = b.invs ∧ a.timers = b.timers) &&
    rules j k && Symbolic.paired a.routes b.routes

def revoked (k : Spec) (book : Book) :=
  book.accepted.find? fun p => !Authorized k p.2.2

-- A checkpoint omits the actor. Reinterpreting it using a different role
-- can produce a valid-looking book that answers old retries differently.
theorem unreplayable {k book entry} (bad : revoked k book = some entry)
    (m : Program) (xs : List Receipts.Post) :
    Portable.restore (accept m k) {} xs ≠ .ok book := by
  intro restored
  have authorized := (consistent restored).authority entry (List.mem_of_find?_eq_some bad)
  have denied := List.find?_some bad
  simp [authorized] at denied

variable {a b : Program} {j k : Spec}

-- Even changing the representation cannot preserve the retry if the new
-- book must itself be consistent. Keeping the ID forces a conflict. Dropping
-- it leaves the caller with a stale revision or an unauthorised edit.
theorem lostRetry {old next : Book} {id rev kind actor target amount}
    (recorded : old.accepted.lookup id = some (rev,.adjust kind actor target amount))
    (denied : Authorized k (.adjust kind actor target amount) = false)
    (valid : Consistent b k next) :
    let x : Receipts.Post := ⟨id,rev,.adjust kind actor target amount⟩
    (attempt a j old x).1 ≠ (attempt b k next x).1 := by
  dsimp only
  cases h : next.accepted.lookup id with
  | none =>
    simp only [attempt,Receipts.submit,submitChecked,wellFormed,ite_true,duplicate recorded]
    by_cases same : rev = next.accepted.length <;>
      simp [Journal.submit,h,same,denied]
  | some prior =>
    have diff : prior ≠ (rev,.adjust kind actor target amount) := by
      intro eq
      subst prior
      obtain ⟨xs,ys,found,_⟩ := List.lookup_eq_some_iff.mp h
      have authorized := valid.authority (id,rev,.adjust kind actor target amount)
        (by rw [found]; simp)
      simp [denied] at authorized
    simp [attempt,Receipts.submit,submitChecked,wellFormed,duplicate recorded,conflict h diff]

theorem posted (ok : check a b j k) : Receipts.submit a j = Receipts.submit b k := by
  obtain ⟨both,routes⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨data,r⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨schema,invs,_⟩ := of_decide_eq_true data
  obtain ⟨pending,qty,high,roles⟩ := of_decide_eq_true r
  funext book x
  have wf : wellFormed a x.command = wellFormed b x.command := by
    cases x.command <;> simp only [wellFormed,schema]
  have allowed : Authorized j x.command = Authorized k x.command := by
    cases x.command <;> simp only [Authorized,roles]
  have action : execute a j book x.id x.command = execute b k book x.id x.command := by
    cases x.command <;> simp only [execute,Symbolic.decisions routes,pending,qty,high]
  have balanced (s cs) : audit j s cs = audit k s cs := by
    simp only [audit,pending,qty]
  simp only [Receipts.submit,submitChecked,Journal.submit,wf,allowed,action,balanced,Program.inv,invs]
  rfl

theorem sound (ok : check a b j k) (book : Book) (xs : List Receipts.Post) :
    turns (attempt a j) book xs = turns (attempt b k) book xs := by
  unfold attempt
  rw [posted ok]

theorem expanded (ok : check a b j k) (c : Checkpoint) : c.expand k = c.expand j := by
  obtain ⟨_,qty,_,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ok).1).2
  exact c.expand_eq (by rw [qty])

-- Compare a full source book with a target that compacts after every post.
def Preserved (a b : Program) (j k : Spec) (book : Book) (xs : List Receipts.Post) :=
  let full := turns (attempt a j) book xs
  let saved := turns (resumeStep b k) (checkpoint book) xs
  full.1 = saved.1 ∧ full.2 = saved.2.expand k

theorem compacted (ok : check a b j k) {book}
    (valid : Consistent a j book) (names : Aligned j book) (xs : List Receipts.Post) :
    Preserved a b j k book xs := by
  have step : resumeStep b k = resumeStep a j := by
    funext c x
    simp only [resumeStep,attempt,expanded ok,posted ok]
  have kept := fromBook valid names xs
  simp only [Preserved,step,expanded ok]
  exact ⟨kept.1.symm,kept.2.2.symm⟩

-- A common prefix must be accepted in the same order. Equal balances alone
-- would not justify resuming with the same receipt names.
theorem history (ok : check a b j k) (prefixPosts : List Receipts.Post) :
    Portable.restore (accept a j) {} prefixPosts = Portable.restore (accept b k) {} prefixPosts := by
  unfold accept
  rw [posted ok]

theorem resumed (ok : check a b j k) (prefixPosts : List Receipts.Post) {book : Book}
    (prior : Portable.restore (accept a j) {} prefixPosts = .ok book) (xs : List Receipts.Post) :
    let replayed := turns (replayStep a j) prefixPosts xs
    let saved := turns (resumeStep b k) (checkpoint book) xs
    saved.1 = replayed.1 ∧ Portable.restore (accept a j) {} replayed.2 = .ok (saved.2.expand k) := by
  have old := full_replay prior xs
  have left := continuation prior xs
  have right := continuation ((history ok prefixPosts).symm.trans prior) xs
  have same := sound ok book xs
  exact ⟨right.1.trans ((congrArg Prod.fst same.symm).trans (left.1.symm.trans old.1)),
    old.2.trans (congrArg Except.ok (left.2.2.trans ((congrArg Prod.snd same).trans right.2.2.symm)))⟩

end Fox.Equivalence.Journals
