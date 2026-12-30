import Fox.Equivalence.Pending

/- An overdue wake can lead to further business decisions. At a lock only
   the winner can commit. Once no timers are active, test every concrete
   offer at every case. The successor must itself meet one of these tests. -/
namespace Fox.Equivalence.AfterWake
open Flow Fox.Portable.Linked Pending

variable {a b m : Flow.Model} {p : Population}

def moves (a : Flow.Model) (p : Population) : List Input :=
  match pending a p with
  | some y => [wake y]
  | none => (List.range p.size).flatMap fun i => a.offers.map fun e => ⟨i,0,e⟩

def graph (a b : Flow.Model) (n : Nat) : Graph Population Input where
  start := initial a n
  valid s := decide (a.accepts = [] ∧ b.accepts = [] ∧ a.edits = [] ∧ b.edits = [] ∧
    a.offers = b.offers ∧ s.size = n ∧ readings a s = readings b s ∧ pending a s = pending b s) &&
      ((pending a s).isSome || (Linked.ready a s && Linked.ready b s))
  moves := moves a
  next s x := do
    let t ← agree (Linked.call a s x) (Linked.call b s x)
    if (pending a s).isSome && dueCount a t ≥ dueCount a s then none else some t

private theorem unavailable (ready : Linked.ready m p) (ports : m.accepts = []) (edits : m.edits = [])
    (x : Input) (bound : x.index < p.size) (absent : x.event ∉ m.offers) :
    attempt m p x =
      (.error s!"input {x.event.1}.{x.event.2.tag} is not permitted, check timer priority and declared inputs",p) := by
  have lock := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp ready).1
  unfold attempt submit
  rw [quiet_gate ready x bound]
  have no : ¬Host.incoming m p[x.index]! (representative m p x).input := by
    simp [Host.incoming_iff,Host.Incoming,ports,offered,edits,representative,absent]
  simp [Nat.not_le_of_lt bound,lock,no]

variable {root n states}

private theorem successor (ok : ((graph a b n).rooted root).check states)
    {s} (hs : s ∈ states) (x : Input) :
    attempt a s x = attempt b s x ∧ (attempt a s x).2 ∈ states := by
  obtain ⟨valid,closed⟩ := (Graph.closed ok).2 s hs
  obtain ⟨same,quiet⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨pa,pb,ea,eb,offers,_,_,tie⟩ := of_decide_eq_true same
  have visit (y : Input) (mem : y ∈ moves a s)
      (left : Linked.call a s x = Linked.call a s y)
      (right : Linked.call b s x = Linked.call b s y) :
      attempt a s x = attempt b s x ∧ (attempt a s x).2 ∈ states := by
    obtain ⟨t,mt,step⟩ := closed y mem
    simp only [Graph.rooted,graph,Bind.bind,Option.bind] at step
    cases eq : agree (Linked.call a s y) (Linked.call b s y) with
    | none => simp [eq] at step
    | some u =>
      simp only [eq] at step
      split at step <;> try contradiction
      cases step
      obtain ⟨o,l,r⟩ := agreed eq
      rw [successful (left.trans l),successful (right.trans r)]
      exact ⟨rfl,mt⟩
  cases h : pending a s with
  | some y =>
    by_cases fire : x = wake y
    · exact visit x (by simp [moves,h,fire]) rfl rfl
    obtain ⟨eq,held⟩ := refused (by simp [pa]) (by simp [pb]) h (tie.symm.trans h) fire
    exact ⟨eq,held.symm ▸ hs⟩
  | none =>
    have ready : Linked.ready a s ∧ Linked.ready b s := by
      simpa only [Graph.rooted,graph,h,Option.isSome_none,Bool.false_or,Bool.and_eq_true] using quiet
    by_cases bound : x.index < s.size
    · by_cases present : x.event ∈ a.offers
      · exact visit {x with delay := 0} (by
          rw [moves,h]
          exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr bound,List.mem_map.mpr ⟨_,present,rfl⟩⟩)
          (Linked.delay ready.1 x) (Linked.delay ready.2 x)
      rw [unavailable ready.1 pa ea x bound present,unavailable ready.2 pb eb x bound (offers ▸ present)]
      exact ⟨rfl,hs⟩
    · simp [attempt,submit,Nat.le_of_not_gt bound,hs]

theorem soundFrom (ok : ((graph a b n).rooted root).check states) (xs : List Input) :
    let l := turns (attempt a) root xs
    let r := turns (attempt b) root xs
    l = r ∧ readings a l.2 = readings b r.2 ∧ pending a l.2 = pending b r.2 := by
  obtain ⟨same,mem⟩ := equalRuns (p := root) (fun _ hs => successor ok hs) (Graph.closed ok).1 xs
  obtain ⟨_,_,_,_,_,_,clocks,lock⟩ := of_decide_eq_true
    (Bool.and_eq_true_iff.mp ((Graph.closed ok).2 _ mem).1).1
  simp only [← same]
  exact ⟨trivial,clocks,lock⟩

end Fox.Equivalence.AfterWake
