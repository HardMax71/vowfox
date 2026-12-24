import Fox.History.Checks

namespace Fox.History
open Expr

-- A cover can inspect a refusal as well as a commit. Its final input is
-- interpreted at the end of the witnessed prefix.
def Covered (m : Program) (pol : Policy) (name : String) : Prop :=
  ∃ ρ l, Reached m ρ l ∧ ∃ g ∈ pol.goals, g.name = name ∧ g.state = l.state.tag ∧
    ∃ r ∈ m.routes, r.state = g.state ∧ r.event = g.event ∧
      let env := input m ρ l r.event
      r.domain.Holds env ∧ g.test.Holds env ∧
      ∃ a, r.handler.Answers env a ∧ ∀ c ∈ g.outcome, c.Satisfied env a

def probe (m : Program) (p : Path) (g : Goal) (r : Route) (b : Rule) : Query :=
  let outcome := (g.outcome.map (·.met b.result)).getD yes
  let test := every [r.domain,b.enabled,g.test,outcome]
  ⟨g.name,conj p.condition (test.subst (bindings m p r.event)),true⟩

def probes (m : Program) (pol : Policy) (ps : List Path) : List Query :=
  ps.flatMap fun p => pol.goals.flatMap fun g =>
    ((routes m p).filter fun r => r.state == g.state && r.event == g.event).flatMap
      fun r => r.rules.map (probe m p g r)

def Sound (m : Program) (ps : List Path) :=
  ∀ p ∈ ps, ∀ ρ, p.condition.Holds ρ → Reached m ρ (p.read ρ)

theorem probe_ok {m pol ps q ρ} (sound : Sound m ps) (hq : q ∈ probes m pol ps)
    (ok : q.formula.Holds ρ) : Covered m pol q.label := by
  obtain ⟨p,hp,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨g,hg,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨r,hr,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
  simp only [routes,List.mem_filter,Bool.and_eq_true,beq_iff_eq] at hr
  simp only [probe,conj_holds,binding_correct,every_holds,List.forall_mem_cons,
    List.not_mem_nil,false_implies,implies_true,and_true] at ok
  let env := input m ρ (p.read ρ) r.event
  refine ⟨ρ,p.read ρ,sound p hp ρ ok.1,g,hg,rfl,hr.2.1.symm.trans hr.1.2,
    r,hr.1.1,hr.2.1,hr.2.2,ok.2.1,ok.2.2.2.1,evaluateAnswer env b.result,?_,?_⟩
  · exact (Core.compilation_preserves_semantics ..).mp
      ⟨Rule.denote env b,List.mem_map.mpr ⟨b,hb,rfl⟩,ok.2.2.1,rfl⟩
  · intro c hc
    apply (contract_preserved ..).mp
    simpa [show g.outcome = some c from hc,env] using ok.2.2.2.2

-- One bit specifies the polarity of one obligation. Dropping either an
-- answer or a question makes the entire batch impossible to prove.
def classify : List Query → List Bool → List Query
  | [], [] => []
  | q :: qs, b :: bs => {q with witness := b} :: classify qs bs
  | _, _ => [impossible "incomplete path evidence"]

def select {α} : List α → List Bool → List α
  | x :: xs, b :: bs => if b then x :: select xs bs else select xs bs
  | _, _ => []

structure Selected {α} (xs : List α) (f : α → Query) (bs : List Bool) : Prop where
  live : ∀ x ∈ select xs bs, x ∈ xs ∧ ∃ ρ, (f x).formula.Holds ρ
  full : ∀ x ∈ xs, ∀ ρ, (f x).formula.Holds ρ → x ∈ select xs bs

theorem classify_ok {α} {xs : List α} {f : α → Query} {bs}
    (h : AllSatisfied (classify (xs.map f) bs)) : Selected xs f bs := by
  induction xs generalizing bs with
  | nil =>
    cases bs with
    | nil => constructor <;> simp [select]
    | cons => exact (impossible_invalid _ (AllSatisfied.single.mp h)).elim
  | cons x xs ih =>
    cases bs with
    | nil => exact (impossible_invalid _ (AllSatisfied.single.mp h)).elim
    | cons b bs =>
      simp only [List.map_cons,classify,AllSatisfied,List.forall_mem_cons] at h
      have tail := ih h.2
      cases b with
      | false =>
        constructor
        · intro y hy
          obtain ⟨mem,ok⟩ := tail.live y hy
          exact ⟨List.mem_cons_of_mem _ mem,ok⟩
        · intro y hy ρ ok
          rcases List.mem_cons.mp hy with rfl | mem
          · exact (h.1 ρ ok).elim
          · exact tail.full y mem ρ ok
      | true =>
        constructor
        · intro y hy
          rcases List.mem_cons.mp (show y ∈ x :: select xs bs from hy) with rfl | mem
          · exact ⟨by simp,h.1⟩
          · exact ⟨List.mem_cons_of_mem _ (tail.live y mem).1,(tail.live y mem).2⟩
        · intro y hy ρ ok
          rcases List.mem_cons.mp hy with rfl | mem
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (tail.full y mem ρ ok)

structure Round where
  edges : List Bool
  hits : List Bool
  deriving Inhabited, Repr

-- A transition which can only restore the same record adds no new
-- opportunity to witness a cover. Probe the transition itself as usual.
def edge (pol : Policy) (p : Path) : Query :=
  let condition := if pol.exhaust then p.condition else
    match p.ancestors with
    | [] => p.condition
    | last :: _ => conj p.condition (changed last p.state)
  ⟨"reachable step",condition,true⟩

theorem edge_live {pol p ρ} (h : (edge pol p).formula.Holds ρ) : p.condition.Holds ρ := by
  simp only [edge] at h
  split at h
  · exact h
  · split at h
    · exact h
    · exact (conj_holds ..).mp h |>.1

-- A cover only needs one concrete history per identical symbolic situation.
-- A return to a concrete ancestor cannot unlock a new witness. Its
-- future inputs can be supplied on the earlier visit. Universal checks
-- keep every history, including loops that repeat work.
def candidates (m : Program) (pol : Policy) (ps : List Path) :=
  let all := ps.flatMap (children m)
  if pol.exhaust then all else
    ((all.filter (!·.revisited)).map Path.share).eraseDupsBy
      (fun a b => a.state == b.state && a.condition == b.condition)

private theorem subsetDups {α} (r : α → α → Bool) (xs : List α) :
    ∀ x ∈ xs.eraseDupsBy r, x ∈ xs := by
  cases xs with
  | nil => simp
  | cons a xs =>
    rw [List.eraseDupsBy_cons]
    intro x h
    rcases List.mem_cons.mp h with eq | tail
    · exact List.mem_cons.mpr (.inl eq)
    · exact List.mem_cons_of_mem _ (List.mem_filter.mp (subsetDups r _ x tail)).1
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

theorem candidate_mem {m pol ps q ρ} (h : q ∈ candidates m pol ps) (ok : q.condition.Holds ρ) :
    ∃ r ∈ ps.flatMap (children m), r.condition.Holds ρ ∧ q.read ρ = r.read ρ := by
  unfold candidates at h
  split at h
  · exact ⟨q,h,ok,rfl⟩
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (subsetDups _ _ q h)
    exact ⟨r,(List.mem_filter.mp hr).1,Path.share_sound ok⟩

def frontier (m : Program) (pol : Policy) (ps : List Path) (b : Round) :=
  select (candidates m pol ps) b.edges

def winners (m : Program) (pol : Policy) (ps : List Path) (b : Round) :=
  (select (probes m pol ps) b.hits).map Query.label

structure Search where
  queries : List Query := []
  seen : List Path := []
  hits : List String := []

def search (m : Program) (pol : Policy) (ps : List Path) : List Round → Search
  | [] => if pol.exhaust && !ps.isEmpty then
      {queries := [impossible "unexplored frontier"]} else {}
  | b :: bs =>
    let tail := search m pol (frontier m pol ps b) bs
    let stage := classify ((candidates m pol ps).map (edge pol)) b.edges ++
      classify (probes m pol ps) b.hits ++ ps.flatMap (safety m pol)
    ⟨stage ++ tail.queries,ps ++ tail.seen,winners m pol ps b ++ tail.hits⟩

def complete (pol : Policy) (s : Search) : Bool :=
  pol.covers.all (s.hits.contains ·) &&
    pol.progress.all (fun c => c.sources.all fun t => s.seen.any (·.state.tag == t))

def generate (m : Program) (pol : Policy) (rounds : List Round) : List Query :=
  let s := search m pol [{}] rounds
  if complete pol s then s.queries else [impossible "missing witness"]

end Fox.History
