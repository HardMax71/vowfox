import Fox.Decision.Contracts

namespace Fox
open Expr

-- These statements refer to occurrences of written branches. Two equal
-- results enabled simultaneously are still a conflict.
def CanCommit (r : Route) : Prop :=
  ∃ ρ b, r.domain.Holds ρ ∧ b ∈ r.rules ∧ b.enabled.Holds ρ ∧
    ∃ t ws, b.result = .commit t ws

def OutputCorrect (m : Program) (r : Route) (b : Rule) (ρ : Assignment) : Prop :=
  m.WellTyped (evaluateAnswer ρ b.result) ∧
  ∀ t ws, b.result = .commit t ws →
    ((m.inv r.state).Holds ρ → ∀ i ∈ (m.invs.lookup t.tag).getD [],
      i.2.Holds ((t.evaluate ρ).assignment "state" ++ ρ)) ∧
    (r.reversible → ws = [] ∧ VC.changesTimer m r t = false)

def BranchCorrect (m : Program) (r : Route) (b : Rule) (ρ : Assignment) :=
  OutputCorrect m r b ρ ∧ ∀ c ∈ r.claims, c.condition.Holds ρ →
    c.Satisfied ρ (evaluateAnswer ρ b.result)

structure RouteCorrect (m : Program) (r : Route) : Prop where
  feasible : r.explicit → ∀ b ∈ r.rules, ∃ ρ, r.domain.Holds ρ ∧ b.enabled.Holds ρ
  reversible : r.reversible → CanCommit r
  coverage : m.complete → ∀ ρ, r.domain.Holds ρ →
    ∃ c ∈ r.claims, c.exact ∧ c.condition.Holds ρ
  safe : ∀ ρ, r.domain.Holds ρ → ∀ b ∈ r.rules, b.enabled.Holds ρ → BranchCorrect m r b ρ
  decision : ∀ ρ, r.domain.Holds ρ → ∃ a,
    Single (r.rules.map (Rule.denote ρ)) a ∧ ∀ d, r.handler.Answers ρ d ↔ a = d

structure Correct (m : Program) : Prop where
  inhabited : ∀ s ∈ m.states, ∃ ρ,
    (m.bounds s.2 (variables "state" s.2)).Holds ρ ∧ (m.inv s.1).Holds ρ
  opening : ∃ r ∈ m.routes, r.state = "fresh" ∧ CanCommit r
  applicable : ∀ r ∈ m.routes, ∀ c ∈ r.claims, c.label ≠ "fallback" →
    ∃ r' ∈ m.routes, ∃ c' ∈ r'.claims, c'.label = c.label ∧
      ∃ ρ, r'.domain.Holds ρ ∧ c'.condition.Holds ρ
  routes : ∀ r ∈ m.routes, RouteCorrect m r

-- Consequence for the source answer itself, with no reference to a guard
-- or to which compiled branch produced the value.
def Meets (m : Program) (r : Route) (ρ : Assignment) (a : Answer) : Prop :=
  m.WellTyped a ∧
  (∀ c ∈ r.claims, c.condition.Holds ρ → c.Satisfied ρ a) ∧
  (∀ t ws, a = .commit t ws →
    ((m.inv r.state).Holds ρ → (m.inv t.tag).Holds (t.assignment "state" ++ ρ)) ∧
    (r.reversible → ws = [] ∧ VC.changesTimer m r t = false))

theorem RouteCorrect.meets {m r} (ok : RouteCorrect m r) {ρ a}
    (dom : r.domain.Holds ρ) (source : r.handler.Answers ρ a) : Meets m r ρ a := by
  obtain ⟨_,mem,en,rfl⟩ := (Core.compilation_preserves_semantics ..).mpr source
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
  obtain ⟨⟨typed,out⟩,claims⟩ := ok.safe ρ dom b hb en
  refine ⟨typed,claims,?_⟩
  change ∀ t ws, evaluateAnswer ρ b.result = .commit t ws → _
  intro t ws eq
  cases he : b.result with
  | reject => simp [he,evaluateAnswer] at eq
  | commit t' ws' =>
    rw [he,evaluateAnswer] at eq
    cases eq
    have post := out t' ws' he
    refine ⟨fun prior => ?_,fun rev => ⟨by simp [(post.2 rev).1], (post.2 rev).2⟩⟩
    unfold Program.inv
    rw [every_holds, List.forall_mem_map]
    exact post.1 prior

namespace AllSatisfied
theorem nil : AllSatisfied [] := by simp [AllSatisfied]
theorem cons {q qs} (h : Query.Valid q) (hs : AllSatisfied qs) : AllSatisfied (q :: qs) := by
  simpa [AllSatisfied] using And.intro h hs
theorem append {xs ys} : AllSatisfied (xs ++ ys) ↔ AllSatisfied xs ∧ AllSatisfied ys := by
  simp [AllSatisfied, or_imp, forall_and]
theorem map {α : Type} {xs : List α} {f : α → Query} :
    AllSatisfied (xs.map f) ↔ ∀ x ∈ xs, (f x).Valid := by
  simp [AllSatisfied]
theorem single {q} : AllSatisfied [q] ↔ Query.Valid q := by simp [AllSatisfied]
end AllSatisfied

namespace VC
open Expr

private theorem exclude_ok {r label g} (h : (exclude r label g).Valid) {ρ}
    (dom : r.domain.Holds ρ) : ¬g.Holds ρ := by
  exact fun bad => h ρ ((conj_holds ..).mpr ⟨dom,bad⟩)

private theorem post_ok {r b label p} (h : (violation r b label p).Valid) {ρ}
    (dom : r.domain.Holds ρ) (en : b.enabled.Holds ρ) : p.Holds ρ := by
  exact Classical.byContradiction fun bad =>
    exclude_ok h dom ((conj_holds ..).mpr ⟨en,(not_holds ..).mpr bad⟩)

private theorem output_ok {m r b} (h : AllSatisfied (output m r b)) {ρ}
    (dom : r.domain.Holds ρ) (en : b.enabled.Holds ρ) : OutputCorrect m r b ρ := by
  unfold OutputCorrect
  cases eq : b.result with
  | reject => simp [evaluateAnswer, Program.WellTyped]
  | commit t ws =>
    simp only [output, eq, AllSatisfied.append, AllSatisfied.single, AllSatisfied.map] at h
    refine ⟨(safe_output_iff ..).mp (post_ok h.1.1.1 dom en), ?_⟩
    rintro _ _ he
    cases he
    constructor
    · intro prior i hi
      apply (updated_fields ..).mp
      exact ((disj_holds ..).mp (post_ok (h.1.1.2 i hi) dom en)).resolve_left
        fun neg => (not_holds ..).mp neg prior
    · intro rev
      constructor
      · apply Classical.byContradiction
        intro hw
        have hn := h.1.2
        simp [rev,hw,AllSatisfied.single] at hn
        exact no_fails ρ (post_ok hn dom en)
      · cases hc : changesTimer m r t with
        | false => rfl
        | true =>
          have hn := h.2
          simp [rev,hc,AllSatisfied.single] at hn
          exact (no_fails ρ (post_ok hn dom en)).elim

theorem some_map {α : Type} (f : α → Expr) (xs : List α) (ρ) :
    (someOf (xs.map f)).Holds ρ ↔ ∃ x ∈ xs, (f x).Holds ρ := by
  rw [someOf_holds]
  constructor
  · rintro ⟨_,mem,ok⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    exact ⟨x,hx,ok⟩
  · rintro ⟨x,hx,ok⟩
    exact ⟨_,List.mem_map.mpr ⟨x,hx,rfl⟩,ok⟩

private theorem remaining_iff (bs : List Rule) (ρ : Assignment) :
    (remaining bs).Holds ρ ↔ ∃ b ∈ bs, b.enabled.Holds ρ := by
  exact some_map ..

theorem commits_iff (r : Route) :
    (∃ ρ, (canCommit r).Holds ρ) ↔ CanCommit r := by
  have eq (b : Rule) : commits b = true ↔ ∃ t ws, b.result = .commit t ws := by
    unfold commits
    cases b.result <;> simp
  simp only [canCommit, conj_holds, remaining_iff, List.mem_filter, eq, CanCommit]
  constructor
  · rintro ⟨ρ,dom,b,⟨mem,commit⟩,en⟩
    exact ⟨ρ,b,dom,mem,en,commit⟩
  · rintro ⟨ρ,b,dom,mem,en,commit⟩
    exact ⟨ρ,dom,b,⟨mem,commit⟩,en⟩

private theorem branches_ok {m r bs} (h : AllSatisfied (branches m r bs)) :
    (r.explicit → ∀ b ∈ bs, ∃ ρ, r.domain.Holds ρ ∧ b.enabled.Holds ρ) ∧
    (∀ ρ, r.domain.Holds ρ → ∀ b ∈ bs, b.enabled.Holds ρ → BranchCorrect m r b ρ) ∧
    (∀ ρ, r.domain.Holds ρ → ¬Conflict (bs.map (Rule.denote ρ))) := by
  induction bs with
  | nil => simp [Conflict]
  | cons b bs ih =>
    simp only [branches, AllSatisfied.append, AllSatisfied.map] at h
    obtain ⟨⟨⟨⟨feas,apart⟩,out⟩,claims⟩,tail⟩ := h
    obtain ⟨live,safe,disjoint⟩ := ih tail
    refine ⟨?_,?_,?_⟩
    · intro ex
      simp only [ex, ite_true, AllSatisfied.single] at feas
      rw [List.forall_mem_cons]
      exact ⟨by simpa [feasible, Query.Valid] using feas, live ex⟩
    · intro ρ dom
      rw [List.forall_mem_cons]
      refine ⟨fun en => ⟨output_ok out dom en, ?_⟩, safe ρ dom⟩
      intro c mem premise
      apply (contract_preserved ..).mp
      exact ((disj_holds ..).mp (post_ok (claims c mem) dom en)).resolve_left
        fun neg => (not_holds ..).mp neg premise
    · intro ρ dom
      rw [List.map_cons, Conflict]
      rintro (⟨en,other⟩ | rest)
      · apply other
        intro a mem ha
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
        have nonempty : bs.isEmpty = false := by cases bs <;> simp_all only [List.isEmpty, List.not_mem_nil]
        simp only [nonempty, Bool.false_eq_true, ite_false, AllSatisfied.single] at apart
        exact exclude_ok apart dom ((conj_holds ..).mpr ⟨en,(remaining_iff ..).mpr ⟨x,hx,ha⟩⟩)
      · exact disjoint ρ dom rest

theorem route_ok {m r} (h : AllSatisfied (route m r)) : RouteCorrect m r := by
  simp only [route, AllSatisfied.append, AllSatisfied.single] at h
  obtain ⟨⟨⟨total,coverage⟩,reversible⟩,branches⟩ := h
  obtain ⟨feasible,safe,disjoint⟩ := branches_ok branches
  refine ⟨feasible,?_,?_,safe,?_⟩
  · intro rev
    simp only [rev, ite_true, AllSatisfied.single] at reversible
    exact (commits_iff r).mp reversible
  · intro full ρ dom
    simp only [full, ite_true, AllSatisfied.single] at coverage
    have hc : r.coverage.Holds ρ := Classical.byContradiction fun neg =>
      exclude_ok coverage dom ((not_holds ..).mpr neg)
    simpa only [Route.coverage, some_map, List.mem_filter, and_assoc] using hc
  · intro ρ dom
    have any : (remaining r.rules).Holds ρ := Classical.byContradiction fun neg =>
      exclude_ok total dom ((not_holds ..).mpr neg)
    obtain ⟨b,hb,en⟩ := (remaining_iff ..).mp any
    have ok : Checks (r.rules.map (Rule.denote ρ)) (fun _ => True) :=
      ⟨fun none => none _ (List.mem_map.mpr ⟨b,hb,rfl⟩) en, disjoint ρ dom, by simp [Bad]⟩
    obtain ⟨a,one,_⟩ := (single_iff ..).mp ok
    exact ⟨a,one,fun d => (Core.compilation_preserves_semantics r.handler ρ d).symm.trans (one.only d)⟩

end VC

/-- Every list emitted by the core generator suffices for the source
    decision semantics. No hypothesis about the solver is needed. -/
theorem verification_sound (m : Program) (h : AllSatisfied (generateVCs m)) : Correct m := by
  simp only [generateVCs, AllSatisfied.append, AllSatisfied.map, AllSatisfied.single] at h
  obtain ⟨⟨⟨states,routes⟩,start⟩,claims⟩ := h
  constructor
  · intro s hs
    simpa [VC.inhabited, Query.Valid] using states s hs
  · obtain ⟨ρ,ok⟩ := (show ∃ ρ, (VC.opening m).formula.Holds ρ from start)
    obtain ⟨r,mem,en⟩ := (VC.some_map ..).mp ok
    obtain ⟨hr,tag⟩ := List.mem_filter.mp mem
    exact ⟨r,hr,beq_iff_eq.mp tag,(VC.commits_iff r).mp ⟨ρ,en⟩⟩
  · intro r hr c hc written
    have mem : (c.label, conj r.domain c.condition) ∈ VC.premises m :=
      List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨hc,by simp [written]⟩,rfl⟩⟩
    have ok := claims c.label (List.mem_eraseDups.mpr (List.mem_map.mpr ⟨_,mem,rfl⟩))
    obtain ⟨ρ,hp⟩ := (show ∃ ρ, (VC.applicable (VC.premises m) c.label).formula.Holds ρ from ok)
    obtain ⟨x,hx,holds⟩ := (VC.some_map ..).mp hp
    obtain ⟨item,eq⟩ := List.mem_filter.mp hx
    obtain ⟨r',hr',inRoute⟩ := List.mem_flatMap.mp item
    obtain ⟨c',hc',rfl⟩ := List.mem_map.mp inRoute
    exact ⟨r',hr',c',(List.mem_filter.mp hc').1,beq_iff_eq.mp eq,ρ,(conj_holds ..).mp holds⟩
  · intro r hr
    exact VC.route_ok (fun q hq => routes q (List.mem_flatMap.mpr ⟨r,hr,hq⟩))

end Fox
