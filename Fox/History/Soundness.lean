import Fox.History.Search

namespace Fox.History

def Live (ps : List Path) := ∀ p ∈ ps, ∃ ρ, p.condition.Holds ρ

-- The certificate may stop at a witness for existential questions. For
-- universal questions its union of frontiers must contain every successor.
structure Certified (m : Program) (pol : Policy) (ps : List Path) (s : Search) : Prop where
  sound : Sound m s.seen
  live : Live s.seen
  safe : ∀ p ∈ s.seen, ∀ ρ, p.condition.Holds ρ → Safe m pol (p.read ρ)
  hits : ∀ name ∈ s.hits, Covered m pol name
  start : pol.exhaust → ∀ p ∈ ps, p ∈ s.seen
  closed : pol.exhaust → ∀ p ∈ s.seen, ∀ q ∈ children m p, ∀ ρ, q.condition.Holds ρ → q ∈ s.seen

theorem search_sound {m pol ps bs} (paths : Sound m ps) (live : Live ps)
    (h : AllSatisfied (search m pol ps bs).queries) :
    Certified m pol ps (search m pol ps bs) := by
  induction bs generalizing ps with
  | nil =>
    rw [search] at h ⊢
    split at h
    · exact (impossible_invalid _ (AllSatisfied.single.mp h)).elim
    · rename_i done
      rw [ite_eq_right done]
      constructor <;> try simp [Sound,Live]
      intro ex p hp
      cases ps <;> simp_all
  | cons b bs ih =>
    simp only [search,AllSatisfied.append] at h
    obtain ⟨⟨⟨steps,targets⟩,checks⟩,rest⟩ := h
    have edges := classify_ok steps
    have probesOk : Selected (probes m pol ps) id b.hits :=
      classify_ok (by simpa using targets)
    have nextSound : Sound m (frontier m pol ps b) := by
      intro q hq ρ ok
      obtain ⟨_,mem,valid,eq⟩ := candidate_mem (edges.live q hq).1 ok
      obtain ⟨p,hp,member⟩ := List.mem_flatMap.mp mem
      obtain ⟨prev,step⟩ := child_step member valid
      rw [eq]
      exact .next (paths p hp ρ prev) step
    have nextLive : Live (frontier m pol ps b) := by
      intro q hq
      obtain ⟨_,ρ,h⟩ := edges.live q hq
      exact ⟨ρ,edge_live h⟩
    have tail := ih nextSound nextLive rest
    simp only [search]
    constructor
    · intro p hp
      exact (List.mem_append.mp hp).elim (paths p) (tail.sound p)
    · intro p hp
      exact (List.mem_append.mp hp).elim (live p) (tail.live p)
    · intro p hp
      rcases List.mem_append.mp hp with mem | mem
      · exact fun _ => safety_ok (paths p mem) (List.forall_mem_flatMap.mp checks p mem)
      · exact tail.safe p mem
    · intro name hn
      rcases List.mem_append.mp hn with mem | mem
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
        obtain ⟨member,ρ,ok⟩ := probesOk.live q hq
        exact probe_ok paths member ok
      · exact tail.hits name mem
    · exact fun _ _ hp => List.mem_append_left _ hp
    · intro ex p hp q hq ρ ok
      apply List.mem_append_right
      rcases List.mem_append.mp hp with mem | mem
      · exact tail.start ex q (edges.full q (by simpa only [candidates,ex,↓reduceIte] using
          (List.mem_flatMap.mpr ⟨p,mem,hq⟩ : q ∈ ps.flatMap (children m))) ρ
            (by simpa only [edge,ex,↓reduceIte] using ok))
      · exact tail.closed ex p mem q hq ρ ok

theorem Certified.represents {m pol s ρ l} (cert : Certified m pol [{}] s)
    (ex : pol.exhaust) (reach : Reached m ρ l) :
    ∃ p ∈ s.seen, p.condition.Holds ρ ∧ p.read ρ = l := by
  induction reach with
  | fresh => exact ⟨{},cert.start ex {} (by simp),rfl,rfl⟩
  | next _ step ih =>
    obtain ⟨p,hp,ok,rfl⟩ := ih
    obtain ⟨q,hq,realized,eq⟩ := step_child ok step
    exact ⟨q,cert.closed ex p hp q hq _ realized,realized,eq⟩

def depth : List Path → Nat
  | [] => 0
  | p :: ps => max p.events.length (depth ps)

theorem depth_bound {p : Path} {ps} (h : p ∈ ps) : p.events.length ≤ depth ps := by
  induction ps with
  | nil => simp at h
  | cons q qs ih =>
    rw [depth]
    rcases List.mem_cons.mp h with rfl | mem
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih mem) (Nat.le_max_right ..)

end Fox.History
