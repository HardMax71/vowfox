import Tables

namespace Tables
open Fox

structure Closed (ss es ws : List String) (f : TableFn) : Prop where
  states : ss.Nodup
  events : es.Nodup
  sinks : ws.Nodup
  fresh : "fresh" ∈ ss
  opens : ∃ e ∈ es, ∃ t work, f "fresh" e = .accept t work
  cells : ∀ s ∈ ss, ∀ e ∈ es,
    match f s e with
    | .refuse why => why ≠ ""
    | .accept next work => next ∈ ss ∧ next ≠ "fresh" ∧ ∀ w ∈ work, w ∈ ws

variable {ss es ws : List String} {f : TableFn}

theorem reachable (h : Closed ss es ws f) (s : String) (hs : s ∈ ss)
    (e : String) (he : e ∈ es) : after s (f s e) ∈ ss := by
  have good := h.cells s hs e he
  cases t : f s e with
  | refuse => exact hs
  | accept => rw [t] at good; exact good.1

theorem declared {s e : String} :
    (∃ r ∈ (program ss es ws f).routes, r.state = s ∧ r.event = e) ↔
    s ∈ ss ∧ e ∈ es := by
  constructor
  · rintro ⟨r,mem,rfl,rfl⟩
    obtain ⟨s,a,rs⟩ := List.mem_flatMap.mp mem
    obtain ⟨e,b,rfl⟩ := List.mem_map.mp rs
    exact ⟨a,b⟩
  · rintro ⟨a,b⟩
    exact ⟨cell f s e, List.mem_flatMap.mpr ⟨s,a,List.mem_map.mpr ⟨e,b,rfl⟩⟩,rfl,rfl⟩

private theorem fits (m : Program) (xs : List String) (x : String) (mem : x ∈ xs) :
    m.Fits (xs.map (·,[])) (bare x) := by
  refine ⟨[],?_,rfl,by simp⟩
  change (xs.map (fun v => (v, ([] : Fields)))).lookup x = some []
  induction xs with
  | nil => simp at mem
  | cons a xs ih =>
    by_cases h : x = a
    · simp [h]
    · simp [List.lookup_cons, ih (by simpa [h] using mem)]
      cases x == a <;> rfl

private theorem eval (ρ : Assignment) (p : Reply) :
    evaluateAnswer ρ (Core.compileAction (action p)) = answer p := by
  cases p <;> simp [action, answer, Core.denoteAction, Core.Template.denote, template, bare,
    List.map_map, Function.comp_def]

private theorem arm (f : TableFn) (s e : String) :
    (cell f s e).rules = [⟨0,.yes,Core.compileAction (action (f s e))⟩] := by
  rfl

private theorem goodReply (h : Closed ss es ws f) (s e : String)
    (hs : s ∈ ss) (he : e ∈ es) (ρ : Assignment) :
    (program ss es ws f).WellTyped (answer (f s e)) ∧
    (claim (f s e)).exact ∧ (claim (f s e)).Satisfied ρ (answer (f s e)) := by
  have ok := h.cells s hs e he
  cases a : f s e with
  | refuse why =>
    rw [a] at ok
    change why ≠ "" at ok
    simp [answer,claim, Claim.exact, Claim.Satisfied, Program.WellTyped, ok]
  | accept t work =>
    rw [a] at ok
    refine ⟨⟨fits _ ss t ok.1, ?_⟩, rfl, ?_⟩
    · intro w hw
      obtain ⟨tag,mem,rfl⟩ := List.mem_map.mp hw
      exact fits _ ws tag (ok.2.2 tag mem)
    · simp [answer,claim, Claim.Satisfied, Record.evaluate, bare, List.map_map, Function.comp_def]

private theorem routeCorrect (h : Closed ss es ws f) {s e : String} (hs : s ∈ ss) (he : e ∈ es) :
    RouteCorrect (program ss es ws f) (cell f s e) := by
  constructor
  · intro _ b hb
    rw [arm] at hb
    obtain rfl := List.mem_singleton.mp hb
    exact ⟨[],rfl,rfl⟩
  · intro rev; cases rev
  · intro _ ρ _
    exact ⟨claim (f s e), List.mem_singleton_self _, (goodReply h s e hs he ρ).2.1,
      by cases p : f s e <;> rfl⟩
  · intro ρ _ b hb _
    rw [arm] at hb
    obtain rfl := List.mem_singleton.mp hb
    have ok := goodReply h s e hs he ρ
    refine ⟨⟨?_,?_⟩,?_⟩
    · exact (eval ρ (f s e)).symm ▸ ok.1
    · intro t work _
      constructor
      · intro _ i mem
        simp [program] at mem
      · intro rev; cases rev
    · intro c hc _
      obtain rfl := List.mem_singleton.mp hc
      rw [eval]
      exact ok.2.2
  · intro ρ _
    refine ⟨answer (f s e), ?_, ?_⟩
    · rw [arm]
      rw [← eval ρ (f s e)]
      exact Single.head rfl (by simp [Missing])
    · intro d
      rw [← Core.compilation_preserves_semantics]
      change Selected ((cell f s e).rules.map (Rule.denote ρ)) d ↔ _
      rw [arm]
      simp [Selected, Rule.denote]
      simpa using (iff_of_eq (congrArg (· = d) (eval ρ (f s e))))

theorem correct (h : Closed ss es ws f) : Correct (program ss es ws f) := by
  constructor
  · intro v mem
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨[],rfl,rfl⟩
  · obtain ⟨e,he,t,work,p⟩ := h.opens
    refine ⟨cell f "fresh" e, List.mem_flatMap.mpr ⟨_,h.fresh,List.mem_map.mpr ⟨e,he,rfl⟩⟩,rfl,?_⟩
    unfold CanCommit
    rw [arm,p]
    exact ⟨[],⟨0,.yes,Core.compileAction (action (.accept t work))⟩,rfl,List.mem_singleton_self _,rfl,_,_,rfl⟩
  · intro r hr c hc _
    refine ⟨r,hr,c,hc,rfl,[],?_⟩
    obtain ⟨s,_,rs⟩ := List.mem_flatMap.mp hr
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp rs
    obtain rfl := List.mem_singleton.mp hc
    exact ⟨rfl,by cases p : f s e <;> rfl⟩
  · intro r hr
    obtain ⟨s,hs,rs⟩ := List.mem_flatMap.mp hr
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp rs
    exact routeCorrect h hs he

#print axioms correct
end Tables
