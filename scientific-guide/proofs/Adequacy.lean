import Budget

/- Finite summaries of deterministic processes. The underlying world may
   be infinite. All local obligations are restricted to an invariant. -/
namespace Adequacy
open Minimum Realize Boundary

universe u

structure Process (X : Type u) where
  initial : X
  step : X → String → X
  reply : X → String → View

variable {X : Type u}

def Process.state (p : Process X) (h : Word) := h.foldl p.step p.initial
def Process.demand (p : Process X) : Demand := fun h e => p.reply (p.state h) e

/-- A refusal may change the world as long as it preserves the saved value.
    The summary labels need not be names of states in the resulting table. -/
structure Summary (p : Process X) (es names : Word) (save : X → String)
    (inv : X → Prop) : Prop where
  events : es.Nodup
  initial : inv p.initial
  closed : ∀ x, inv x → ∀ e ∈ es, inv (p.step x e)
  listed : ∀ x, inv x → save x ∈ names
  opens : ∃ e ∈ es, ∃ ws, p.reply p.initial e = .issued ws
  congruent : ∀ x y, inv x → inv y → save x = save y → ∀ e ∈ es,
    p.reply x e = p.reply y e ∧ save (p.step x e) = save (p.step y e)
  refusal : ∀ x, inv x → ∀ e ∈ es, ∀ reason proof,
    p.reply x e = .denied reason proof → save (p.step x e) = save x

variable {p : Process X} {es names : Word} {save : X → String} {inv : X → Prop}

theorem Process.next (p : Process X) (h : Word) (e : String) :
    p.state (h ++ [e]) = p.step (p.state h) e := by
  simp [state,List.foldl_append]

theorem Summary.reachable (cert : Summary p es names save inv)
    {h : Word} (hh : Good es h) : inv (p.state h) := by
  suffices all : ∀ x, inv x → inv (h.foldl p.step x) from all _ cert.initial
  induction h with
  | nil => exact fun _ hx => hx
  | cons e h ih =>
    obtain ⟨he,tail⟩ := List.forall_mem_cons.mp hh
    exact fun x hx => ih tail _ (cert.closed x hx e he)

/-- The one-step obligations imply equality of entire future reply traces. -/
theorem Summary.future (cert : Summary p es names save inv)
    {h k : Word} (hh : Good es h) (hk : Good es k)
    (same : save (p.state h) = save (p.state k)) : EqualFuture es p.demand h k := by
  intro z hz
  induction z generalizing h k with
  | nil => rfl
  | cons e z ih =>
    obtain ⟨he,tail⟩ := List.forall_mem_cons.mp hz
    have one : Good es [e] := by simpa [Good] using he
    obtain ⟨now,later⟩ :=
      cert.congruent _ _ (cert.reachable hh) (cert.reachable hk) same e he
    have here : p.demand h e = p.demand k e := now
    rw [expected,expected,here,ih (join hh one) (join hk one) (by rwa [p.next,p.next]) tail]

theorem Summary.stable (cert : Summary p es names save inv) : Stable es p.demand := by
  intro h hh e he reason proof denied
  apply cert.future hh (join hh (by simpa [Good] using he))
  rw [p.next]
  exact (cert.refusal _ (cert.reachable hh) e he reason proof denied).symm

/-- Every separated family of opened histories injects into the summary labels. -/
theorem Summary.bound (cert : Summary p es names save inv)
    {r : List Word} (sep : Separate es p.demand r) : r.length ≤ names.length := by
  let code := fun h => save (p.state h)
  have unique : (r.map code).Nodup := by
    apply List.pairwise_map.mpr
    refine sep.apart.imp_of_mem ?_
    intro h k mh mk diff eq
    exact diff (cert.future (sep.live h mh).1 (sep.live k mk).1 eq)
  have listed : r.map code ⊆ names := by
    intro s mem
    obtain ⟨h,mh,rfl⟩ := List.mem_map.mp mem
    exact cert.listed _ (cert.reachable (sep.live h mh).1)
  simpa using unique.length_le_of_subset listed

/-- At most one extra name is needed for the reserved initial state. -/
theorem adequacy (cert : Summary p es names save inv) :
    ∃ n, n ≤ names.length + 1 ∧ Uses es p.demand n := by
  apply (budget_iff _).mpr
  exact ⟨cert.events,cert.opens,cert.stable,fun _ sep => Nat.lt_succ_of_le (cert.bound sep)⟩

/-- Expose the compiled decision semantics and the full observation guarantee. -/
theorem implementation (cert : Summary p es names save inv) :
    ∃ ss ws g, ss.length ≤ names.length + 1 ∧ Tables.Closed ss es ws g ∧
      Fox.Correct (Tables.program ss es ws g) ∧
      ∀ xs, Good es xs →
        (Tables.run (Tables.program ss es ws g) (Tables.bare "fresh") xs).map
          (List.map observe) = .ok (expected p.demand [] xs) := by
  obtain ⟨_,lim,ss,ws,g,ok,rfl⟩ := adequacy cert
  exact ⟨ss,ws,g,lim,ok⟩

#print axioms adequacy
#print axioms implementation
end Adequacy
