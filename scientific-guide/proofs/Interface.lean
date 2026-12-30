import Controller

/- Designing a protocol: U is the upstream outcome, H a transmitted value.
   There is no assumption of a unique start, and the sender need only
   identify a controller block containing every world for that outcome. -/
namespace Interface
open Control Branch

variable {X U H S E O : Type} (p : Step X (E × O)) (source : U → X → Prop)
    (ro : E × O → Prop)

def delivered (encode : U → H) (h : H) (x : X) :=
  ∃ u, encode u = h ∧ source u x

def joint (H S : Type) :=
  ∃ (blocks : S → X → Prop) (decode : H → S),
    (∀ u, ∃ h, Contains (blocks (decode h)) (source u)) ∧
    ∀ s e, ∃ o t, Cell p (blocks s) (blocks t) e o ∧ (ro (e,o) → t = s)

theorem protocol (H S : Type) [Nonempty O] :
    (∃ (encode : U → H) (c : Policy H S E O), Safe p (delivered source encode) c ro) ↔
      joint p source ro H S := by
  constructor
  · rintro ⟨encode,c,safe⟩
    obtain ⟨b,starts,closed⟩ := (cover_iff _ _ _ _).mp ⟨c,safe⟩
    exact ⟨b,fun h => Classical.choose (starts h),
      fun u => ⟨encode u,fun x ix => Classical.choose_spec (starts (encode u))
        x ⟨u,rfl,ix⟩⟩,closed⟩
  · rintro ⟨b,decode,starts,closed⟩
    refine ⟨fun u => Classical.choose (starts u),(cover_iff _ _ _ _).mpr
      ⟨b,fun h => ⟨decode h,?_⟩,closed⟩⟩
    rintro x ⟨u,rfl,hx⟩
    exact Classical.choose_spec (starts u) x hx

/-- Without a controller bound, one winning block per *message* must
    cover the original outcomes, each with its entire hidden fibre. -/
theorem messages (H : Type) [Nonempty O] :
    (∃ (encode : U → H) (S : Type) (c : Policy H S E O),
      Safe p (delivered source encode) c ro) ↔
    ∃ b : H → X → Prop, (∀ h, Wins p ro (b h)) ∧
      ∀ u, ∃ h, Contains (b h) (source u) := by
  constructor
  · rintro ⟨encode,S,c,ok⟩
    have cover := (cover_iff _ _ _ S).mp ⟨c,ok⟩
    have blocks := (signals p (delivered source encode) ro).mp ⟨S,cover⟩
    exact ⟨fun h => Classical.choose (blocks h),
      fun h => (Classical.choose_spec (blocks h)).1,
      fun u => ⟨encode u,fun x hx =>
        (Classical.choose_spec (blocks (encode u))).2 x ⟨u,rfl,hx⟩⟩⟩
  · rintro ⟨b,win,allocation⟩
    let enc := fun u => Classical.choose (allocation u)
    have all : ∀ h, ∃ d, Wins p ro d ∧ Contains d (delivered source enc h) := by
      intro h
      refine ⟨b h,win h,?_⟩
      rintro x ⟨u,rfl,hx⟩
      exact Classical.choose_spec (allocation u) x hx
    obtain ⟨S,cv⟩ := (signals p _ ro).mpr all
    obtain ⟨c,safe⟩ := (cover_iff _ _ _ _).mpr cv
    exact ⟨enc,S,c,safe⟩

#print axioms protocol
#print axioms messages
end Interface
