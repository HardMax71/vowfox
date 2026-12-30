import ClockModel

/- An alternative to the full release certificate. The finite checker uses
   the actual v0.2.0 parser, derivation checker, compiler and interpreter.
   Its soundness proof is independent of the method used to run the check. -/
namespace FlatReplay
open Fox ClockModel

def ids : Phase → Array Nat
  | .A => #[0,1,5,9,14,19,24,29,34,39,44,49,54,59,64,69,74,79,84,89]
  | .B => #[8,12,17,22,27,32,37,42,47,52,57,62,67,72,77,82,87,92,97,99]
  | .I => #[4,7,11,16,21,26,31,36,41,46,51,56,61,66,71,76,81,86,91,96]
  | .F => #[3,6,10,15,20,25,30,35,40,45,50,55,60,65,70,75,80,85,90,95]
  | .G => #[13,18,23,28,33,38,43,48,53,58,63,68,73,78,83,88,93,98,100,101]

def flat : State → Record
  | .met => bare "S2"
  | .miss => bare "S94"
  | .live p n => bare ("S" ++ toString ((ids p)[19-n.val]?.getD 102))

def phases : List Phase := [.A,.B,.I,.F,.G]
def inputs : List Request := [.day,.determine,.info,.fee,.infoReply,.feeReply]
def states : List State := [.met,.miss] ++
    phases.flatMap (fun p => (List.finRange 20).map (.live p))

def rows (p : Program) (s : State) (x : Record) : Bool :=
  inputs.all (fun e => decide ((decideStep p x (port e)).toOption = some (answer flat s e)))

def check (src : String) : Bool :=
  match Parser.parse src with
  | .error _ => false
  | .ok t =>
    match Source.exampleProgram [t] with
    | .error _ => false
    | .ok p => Parser.acceptsFiles [src.splitOn "\n"] [t] &&
        rows p initial (bare "fresh") && states.all (fun s => rows p s (flat s))

theorem allStates (s : State) : s ∈ states := by
  cases s with
  | met | miss => simp [states]
  | live p n =>
    have hp : p ∈ phases := by cases p <;> simp [phases]
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨n,by simp,rfl⟩⟩

def ResultFor (src : String) :=
  ∃ t p, Parser.parse src = .ok t ∧ Parser.DerivedFiles [src.splitOn "\n"] [t] ∧
    Source.exampleProgram [t] = .ok p ∧
    ∀ s x, represents flat s x → ∀ es : List Request,
      run p x (es.map port) = .ok (expected flat s es)

theorem sound (src : String) (verified : check src = true) : ResultFor src := by
  unfold check at verified
  split at verified
  · contradiction
  next t parse =>
    split at verified
    · contradiction
    next p compiled =>
      rw [Bool.and_eq_true, Bool.and_eq_true] at verified
      obtain ⟨⟨derivation,start⟩,regular⟩ := verified
      refine ⟨t,p,parse,Parser.derives_files derivation,compiled,?_⟩
      intro s x h es
      induction es generalizing x s with
      | nil => rfl
      | cons e es ih =>
        have ok : rows p s x = true := by
          rcases h with rfl | ⟨rfl,rfl⟩
          · exact List.all_eq_true.mp regular _ (allStates s)
          · exact start
        have hm : e ∈ inputs := by cases e <;> simp [inputs]
        have eq : decideStep p x (port e) = .ok (answer flat s e) := by
          have test := of_decide_eq_true (List.all_eq_true.mp ok e hm)
          cases hx : decideStep p x (port e) <;> simp [hx,Except.toOption] at test ⊢
          exact test
        rw [List.map_cons, run, eq]
        simp only [Except.bind,Bind.bind,ih _ _ (preserves flat s x h e),expected,Pure.pure,Except.pure]

#print axioms sound
end FlatReplay
