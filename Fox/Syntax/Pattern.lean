import Fox.Syntax.Grammar

namespace Fox.Parser

abbrev Match := List String → List (List String)

private def repeatMatch (f : Match) : Nat → Match
  | 0, xs => [xs]
  | fuel+1, xs =>
    xs :: (f xs).flatMap fun ys =>
      if ys.length < xs.length then repeatMatch f fuel ys else []

-- Match the immediate child symbols of one production. References to
-- nonterminals are atomic here, so recursive grammar rules cannot loop.
def matchSymbols : Pattern → Match
  | .sym name => fun xs => if xs.head? == some name then [xs.drop 1] else []
  | .group p => matchSymbols p
  | .opt p => fun xs => xs :: matchSymbols p xs
  | .many p => fun xs => repeatMatch (matchSymbols p) xs.length xs
  | .seq p q => fun xs => (matchSymbols p xs).flatMap (matchSymbols q)
  | .alt p q => fun xs => matchSymbols p xs ++ matchSymbols q xs
  | .plus p => fun xs => (matchSymbols p xs).flatMap fun ys =>
      repeatMatch (matchSymbols p) ys.length ys

abbrev Language := List String → Prop

inductive Star (L : Language) : Language where
  | nil : Star L []
  | cons {x y} : L x → Star L y → Star L (x ++ y)

def Cat (L R : Language) : Language :=
  fun w => ∃ a b, L a ∧ R b ∧ w = a ++ b

def denotes : Pattern → Language
  | .sym s => fun w => w = [s]
  | .group p => denotes p
  | .seq p q => Cat (denotes p) (denotes q)
  | .alt p q => fun w => denotes p w ∨ denotes q w
  | .opt p => fun w => w = [] ∨ denotes p w
  | .many p => Star (denotes p)
  | .plus p => Cat (denotes p) (Star (denotes p))

def Recognizes (f : Match) (L : Language) :=
  ∀ xs ys, ys ∈ f xs ↔ ∃ w, L w ∧ xs = w ++ ys

private theorem concatenate {f g L R} (p : Recognizes f L) (q : Recognizes g R) :
    Recognizes (fun xs => (f xs).flatMap g) (Cat L R) := by
  intro xs ys
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨mid,hm,hy⟩
    obtain ⟨a,ha,rfl⟩ := (p _ _).mp hm
    obtain ⟨b,hb,rfl⟩ := (q _ _).mp hy
    exact ⟨a ++ b,⟨a,b,ha,hb,rfl⟩,(List.append_assoc ..).symm⟩
  · rintro ⟨_,⟨a,b,ha,hb,rfl⟩,rfl⟩
    exact ⟨b ++ ys,(p _ _).mpr ⟨a,ha,List.append_assoc ..⟩,(q _ _).mpr ⟨b,hb,rfl⟩⟩

private theorem repeat_correct {f L} (p : Recognizes f L) :
    Recognizes (fun xs => repeatMatch f xs.length xs) (Star L) := by
  intro xs ys
  constructor

  · change ys ∈ repeatMatch f xs.length xs → _
    generalize xs.length = n
    induction n generalizing xs with
    | zero => simp [repeatMatch]; intro eq; exact ⟨[],.nil,eq.symm⟩
    | succ n ih =>
      rw [repeatMatch]
      intro mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact ⟨[],.nil,rfl⟩
      obtain ⟨mid,hmid,tail⟩ := List.mem_flatMap.mp rest
      obtain ⟨a,ha,eq⟩ := (p _ _).mp hmid
      split at tail
      · obtain ⟨b,hb,rfl⟩ := ih mid tail
        exact ⟨a ++ b,.cons ha hb,eq.trans (List.append_assoc ..).symm⟩
      · contradiction
  · rintro ⟨w,hw,rfl⟩
    suffices ∀ fuel, w.length ≤ fuel → ys ∈ repeatMatch f fuel (w ++ ys) from
      this _ (by simp)
    induction hw with
    | nil =>
      intro fuel _
      cases fuel <;> simp [repeatMatch]
    | @cons a b ha _ ih =>
      intro fuel le
      cases a with
      | nil => exact ih fuel le
      | cons x a =>
        simp only [List.length_append,List.length_cons] at le
        cases fuel with
        | zero => omega
        | succ k =>
          rw [repeatMatch]
          refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨b ++ ys,
            (p _ _).mpr ⟨x :: a,ha,List.append_assoc ..⟩,?_⟩)
          rw [ite_eq_left (by simp only [List.length_append,List.length_cons]; omega)]
          exact ih k (by omega)

theorem recognizes (p : Pattern) : Recognizes (matchSymbols p) (denotes p) := by
  induction p with
  | sym s =>
    intro xs ys
    cases xs with
    | nil => simp [matchSymbols,denotes]
    | cons x xs =>
      by_cases h : x = s <;> simp [matchSymbols,denotes,h]
      exact eq_comm
  | group p hp => exact hp
  | seq p q hp hq => exact concatenate hp hq
  | alt p q hp hq =>
    intro xs ys
    simp [matchSymbols,denotes,hp xs ys,hq xs ys,or_and_right,exists_or]
  | opt p hp =>
    intro xs ys
    simp [matchSymbols,denotes,hp xs ys,or_and_right,exists_or,eq_comm]
  | many p hp => exact repeat_correct hp
  | plus p hp => exact concatenate hp (repeat_correct hp)

theorem matches_iff (p : Pattern) (w : List String) :
    (matchSymbols p w).any List.isEmpty ↔ denotes p w := by
  simp [recognizes p w []]

end Fox.Parser
