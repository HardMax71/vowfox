import Fox.Equivalence.Closure
import Fox.Portable.FlowCheckpoint

namespace Fox.Equivalence.Linked
open Flow
open Fox.Portable.Linked

deriving instance DecidableEq for Observation

abbrev Action := Nat × Delivery

-- Use all declared offers and current edit targets on either side.
-- The caller enumerates the full Cartesian products of accepted ports.
def moves (a b : Flow.Model) (accepted : List Delivery) (s : Population) : List Action :=
  letI : BEq Delivery := instBEqOfDecidableEq
  (List.range s.size).flatMap fun i =>
    (accepted ++ offered a s[i]! ++ offered b s[i]!).eraseDups.map (i,·)

theorem moves_iff {a b : Flow.Model} {es : List Delivery} {s : Population} {i e} :
    (i,e) ∈ moves a b es s ↔ i < s.size ∧
      (e ∈ es ∨ e ∈ offered a s[i]! ∨ e ∈ offered b s[i]!) := by
  letI : BEq Delivery := instBEqOfDecidableEq
  simp [moves,List.mem_eraseDups]

def quiet (m : Flow.Model) (c : Case) : Bool :=
  c.all fun (aliasName,slot) =>
    ((m.roles.lookup aliasName).get!.program.timers.lookup slot.state.tag).isNone

def ready (m : Flow.Model) (s : Population) :=
  (Host.lock m s).isNone && s.toList.all (quiet m)

def call (m : Flow.Model) (s : Population) (x : Input) : Option (Observation × Population) :=
  match attempt m s x with
  | (.ok o,t) => some (o,t)
  | _ => none

def graph (a b : Flow.Model) (size : Nat) (accepted : List Delivery) : Graph Population Action where
  start := initial a size
  valid s := ready a s && ready b s && s.size == size && decide (initial a size = initial b size)
  moves := moves a b accepted
  next s i := agree (call a s ⟨i.1,0,i.2⟩) (call b s ⟨i.1,0,i.2⟩)

private theorem still {m : Flow.Model} {c : Case} (ok : quiet m c) (dt : Nat) :
    Host.advance m c dt = c := by
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id c)
  rintro ⟨name,⟨⟨tag,f⟩,age,stack,credits⟩⟩ mem
  have h := List.all_eq_true.mp ok _ mem
  have none : ((m.roles.lookup name).get!.program.timers.lookup tag) = none :=
    Option.isNone_iff_eq_none.mp h
  simp [Host.tick,none]

theorem delay {m : Flow.Model} {s : Population} (ok : ready m s) (x : Input) :
    call m s x = call m s {x with delay := 0} := by
  obtain ⟨lock,all⟩ := Bool.and_eq_true_iff.mp ok
  have pending := Option.isNone_iff_eq_none.mp lock
  suffices h : submit m s x = submit m s {x with delay := 0} by
    unfold call attempt
    rw [h]
    rfl
  by_cases bound : x.index < s.size
  · have c := List.all_eq_true.mp all s[x.index]! (by simp [getElem!_pos s x.index bound])
    have atTime (t : Nat) : Host.atDelay m s[x.index]! t = s[x.index]! :=
      still c _
    simp only [submit,representative,pending,atTime,still c,Option.isSome_none,
      Bool.false_and]
  · simp [submit,Nat.le_of_not_gt bound]

-- An out-of-scope word is undefined. Every in-scope move has to give
-- a real reply (including a block) on both sides at every visited state.
def onMoves (a b : Flow.Model) (es : List Delivery) (m : Flow.Model) :
    Step Population Input Observation :=
  fun s x => if (moves a b es s).any (fun i => decide (i = (x.index,x.event))) then call m s x else none

theorem soundFrom {a b : Flow.Model} {n es states root}
    (ok : ((graph a b n es).rooted root).check states)
    (xs : List Input) :
    run (onMoves a b es a) root xs = run (onMoves a b es b) root xs := by
  obtain ⟨start,all⟩ := Graph.closed ok
  apply continuation (states := states) _ start
  intro s hs x
  obtain ⟨valid,closed⟩ := all s hs
  simp only [Graph.rooted,graph,Bool.and_eq_true] at valid
  unfold onMoves
  split
  · rename_i h
    simp only [List.any_eq_true,decide_eq_true_eq,exists_eq_right] at h
    obtain ⟨t,ht,eq⟩ := closed _ h
    obtain ⟨o,ha,hb⟩ := agreed (a := call a s {x with delay := 0})
      (b := call b s {x with delay := 0}) eq
    rw [delay valid.1.1.1,delay valid.1.1.2,ha,hb]
    exact ⟨rfl,fun _ _ h => by cases h; exact ht⟩
  · exact ⟨rfl,by simp⟩

theorem sound {a b : Flow.Model} {n es states} (ok : (graph a b n es).check states)
    (xs : List Input) :
    run (onMoves a b es a) (initial a n) xs = run (onMoves a b es b) (initial b n) xs := by
  obtain ⟨start,all⟩ := Graph.closed ok
  have same := of_decide_eq_true (Bool.and_eq_true_iff.mp (all _ start).1).2
  rw [← same]
  exact soundFrom (n := n) ok xs

end Fox.Equivalence.Linked
