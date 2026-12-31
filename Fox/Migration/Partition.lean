import Fox.Migration.Guarded
import Fox.Migration.Restricted
import Fox.Migration.LiveStages

/- Choose a region for one live frame. It must include its undo stack and
   be closed under all old commits. The proof uses the same guarded map
   for every frame even when different cases justify different regions. -/
namespace Fox.Migration.Partition
open Fox.Equivalence Fox.Equivalence.Invariant Coordinates RouteMap

abbrev Plan := Table (Expr × Record)

def rows (p : Plan) : Representation.Rows := p.map fun (k,_,t) => (k,t)
def tpl (p : Plan) := Representation.forward (rows p)

def region (p : Plan) (k : String) : List Expr :=
  match p.lookup k with
  | none => [.no]
  | some (g,_) => if g = .yes then [] else [g]

private def alternatives (m : Program) (rs : Guarded.Rules) (k : String) :=
  Guarded.choices rs (source k ((m.states.lookup k).getD []))

-- Read only declared fields. On a well-formed record this is the same
-- conversion as select. The concrete frame is also checked on admission.
def image (m : Program) (rs : Guarded.Rules) (s : Record) :=
  (Guarded.results (alternatives m rs s.tag) (s.assignment "state")).headD s

theorem image_eq {m : Program} {rs} {s : Record} (canonical :
    (source s.tag ((m.states.lookup s.tag).getD [])).evaluate (s.assignment "state") = s) :
    image m rs s = Guarded.forward rs s := by
  unfold image alternatives Guarded.forward
  rw [Guarded.from_source,canonical]

def propose (m : Program) (rs : Guarded.Rules) (root : Ordinary.State) : Plan :=
  (LiveStages.discover m [root]).filterMap fun k => do
    let opts := alternatives m rs k
    let choice ← match (root.current :: root.stack).find? (·.tag == k) with
      | none => opts.head?
      | some r => opts.find? fun a => a.1.holds (r.assignment "state")
    return (k,choice)

private def routes (m : Program) := m.routes.map project

private def atPort (m : Program) (s e : String) :=
  (routes m).find? fun r => r.state == s && r.event == e

private def ports (m n : Program) := ((routes m ++ routes n).map Row.event).eraseDups

private def pairedAt (m n : Program) (p : Plan) (k e : String) :=
  match atPort m k e,atPort n (tpl p k).tag e with
  | none,none => true
  | some a,some b => Transport.compatibleOn (.every (region p k)) (tpl p) a b
  | _,_ => false

private def localTest (m n : Program) (rs : Guarded.Rules) (p : Plan) (k : String) :=
  Guarded.proves (alternatives m rs k) id (tpl p k) (.every (region p k)) &&
    decide (n.timers.lookup (tpl p k).tag = m.timers.lookup k) &&
    (ports m n).all (pairedAt m n p k)

def verify (m n : Program) (rs : Guarded.Rules) (p : Plan) :=
  Invariant.check (region p) m && decide (n.runtime.canUndo = m.runtime.canUndo) &&
    (p.map Prod.fst).all (localTest m n rs p)

def acceptsRoot (m : Program) (rs : Guarded.Rules) (p : Plan) (s : Ordinary.State) :=
  (s.current :: s.stack).all fun r =>
    accepts (region p) r && decide (Conversion.select rs r = [image m rs r])

variable {m n : Program} {rs : Guarded.Rules} {p : Plan}

private theorem here (ok : verify m n rs p) {s} (hs : Good (region p) s) :
    localTest m n rs p s.tag := by
  have all := (Bool.and_eq_true_iff.mp ok).2
  apply List.all_eq_true.mp all
  apply Classical.byContradiction
  intro absent
  have none : p.lookup s.tag = none := List.lookup_eq_none_iff.mpr fun x mem => by
    simp only [bne_iff_ne]
    exact fun eq => absent (List.mem_map.mpr ⟨_,mem,eq.symm⟩)
  have := hs []
  simp [region,none,Expr.every,Expr.conj,Expr.yes,Expr.no,Expr.Holds,Expr.val] at this

private theorem agrees (ok : verify m n rs p) {s} (hs : Good (region p) s) :
    image m rs s = Coordinates.apply (tpl p) s := by
  have proven := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (here ok hs)).1).1
  have valid := hs []
  rw [List.append_nil] at valid
  obtain ⟨t,one,eq⟩ := Guarded.unique proven id _ (beq_iff_eq.mpr valid) (fun _ => rfl)
  unfold image
  rw [one]
  exact eq

private theorem hit {a : Row} {k e : String} (ok : atPort m k e = some a) :
    a ∈ routes m ∧ a.state = k ∧ a.event = e := by
  exact ⟨List.mem_of_find?_eq_some ok,by simpa using List.find?_some ok⟩

private theorem paired (ok : verify m n rs p) {s} (hs : Good (region p) s) (e : String) :
    pairedAt m n p s.tag e := by
  by_cases mem : e ∈ ports m n
  · exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp (here ok hs)).2 _ mem
  unfold pairedAt
  cases a : atPort m s.tag e with
  | some x =>
    have h := hit a
    exact (mem (List.mem_eraseDups.mpr (List.mem_map.mpr
      ⟨x,List.mem_append_left _ h.1,h.2.2⟩))).elim
  | none =>
    cases b : atPort n (tpl p s.tag).tag e with
    | none => rfl
    | some x =>
      have h := hit b
      exact (mem (List.mem_eraseDups.mpr (List.mem_map.mpr
        ⟨x,List.mem_append_right _ h.1,h.2.2⟩))).elim

private theorem decision (ok : verify m n rs p) (s e : Record) (hs : Good (region p) s) :
    n.runtime.run (Coordinates.apply (tpl p) s) e =
      (m.runtime.run s e).map (Simulation.answer (Coordinates.apply (tpl p))) ∧
    n.runtime.reversible (Coordinates.apply (tpl p) s) e = m.runtime.reversible s e := by
  rw [execute,execute,reverse_flag,reverse_flag,← RouteMap.find,← RouteMap.find]
  have h := paired ok hs e.tag
  unfold pairedAt at h
  let t := Coordinates.apply (tpl p) s
  change (atPort n (tpl p s.tag).tag e.tag).bind
    (select (t.assignment "state" ++ e.assignment "event")) =
      ((atPort m s.tag e.tag).bind (select (s.assignment "state" ++ e.assignment "event"))).map
        (Simulation.answer (Coordinates.apply (tpl p))) ∧
    ((atPort n (tpl p s.tag).tag e.tag).map Row.reversible).getD false =
      ((atPort m s.tag e.tag).map Row.reversible).getD false
  cases a : atPort m s.tag e.tag <;> cases b : atPort n (tpl p s.tag).tag e.tag <;>
    rw [a,b] at h <;> try contradiction
  · exact ⟨rfl,rfl⟩
  · rename_i x y
    change Transport.compatibleOn (.every (region p s.tag)) (tpl p) x y = true at h
    refine ⟨Transport.rowOn h s e (hit a).2.1 (hs _),?_⟩
    simp only [Transport.compatibleOn,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1.1.1.2.2

private theorem closed (ok : verify m n rs p) : Invariant.check (region p) m :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1

private theorem law (ok : verify m n rs p) : Restricted.On (region p) m n (image m rs) where
  run s e hs := by
    rw [agrees ok hs,(decision ok s e hs).1]
    apply Option.map_congr
    intro a ha
    have result : decideStep m s e = .ok a := by
      change (decideStep m s e).toOption = some a at ha
      cases h : decideStep m s e <;> simp [h,Except.toOption] at ha
      exact congrArg Except.ok ha
    have good := stable (closed ok) hs result
    cases a with
    | reject => rfl
    | commit r ws =>
      have eq := agrees ok (s := r) good
      simp only [Simulation.answer,eq]
  rev s e hs := by rw [agrees ok hs,(decision ok s e hs).2]
  stage s t hs ht := by
    rw [agrees ok hs,agrees ok ht]
    exact RouteMap.eq_tag (FrameMap.injective ((rows p).map fun (k,r) => (k,r.tag))) s.tag t.tag
  undo := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  clock s hs := by
    rw [agrees ok hs]
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (here ok hs)).1).2

theorem safe (ok : verify m n rs p) {s} (root : acceptsRoot m rs p s) :
    FrameMap.Safe m.runtime n.runtime (image m rs) (fun _ => True) s := by
  apply Restricted.safe (closed ok) (law ok)
  have each := fun r (h : r ∈ s.current :: s.stack) =>
    accepts_sound (Bool.and_eq_true_iff.mp (List.all_eq_true.mp root r h)).1
  exact ⟨each _ List.mem_cons_self,fun _ h => each _ (List.mem_cons_of_mem _ h)⟩

-- Finite exploration can cross a branch point before it finds an
-- inductive region. Stop only at frames with the very same image map.
def frontier (m n : Program) (rs : Guarded.Rules) :
    FrameMap.Frontier m.runtime n.runtime (image m rs) where
  covers s :=
    let plan := propose m rs s
    verify m n rs plan && acceptsRoot m rs plan s
  sound s h := safe (p := propose m rs s) (Bool.and_eq_true_iff.mp h).1
    (Bool.and_eq_true_iff.mp h).2

-- Combine the two checks for an admitted frame. Every accessible undo
-- record is recovered, even if its value is absent from the current state.
theorem roundTrip (ok : Guarded.check m n rs) {s} (root : acceptsRoot m rs p s)
    (admitted : ∀ r ∈ s.current :: s.stack, Guarded.Admitted m r) :
    Simulation.frame (Coordinates.apply (Guarded.inverse m rs))
      (Simulation.frame (image m rs) s) = s := by
  let back := Coordinates.apply (Guarded.inverse m rs)
  have each (r) (mem : r ∈ s.current :: s.stack) : back (image m rs r) = r := by
    have direct := of_decide_eq_true (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp root r mem)).2
    have h := Guarded.sound ok (admitted r mem)
    have eq := List.cons.inj (direct.symm.trans h.1)
    rw [eq.1]
    exact h.2.1
  have stack : (s.stack.map (image m rs)).map back = s.stack := by
    rw [List.map_map]
    exact (List.map_congr_left (g := id)
      (fun r mem => each r (List.mem_cons_of_mem _ mem))).trans (List.map_id _)
  change (⟨back (image m rs s.current),(s.stack.map (image m rs)).map back⟩ : Ordinary.State) = s
  rw [stack,each _ List.mem_cons_self]

end Fox.Migration.Partition
