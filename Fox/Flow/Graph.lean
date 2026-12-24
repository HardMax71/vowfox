import Fox.Flow.CTL

namespace Fox.Graph

-- Rows contain successful batches only. CTL adds stuttering at sinks later.
abbrev Step (α : Type) := α → Except String (List α)

def row (g : CTL.Graph) (i : Nat) := g[i]?.getD []

def targets {α} (nodes : List α) (g : CTL.Graph) (i : Nat) :=
  (row g i).filterMap fun j => nodes[j]?

-- Flow.explore prepends each new destination. A row without duplicate
-- targets therefore normally matches in reverse. Keep both linear checks
-- and handle arbitrary ordering or repeated destinations by membership.
private def sameTargets {α} [DecidableEq α] (ys actual : List α) : Bool :=
  decide (ys = actual.reverse) || decide (ys = actual) ||
    (ys.all (fun y => decide (y ∈ actual)) && actual.all (fun y => decide (y ∈ ys)))

private theorem sameTargets_iff {α} [DecidableEq α] {ys actual : List α} :
    sameTargets ys actual ↔ ∀ y, y ∈ ys ↔ y ∈ actual := by
  simp only [sameTargets, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ((rfl | rfl) | both) y
    · exact List.mem_reverse
    · exact Iff.rfl
    · exact ⟨both.1 y, both.2 y⟩
  · intro eq
    exact .inr ⟨fun y => (eq y).mp, fun y => (eq y).mpr⟩

private def checkEdges {α} [DecidableEq α] (step : Step α) (nodes : List α)
    (x : α) (js : List Nat) : Bool :=
  match step x with
  | .error _ => false
  | .ok ys => sameTargets ys (js.filterMap fun j => nodes[j]?)

def checkRow {α} [DecidableEq α] (step : Step α) (nodes : List α)
    (g : CTL.Graph) (i : Nat) : Bool :=
  nodes[i]?.any fun x => checkEdges step nodes x (row g i)

def check {α} [DecidableEq α] (start : α) (step : Step α) (nodes : List α)
    (g : CTL.Graph) : Bool :=
  decide (nodes[0]? = some start) && nodes.length == g.length &&
    -- Walk source nodes and rows once instead of indexing two lists per row.
    (nodes.zip g).all (fun (x,js) => checkEdges step nodes x js && js.all (· < nodes.length)) &&
    (List.range nodes.length).all (fun i =>
      i == 0 || (g.take i).any (fun js => js.contains i))

inductive Reached {α} (start : α) (step : Step α) : α → Prop where
  | initial : Reached start step start
  | next {x ys y} : Reached start step x → step x = .ok ys → y ∈ ys → Reached start step y

structure Exact {α} (start : α) (step : Step α) (nodes : List α) (g : CTL.Graph) : Prop where
  initial : nodes[0]? = some start
  size : nodes.length = g.length
  edges : ∀ i x, nodes[i]? = some x → ∃ ys, step x = .ok ys ∧
    (∀ j ∈ row g i, j < nodes.length) ∧
    ∀ y, y ∈ ys ↔ ∃ j ∈ row g i, nodes[j]? = some y
  reachable : ∀ x, Reached start step x ↔ x ∈ nodes

theorem check_sound {α} [DecidableEq α] {start : α} {step nodes g}
    (h : check start step nodes g) : Exact start step nodes g := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,Bool.or_eq_true,List.any_eq_true,List.contains_iff_mem] at h
  obtain ⟨⟨⟨init,size⟩,rows⟩,parents⟩ := h
  have edges : ∀ i x, nodes[i]? = some x → ∃ ys, step x = .ok ys ∧
      (∀ j ∈ row g i, j < nodes.length) ∧
      ∀ y, y ∈ ys ↔ ∃ j ∈ row g i, nodes[j]? = some y := by
    intro i x hx
    have hi : i < g.length := size ▸ (List.getElem?_eq_some_iff.mp hx).choose
    have hg : g[i]? = some (row g i) := by simp [row,List.getElem?_eq_getElem hi]
    have r := rows (x,row g i) (List.mem_of_getElem?
      (List.getElem?_zip_eq_some.mpr ⟨hx,hg⟩))
    obtain ⟨ok,valid⟩ := r
    cases eq : step x with
    | error => simp [checkEdges,eq] at ok
    | ok ys =>
      simp only [checkEdges,eq,sameTargets_iff,List.mem_filterMap] at ok
      exact ⟨ys,rfl,valid,ok⟩
  refine ⟨init,size,edges,?_⟩
  intro x
  constructor
  · intro hx
    induction hx with
    | initial => exact List.mem_of_getElem? init
    | @next a ys y _ eq mem ih =>
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ih
      obtain ⟨zs,ok,_,same⟩ := edges i a hi
      rw [eq] at ok
      cases ok
      obtain ⟨j,_,hj⟩ := (same y).mp mem
      exact List.mem_of_getElem? hj
  · intro hx
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hx
    induction i using Nat.strongRecOn generalizing x with
    | ind i ih =>
      rcases parents i (List.getElem?_eq_some_iff.mp hi).choose with rfl | ⟨js,hj,edge⟩
      · rw [init] at hi
        cases hi
        exact .initial
      · obtain ⟨j,lt',rfl⟩ := List.mem_take_iff_getElem.mp hj
        have hj := (Nat.lt_min.mp lt').1
        have edge' : i ∈ row g j := by
          simpa [row,List.getElem?_eq_getElem (Nat.lt_min.mp lt').2] using edge
        have lt := Nat.lt_trans hj (List.getElem?_eq_some_iff.mp hi).choose
        have prev := List.getElem?_eq_getElem (l := nodes) lt
        obtain ⟨ys,ok,_,same⟩ := edges j _ prev
        exact .next (ih j hj _ (List.mem_of_getElem? prev) prev) ok ((same x).mpr ⟨i,edge',hi⟩)

end Fox.Graph
