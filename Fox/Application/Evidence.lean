import Fox.Application.Placement

namespace Fox.Placement

open Flow.Zone

structure Window where
  low : Nat
  high : Nat
  deriving Inhabited

structure Link where
  earlier : Nat
  later : Nat
  gap : Nat
  limit : Option Nat

structure Evidence where
  ids : List Nat
  window : Nat → Window
  links : List Link
  index : Std.HashSet (Nat × Nat)
  accurate : index = Std.HashSet.ofList (links.map fun l => (l.earlier,l.later))

namespace Evidence

def ofLinks (ids : List Nat) (window : Nat → Window) (links : List Link) : Evidence :=
  ⟨ids,window,links,_,rfl⟩

def bounds (e : Evidence) (v : Valuation) :=
  (∀ i ∈ e.ids, (e.window i).low ≤ v i - v 0 ∧ v i - v 0 ≤ (e.window i).high) ∧
  (∀ l ∈ e.links, l.gap ≤ v l.later - v l.earlier ∧
    ∀ k ∈ l.limit, v l.later - v l.earlier ≤ k)

private def edges (l : Link) : Matrix :=
  ⟨l.earlier,l.later,-(l.gap : Int)⟩ ::
    (l.limit.toList.map fun (k : Nat) => ⟨l.later,l.earlier,k⟩)

def compile (e : Evidence) : Matrix :=
  (e.ids.flatMap fun i => [⟨i,0,(e.window i).high⟩,⟨0,i,-((e.window i).low : Int)⟩]) ++
    e.links.flatMap edges

theorem compile_iff (e : Evidence) (v : Valuation) :
    Sat e.compile v ↔ e.bounds v := by
  rw [compile,sat_append]
  simp only [bounds,Sat,List.forall_mem_flatMap,List.forall_mem_cons,
    Bound.holds,edges,List.forall_mem_map,
    Option.mem_toList]
  apply and_congr
  · exact forall_congr' fun i => forall_congr' fun _ => by simp; omega
  · exact forall_congr' fun l => forall_congr' fun _ => and_congr (by omega) Iff.rfl

def explicit (e : Evidence) : Before := fun i j =>
  e.links.any fun l => l.earlier == i && l.later == j

-- Probe the same links many times in a long or dense history. Keep
-- their list as the specification of the order tested on a witness.
def indexed (e : Evidence) : Before :=
  fun i j => e.index.contains (i,j)

theorem indexed_eq (e : Evidence) : e.indexed = e.explicit := by
  funext i j
  apply Bool.eq_iff_iff.mpr
  simp [indexed,e.accurate,explicit,List.mem_map,List.any_eq_true]

-- A strict separation can rule out a head before we visit its cells.
-- Touching windows still admit both orders at their common endpoint.
def pre (e : Evidence) : Before :=
  let check := e.indexed
  fun i j => (e.window i).high < (e.window j).low || check i j

theorem order_iff (e : Evidence) {v ys} (ok : e.bounds v)
    (sub : ∀ i ∈ ys, i ∈ e.ids) :
    ordered e.pre v ys ↔ ordered e.explicit v ys := by
  induction ys with
  | nil => rfl
  | cons i ys ih =>
    rw [ordered,ordered,ih (fun _ m => sub _ (List.mem_cons_of_mem _ m))]
    apply and_congr_left'
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    have := ok.1 _ (sub i List.mem_cons_self)
    have := ok.1 _ (sub j (List.mem_cons_of_mem i hj))
    simp only [pre,indexed_eq,Bool.or_eq_false_iff,decide_eq_false_iff_not]
    grind

end Evidence
end Fox.Placement
