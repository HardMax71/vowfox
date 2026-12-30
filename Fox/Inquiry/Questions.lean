import Std

/- A question is answered once on a specified hypothetical input. Asking
   does not advance a live case. No distribution or policy prior is used. -/
namespace Fox.Inquiry

variable {H Q R : Type}

/-- The investigator can stop or choose a new question after any answer. -/
inductive Tree (Q R D : Type) where
  | leaf : D → Tree Q R D
  | ask : Q → (R → Tree Q R D) → Tree Q R D

def Tree.run {D : Type} (reply : Q → R) : Tree Q R D → D
  | .leaf d => d
  | .ask q k => (k (reply q)).run reply

theorem blind {D : Type} (a b : Q → R) (t : Tree Q R D)
    (same : ∀ q, a q = b q) : t.run a = t.run b := by
  induction t with
  | leaf => rfl
  | ask q _ ih => simp only [Tree.run,same,ih]

private def read {D : Type} : List Q → (List R → D) → Tree Q R D
  | [], k => .leaf (k [])
  | x :: rest, k => .ask x fun r => read rest fun rs => k (r::rs)

/-- At every leaf a choice has to work in *all* worlds with that signature.
    The converse is for finite, non-destructive, truthful experiments. -/
theorem sufficient {D : Type} (respond : H → Q → R) (goal : H → D → Prop)
    (tests : List Q) (select : List R → D)
    (works : ∀ h, goal h (select (tests.map (respond h)))) :
    ∃ t : Tree Q R D, ∀ h, goal h (t.run (respond h)) := by
  have exactRead (xs : List Q) (f : List R → D) (h : H) :
      (read xs f).run (respond h) = f (xs.map (respond h)) := by
    induction xs generalizing f with
    | nil => rfl
    | cons x xs ih => simp only [read, Tree.run, ih, List.map_cons]
  exact ⟨read tests select,fun h => by rw [exactRead]; exact works h⟩

-- Use a vector of *answer classes* per question. Indexing begins at zero.
abbrev Group := List Nat
abbrev Column := Array Nat

def partition (column : Column) (hs : Group) : List Group :=
  ((hs.map (fun h => column[h]!)).eraseDups).map fun a => hs.filter fun h => column[h]! == a

private def subsets (xs : Group) : List Group :=
  xs.foldr (fun x rest => rest ++ rest.map (x :: ·)) [[]]

structure Choice where
  depth : Nat := 0
  question : Option Nat := none
  deriving Inhabited, Repr

abbrev Plan := Std.HashMap Group Choice

-- Iterate in order of increasing subset size. A split has only proper
-- subgroups. A terminal group may contain several indistinguishable files.
def plan (columns : Array Column) (hs : Group) : Plan := Id.run do
  let mut table : Plan := {}
  for group in (subsets hs).mergeSort (fun a b => a.length ≤ b.length) do
    let mut best : Choice := {}
    for c in columns, i in [:columns.size] do
      let parts := partition c group
      if parts.length < 2 then continue
      let worst := parts.foldl (fun d part => max d table[part]!.depth) 0
      if best.question.isNone || worst + 1 < best.depth then best := ⟨worst+1,some i⟩
    table := table.insert group best
  return table

end Fox.Inquiry
