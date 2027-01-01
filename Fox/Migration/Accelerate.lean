import Fox.Migration.Iteration
import Fox.Migration.Timing

/- Search one counted run of the same ordinary call before expiry.
   Prefix and suffix use the ordinary path explorer. Only the diagnostic
   proposal uses a bounded view of the stack. Replay sees every frame. -/
namespace Fox.Migration.Accelerate
open Fox.History Fox.Equivalence Expr Preimage Iteration

def maxCalls := 512
-- Replies include the entire stack at every step.
def maxReversible := 64

structure Span where
  slot : Nat
  body : Expr
  limit : Nat
  -- Only irreversible translations can start or extend a pair.
  motion : Option (List Int × List Int)

def expand (w : Distinguish.Word) (slot n : Nat) : Option Distinguish.Word := do
  let step ← w[slot]?
  guard (2 ≤ n ∧ w.length - 1 + n ≤ maxCalls)
  return w.take slot ++ List.replicate n step ++ w.drop (slot+1)

theorem expanded_length {w slot n xs} (ok : expand w slot n = some xs) :
    xs.length = w.length - 1 + n ∧ xs.length ≤ maxCalls := by
  unfold expand at ok
  cases h : w[slot]? with
  | none => simp [h] at ok
  | some e =>
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h
    by_cases b : 2 ≤ n ∧ w.length - 1 + n ≤ maxCalls
    · simp [h,guard,b] at ok
      subst xs
      simp only [List.length_append,List.length_take,List.length_replicate,List.length_drop]
      omega
    · simp [h,guard,b,failure,Alternative.failure] at ok

private structure Translation where
  tag : String
  fields : Table (Expr × Int)

private def translation (s : Record) (r : Rule) : Option Translation := do
  let .commit t _ := r.result | none
  guard (s.tag == t.tag && s.fields.map Prod.fst == t.fields.map Prod.fst)
  let fields ← (s.fields.zip t.fields).mapM fun ((k,x),(_,y)) => do
    return (k,x,← shift k y)
  return ⟨s.tag,fields⟩

private def Translation.moving (t : Translation) := t.fields.any (·.2.2 != 0)

private def Translation.image (t : Translation) (i : Expr) : Record :=
  ⟨t.tag,t.fields.map fun (k,x,d) =>
    (k,if d == 0 then x else op .add x (op .mul i (num d)))⟩

private def Translation.frame (t : Translation) (saved : Nat) (k : Expr) : Ordinary.State :=
  ⟨t.image k, (List.range saved).map fun (j : Nat) => t.image (op .sub k (num (j+1)))⟩

private def path (p : Paths.Node) (s : Record) : History.Path :=
  {state := s,events := p.events.map Prod.snd}

private def candidate (c : Change) (p : Paths.Node) (name : String) (saved cap : Nat) (k : Expr)
    (l r : Translation) (a b : Preimage.Arm) : Option (Span × Paths.Node) := do
  let body := conj (joint yes a b) (agrees c a.answer b.answer)
  let first := test (instanceAt body (.num 0))
  guard (first != no)
  let last := instanceAt body (op .sub k (num 1))
  let bounds := conj (op (.cmp .ge) k (num (max 2 saved))) (op (.cmp .le) k (num cap))
  let condition := conj p.condition (conj bounds (conj first last))
  guard (nodes condition ≤ expressionLimit)
  let left := l.frame saved k
  let right := r.frame saved k
  guard ((path p left.current).excess.isNone && (path p right.current).excess.isNone)
  let events := p.events ++ [(p.age,name)]
  let motion := if saved > 0 then none else
    some (l.fields.map (·.2.2), r.fields.map (·.2.2))
  return (⟨p.events.length,body,cap,motion⟩,{p with left,right,events,condition})

def seeds (m n : Program) (c : Change) (p : Paths.Node) (steps limit : Nat)
    (k : Expr := count) (gap : Nat := 0) :
    Array (Span × Paths.Node) := Id.run do
  let mut out := #[]
  let timer := m.timers.lookup p.left.current.tag
  if p.events.length + 2 > steps || timer.any (p.age > ·) ||
      timer != n.timers.lookup p.right.current.tag then return out
  for x in routes m (path p p.left.current) do
    if out.size ≥ limit then break
    let name := x.event
    if name == "after" then continue
    let some y := n.routes.find? (fun y => y.state == p.right.current.tag && y.event == name)
      | continue
    if x.reversible != y.reversible then continue
    let saved := if x.reversible then steps - p.events.length - 1 else 0
    let room := if x.reversible then maxReversible else maxCalls - p.events.length - 1
    let cap := Timing.limit gap p.age room timer
    if cap < max 2 saved then continue
    for u in x.rules do
      if out.size ≥ limit then break
      let some l := translation p.left.current u | continue
      let a := specialise m (path p (l.image index)) name x.domain u
      for v in y.rules do
        if out.size ≥ limit then break
        let some r := translation p.right.current v | continue
        if !l.moving && !r.moving then continue
        let b := specialise n (path p (r.image index)) name y.domain v
        if let some pair := candidate c p name saved cap k l r a b then out := out.push pair
  return out

end Fox.Migration.Accelerate
