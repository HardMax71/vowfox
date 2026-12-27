import Fox.History.Cycle.Edits

/- An integer component of an exchange key can bound the number of sends
   and separate every pair of requests. The candidate is only a guess.
   Check its value on the actual emitted records of every transition. -/
namespace Fox.History.Cycle
open Expr

structure Attempt where
  key : String
  typeName : String
  low : Nat
  capacity : Nat

def attempt (m : Program) (c : Correlation) : Option Attempt := do
  let fields ← m.sinks.lookup c.send
  c.keys.findSome? fun key => do
    let ty ← fields.lookup key
    let .number lo hi ← m.types.lookup ty | none
    return ⟨key,ty,lo,hi + 1 - lo⟩

namespace Attempt

-- While pending, the field holds the last number issued. Between
-- requests it holds the next available one. A terminal stage may
-- discard the counter, in which case we charge the whole allowance.
def spent (a : Attempt) (m : Program) (c : Correlation) (s : String) : Expr := Id.run do
  if s == "fresh" then return .num 0
  let fields := (schema m s).filter (·.2 == a.typeName)
  let some (name,_) := (fields.find? (·.1 == a.key)).or fields.head?
    | return .num a.capacity
  let offset := if c.pending.contains s then 1 else 0
  return .op "+" (.op "-" (.var ("state_" ++ name)) (.num a.low)) (.num offset)

def number (a : Attempt) (w : Record) :=
  op "+" (op "-" (field w a.key) (.num a.low)) (.num 1)

private def interval (a : Attempt) (before after : Expr) : List Record → Expr
  | [] => op "<=" before after
  | [w] => conj (op "<" before (a.number w)) (op "<=" (a.number w) after)
  | _ => no

def check (a : Attempt) (m : Program) (c : Correlation) (e : Effect) : Query :=
  let before := a.spent m c e.src
  let next := a.spent m c e.dst
  let after := replaceFields "state" e.target.fields next
  let test := conj (op "<=" after (.num a.capacity))
    (a.interval before after (sent c.send e.work))
  if closed e.target next then
    certify (c.name ++ ": attempt order on " ++ e.src ++ " / " ++ e.event) e.guard test
  else impossible ("missing counter field in " ++ e.dst)

private def value (a : Attempt) (w : Record) := (a.number w).val []

private structure Issued (a : Attempt) (c : Correlation) (ws : List Record) (n : Int) : Prop where
  length : (ws.length : Int) ≤ n
  upper : ∀ w ∈ ws, a.value w ≤ n
  distinct : ws.Pairwise (Different c)

private theorem le_holds (x y : Expr) (ρ) : (op "<=" x y).Holds ρ ↔ x.val ρ ≤ y.val ρ := by
  simp [Holds,val]
private theorem lt_holds (x y : Expr) (ρ) : (op "<" x y).Holds ρ ↔ x.val ρ < y.val ρ := by
  simp [Holds,val]

private theorem append {a : Attempt} {c : Correlation} {ws n next ρ extra}
    (prior : a.Issued c ws n) (key : a.key ∈ c.keys)
    (ok : (a.interval (.num n) next extra).Holds ρ) :
    a.Issued c (ws ++ extra.map (·.evaluate ρ)) (next.val ρ) := by
  cases extra with
  | nil =>
    simp only [interval,le_holds,val] at ok
    simp only [List.map_nil,List.append_nil]
    exact ⟨Int.le_trans prior.length ok,fun w hw => Int.le_trans (prior.upper w hw) ok,prior.distinct⟩
  | cons w rest =>
    cases rest with
    | cons => exact (no_fails _ ok).elim
    | nil =>
      have eq : a.value (w.evaluate ρ) = (a.number w).val ρ := by
        simp only [value,number,val,field_evaluate]
      simp only [interval,conj_holds] at ok
      have lo : n < a.value (w.evaluate ρ) := by rw [eq]; simpa [le_holds,lt_holds,val] using ok.1
      have hi : a.value (w.evaluate ρ) ≤ next.val ρ := by rw [eq]; simpa [le_holds,lt_holds,val] using ok.2
      simp only [List.map_cons,List.map_nil]
      constructor
      · have := prior.length
        simp only [List.length_append,List.length_cons,List.length_nil]
        omega
      · intro v hv
        rcases List.mem_append.mp hv with h | h
        · exact Int.le_trans (prior.upper v h) (Int.le_trans (Int.le_of_lt lo) hi)
        · rwa [List.mem_singleton.mp h]
      · refine List.pairwise_append.mpr ⟨prior.distinct,by simp,?_⟩
        intro v hv x hx same
        have h := same _ key
        rw [List.mem_singleton.mp hx] at h
        have lt := Int.lt_of_le_of_lt (prior.upper v hv) lo
        simp only [value,number,val,h,Int.lt_irrefl] at lt

private theorem step {a : Attempt} {m c e ρ}
    (checked : (a.check m c e).Valid) (guard : e.guard.Holds ρ)
    (tail : Assignment) :
    let n := (a.spent m c e.src).val ρ
    let after := (a.spent m c e.dst).val ((e.target.evaluate ρ).assignment "state" ++ tail)
    after ≤ a.capacity ∧ (a.interval (.num n) (.num after) (sent c.send e.work)).Holds ρ := by
  dsimp only [check] at checked
  split at checked
  case isFalse => exact (impossible_invalid _ checked).elim
  rename_i closedNext
  obtain ⟨bounded,intervalOk⟩ := (conj_holds ..).mp (certify_ok checked guard)
  have update : (replaceFields "state" e.target.fields (a.spent m c e.dst)).val ρ =
      (a.spent m c e.dst).val ((e.target.evaluate ρ).assignment "state" ++ tail) := by
    rw [suffix_independent closedNext tail ρ ρ]
    simp [replaceFields,subst_preserves_semantics,Record.assignment,Record.evaluate,
      Function.comp_def,val]
  constructor
  · simpa [le_holds,lt_holds,val,update] using bounded
  · cases h : sent c.send e.work with
    | nil => simpa [h,interval,le_holds,val,update] using intervalOk
    | cons w ws =>
      cases ws <;> simp only [h,interval,conj_holds] at intervalOk ⊢ <;>
        simpa [le_holds,lt_holds,val,update] using intervalOk

theorem sound {a : Attempt} {m c l}
    (key : a.key ∈ c.keys)
    (checks : AllSatisfied ((commitsOf m).map (a.check m c))) (reach : Seen m false l) :
    (sent c.send l.work).length ≤ a.capacity ∧ (sent c.send l.work).Pairwise (Different c) := by
  suffices ∀ tail, let n := (a.spent m c l.state.tag).val (l.state.assignment "state" ++ tail)
                   n ≤ a.capacity ∧ a.Issued c (sent c.send l.work) n by
    obtain ⟨le,ok⟩ := this []
    exact ⟨by have := ok.length; omega,ok.distinct⟩
  induction reach with
  | fresh =>
    intro tail
    exact ⟨Int.natCast_nonneg _,by constructor <;> simp [spent,sent,val]⟩
  | @next l t _ move ih =>
    intro tail
    cases move with
    | adjust h | undo h => contradiction
    | commit act =>
      obtain ⟨e,mv,he,rest,guard,state,work⟩ := moves act
      obtain ⟨cap,inc⟩ := step (AllSatisfied.map.mp checks _ he) guard tail
      rw [mv.2.1] at inc
      rw [state,work]
      have merge : ∀ xs ys, sent c.send (xs ++ ys) = sent c.send xs ++ sent c.send ys :=
        fun _ _ => List.filter_append _ _
      rw [merge,sent_evaluate]
      exact ⟨cap,append (ih rest).2 key inc⟩

end Attempt

theorem attempt_key {m c a} (found : attempt m c = some a) : a.key ∈ c.keys := by
  unfold attempt at found
  cases h : m.sinks.lookup c.send with
  | none => simp [h] at found
  | some fields =>
    simp only [h,Bind.bind,Option.bind] at found
    obtain ⟨key,hk,eq⟩ := List.exists_of_findSome?_eq_some found
    revert eq
    simp only [Pure.pure]
    split <;> try simp
    split <;> try simp
    split <;> simp
    rintro rfl
    exact hk

end Fox.History.Cycle
