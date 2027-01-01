import Fox.Migration.FrameMap
import Fox.Equivalence.Alphabet

/- A conversion may split one state into several states or change its
   fields. The inverse must recover the entire private record, including
   records visible only through undo. Behaviour is checked separately. -/
namespace Fox.Migration.Conversion
open Fox.Equivalence

structure Rule where
  tag : String
  condition : Expr
  target : Record

def select (rules : List Rule) (r : Record) : List Record :=
  let env := r.assignment "state"
  if r.tag == "fresh" then [r] else
  let applicable := rules.filter (·.tag == r.tag)
  if applicable.isEmpty then [r] else
  (applicable.filter fun a => a.condition.holds env).map (·.target.evaluate env)

def records (m : Program) : List Record :=
  m.states.flatMap fun (tag,fs) =>
    (tuples (Ordinary.schema m fs)).map fun xs =>
      ⟨tag,fs.zipWith (fun field x => (field.1,Expr.num x)) xs⟩

theorem covers {m : Program} {tag fs xs} (state : (tag,fs) ∈ m.states)
    (ok : finite (Ordinary.schema m fs))
    (valid : Flow.Payload.valid (fun _ => true) (Ordinary.schema m fs) xs) :
    (⟨tag,fs.zipWith (fun field x => (field.1,Expr.num x)) xs⟩ : Record) ∈ records m :=
  List.mem_flatMap.mpr ⟨_,state,List.mem_map.mpr ⟨xs,(tuples_iff ok).mpr valid,rfl⟩⟩

abbrev Rows := List (Record × Record)
local instance : BEq Record := instBEqOfDecidableEq

def forward (rows : Rows) (r : Record) : Record := (rows.lookup r).getD r
def inverse (rows : Rows) (r : Record) : Record := ((rows.map Prod.swap).lookup r).getD r

def exactOn (rules : List Rule) (domain : List Record) (rows : Rows) : Bool :=
  domain.all fun r => decide (select rules r = [forward rows r] ∧ inverse rows (forward rows r) = r)

variable {rules : List Rule} {domain : List Record} {rows : Rows}

theorem unique (ok : exactOn rules domain rows) {r} (mem : r ∈ domain) :
    select rules r = [forward rows r] ∧ inverse rows (forward rows r) = r :=
  of_decide_eq_true (List.all_eq_true.mp ok _ mem)

theorem noCollapse (ok : exactOn rules domain rows) {r s} (hr : r ∈ domain) (hs : s ∈ domain)
    (same : forward rows r = forward rows s) : r = s :=
  (unique ok hr).2.symm.trans ((congrArg (inverse rows) same).trans (unique ok hs).2)

theorem restore {f g : Record → Record} {u : Ordinary.State}
    (each : ∀ r ∈ u.current :: u.stack, g (f r) = r) :
    Simulation.frame g (Simulation.frame f u) = u := by
  have stack : (u.stack.map f).map g = u.stack := by
    rw [List.map_map]
    exact (List.map_congr_left (g := id)
      (fun r h => each r (List.mem_cons_of_mem _ h))).trans (List.map_id _)
  simp [Simulation.frame,stack,each _ List.mem_cons_self]

theorem undo (ok : exactOn rules domain rows) (u : Ordinary.State)
    (mem : ∀ r ∈ u.current :: u.stack, r ∈ domain) :
    Simulation.frame (inverse rows) (Simulation.frame (forward rows) u) = u := by
  exact restore fun _ h => (unique ok (mem _ h)).2

end Fox.Migration.Conversion
