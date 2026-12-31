import Fox.Migration.FrameMap
import Fox.Equivalence.Aligned
import Fox.History.Cycle.Drivers

/- Read the candidate program in the source coordinates. A missing state
   slot denotes zero in Expr.val. It must never fall through to a field of
   the same name in the previous record. Only event slots may pass through. -/
namespace Fox.Migration.Coordinates
open Fox.Equivalence

private def external (k : String) := k.toList.head? == some 'e'

private def slots (t : Record) : Values :=
  t.fields.map fun (k,x) => ("state_" ++ k,x)

def read (t : Record) (keepEvent : Bool) : Expr → Expr
  | .var k => ((slots t).lookup k).getD
      (if keepEvent && external k then .var k else .num 0)
  | .op op a b => .op op (read t keepEvent a) (read t keepEvent b)
  | .choose p a b => .choose (read t keepEvent p) (read t keepEvent a) (read t keepEvent b)
  | x => x

def put (t : Record) (keepEvent : Bool) (out : Record) : Record :=
  {out with fields := out.fields.map fun (k,x) => (k,read t keepEvent x)}

private theorem slots_lookup (t : Record) (ρ : Assignment) (k : String) :
    ((t.evaluate ρ).assignment "state").lookup k =
      ((slots t).lookup k).map (fun x => x.val ρ) := by
  obtain ⟨tag,fields⟩ := t
  induction fields with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨f,x⟩ := p
    simp only [show "state" ++ "_" = "state_" from rfl,slots,Record.assignment,Record.evaluate,List.map_cons,List.lookup_cons,Expr.val] at *
    cases k == "state_" ++ f <;> simp only [ih,Option.map_some]

def Tail (keep : Bool) (ρ tail : Assignment) :=
  ∀ k, tail.lookup k = if keep && external k then ρ.lookup k else none

private theorem empty (ρ : Assignment) : Tail false ρ [] := fun _ => rfl

theorem read_val {keep ρ tail} (h : Tail keep ρ tail) (t : Record) (e : Expr) :
    (read t keep e).val ρ = e.val ((t.evaluate ρ).assignment "state" ++ tail) := by
  induction e with
  | var k =>
    simp only [read,Expr.val,List.lookup_append,slots_lookup,h k]
    cases (slots t).lookup k <;> split <;> rfl
  | choose p a b hp ha hb => simp only [read,Expr.val,hp,ha,hb]
  | op op a b ha hb => simp only [read,Expr.val,ha,hb]
  | _ => rfl

theorem put_val {keep ρ tail} (h : Tail keep ρ tail) (t r : Record) :
    (put t keep r).evaluate ρ =
      r.evaluate ((t.evaluate ρ).assignment "state" ++ tail) := by
  simp [put,Record.evaluate,List.map_map,Function.comp_def,read_val h]

def privateOnly (t : Record) :=
  t.fields.all fun p => p.2.names.all fun k => !external k

private theorem event_miss (e : Record) {k : String} (h : external k = false) :
    (e.assignment "event").lookup k = none := by
  apply List.lookup_eq_none_iff.mpr
  intro p hp
  obtain ⟨⟨f,v⟩,_,rfl⟩ := List.mem_map.mp hp
  apply bne_iff_ne.mpr
  intro eq
  have he : external ("event_" ++ f) := by
    simp [external,String.toList_append,show "event_".toList = ['e','v','e','n','t','_'] by decide]
  simp_all

theorem events (s e : Record) :
    Tail true (s.assignment "state" ++ e.assignment "event") (e.assignment "event") := by
  intro k
  cases h : external k with
  | false => simp [event_miss e h]
  | true =>
    have miss : (s.assignment "state").lookup k = none := by
      apply List.lookup_eq_none_iff.mpr
      intro p hp
      obtain ⟨⟨f,v⟩,_,rfl⟩ := List.mem_map.mp hp
      apply bne_iff_ne.mpr
      intro eq
      have he : external ("state_" ++ f) = false := by
        simp [external,String.toList_append,show "state_".toList = ['s','t','a','t','e','_'] by decide]
      simp_all
    simp [List.lookup_append,miss]

theorem isolate {t : Record} (ok : privateOnly t) (s e : Record) :
    t.evaluate (s.assignment "state" ++ e.assignment "event") = t.evaluate (s.assignment "state") := by
  unfold Record.evaluate
  congr 1
  apply List.map_congr_left
  rintro ⟨f,x⟩ hx
  have h : x.val (s.assignment "state" ++ e.assignment "event") = x.val (s.assignment "state") := by
    apply History.val_eq
    intro k hk
    have ne : external k = false := by
      simpa using List.all_eq_true.mp (List.all_eq_true.mp ok _ hx) k hk
    simp [List.lookup_append,event_miss e ne]
  simp [h]

abbrev Templates := String → Record

def apply (f : Templates) (s : Record) := (f s.tag).evaluate (s.assignment "state")

def convert (f : Templates) (s : Record) := put s false (f s.tag)

theorem convert_val (f : Templates) (s : Record) (ρ : Assignment) :
    (convert f s).evaluate ρ = apply f (s.evaluate ρ) := by
  rw [convert,put_val (empty ρ),List.append_nil]
  rfl

def source (tag : String) (fs : Fields) : Record := ⟨tag,variables "state" fs⟩

def reversible (f g : Templates) (s : Record) :=
  Outputs.record [] (convert g (convert f s)) s

theorem recover {f g s} (ok : reversible f g s) (ρ : Assignment) :
    apply g (apply f (s.evaluate ρ)) = s.evaluate ρ := by
  rw [← convert_val,← convert_val]
  exact Outputs.record_sound (fs := []) (by simp [Relations.Holds]) _ _ ok

-- The successful test preserves the declared bounds and invariant in
-- both directions on the image of the supplied record template.
def valid (m n : Program) (f : Templates) (s : Record) :=
  Aligned.equal (read s false (History.Cycle.validity m s.tag))
    (read (convert f s) false (History.Cycle.validity n (f s.tag).tag))

theorem valid_iff {m n f s} (ok : valid m n f s) (ρ : Assignment) :
    (History.Cycle.validity m s.tag).Holds ((s.evaluate ρ).assignment "state") ↔
    (History.Cycle.validity n (f s.tag).tag).Holds ((apply f (s.evaluate ρ)).assignment "state") := by
  have eq := Aligned.sound ok ρ
  rw [read_val (empty ρ),read_val (empty ρ),convert_val,List.append_nil,List.append_nil] at eq
  simp only [Expr.Holds,eq]

end Fox.Migration.Coordinates
