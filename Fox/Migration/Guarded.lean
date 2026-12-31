import Fox.Migration.Representation
import Fox.Migration.Conversion

/- A guarded conversion has two independent obligations. Exactly one
   branch must apply and recover the old record. Every applicable branch
   must create a well-shaped record satisfying the new domain. Neither
   property establishes agreement of future behaviour. -/
namespace Fox.Migration.Guarded
open Coordinates Fox.Equivalence

abbrev Rules := List Conversion.Rule
abbrev Choices := List (Expr × Record)

def choices (rules : Rules) (s : Record) : Choices :=
  let applicable := rules.filter (·.tag == s.tag)
  if s.tag == "fresh" || applicable.isEmpty then [(.yes,s)] else
    applicable.map fun r => (read s false r.condition,put s false r.target)

private def results (xs : Choices) (ρ : Assignment) :=
  (xs.filter fun a => a.1.holds ρ).map fun a => a.2.evaluate ρ

private theorem from_source (rules : Rules) (s : Record) (ρ : Assignment) :
    results (choices rules s) ρ = Conversion.select rules (s.evaluate ρ) := by
  have empty : Tail false ρ [] := fun _ => rfl
  simp only [Conversion.select,choices,show (s.evaluate ρ).tag = s.tag from rfl]
  by_cases fresh : (s.tag == "fresh") = true
  · simp [fresh,results,Expr.holds,Expr.yes,Expr.val]
  simp only [fresh,Bool.false_or,Bool.false_eq_true,ite_false]
  split
  · simp [results,Expr.holds,Expr.yes,Expr.val]
  simp only [results,List.filter_map,List.map_map,Function.comp_def,Expr.holds,
    read_val empty,put_val empty,List.append_nil]

def domain (m : Program) (s : Record) :=
  read s false (History.Cycle.validity m s.tag)

theorem domain_iff (m : Program) (s : Record) (ρ : Assignment) :
    (domain m s).holds ρ ↔
      (History.Cycle.validity m s.tag).Holds ((s.evaluate ρ).assignment "state") := by
  have empty : Tail false ρ [] := fun _ => rfl
  simp [domain,Expr.holds,Expr.Holds,read_val empty]

-- One commit for each active alternative preserves multiplicity. Distinct
-- guards producing the same record must still be disjoint.
def proves (xs : Choices) (project : Record → Record) (expected : Record) (d : Expr) :=
  Symbolic.compareArms (xs.map fun (g,t) => (g,.commit (project t) []))
    [(.yes,.commit expected [])] d

theorem unique {xs project expected d} (ok : proves xs project expected d)
    (sem : Record → Record) (ρ : Assignment) (valid : d.holds ρ)
    (commute : ∀ t, (project t).evaluate ρ = sem (t.evaluate ρ)) :
    ∃ t, results xs ρ = [t] ∧ sem t = expected.evaluate ρ := by
  have eq := Symbolic.selected ok ρ valid
  simp only [Symbolic.select,List.filter_map,List.map_map,Function.comp_def,
    Guards.correct,List.filter_cons,show Expr.yes.holds ρ = true from rfl,
    ite_true,List.filter_nil,List.map_cons,List.map_nil,evaluateAnswer,commute] at eq
  obtain ⟨a,one,h⟩ := List.map_eq_singleton_iff.mp eq
  exact ⟨a.2.evaluate ρ,by rw [results,one]; rfl,(Result.commit.inj h).1⟩

private def lawful (n : Program) (d : Expr) (x : Expr × Record) :=
  let (g,t) := x
  decide ((n.states.lookup t.tag).map (List.map Prod.fst) = some (t.fields.map Prod.fst)) &&
    Symbolic.compareArms [(g,.reject "")] [(.conj g (domain n t),.reject "")] d

private theorem lawful_result {n d xs} (ok : xs.all (lawful n d))
    {ρ} (valid : d.holds ρ) {t} (mem : t ∈ results xs ρ) :
    (n.states.lookup t.tag).map (List.map Prod.fst) = some (t.fields.map Prod.fst) ∧
      (History.Cycle.validity n t.tag).Holds (t.assignment "state") := by
  obtain ⟨⟨g,u⟩,active,rfl⟩ := List.mem_map.mp mem
  obtain ⟨member,enabled⟩ := List.mem_filter.mp active
  have h := List.all_eq_true.mp ok _ member
  simp only [lawful,Bool.and_eq_true,decide_eq_true_eq] at h
  have eq := Symbolic.selected h.2 ρ valid
  change g.holds ρ = true at enabled
  simp only [Symbolic.select,List.filter_cons,Guards.correct,enabled,ite_true,
    List.filter_nil,List.map_cons,List.map_nil] at eq
  have good : (g.conj (domain n u)).Holds ρ := by
    apply Classical.byContradiction
    intro bad
    have ne : (g.conj (domain n u)).holds ρ = false := by
      unfold Expr.Holds at bad
      simp [Expr.holds,bad]
    simp [ne] at eq
  constructor
  · simpa [Record.evaluate,List.map_map,Function.comp_def] using h.1
  · exact (domain_iff n u ρ).mp (by simpa [Expr.holds,Expr.Holds] using
      ((Expr.conj_holds ..).mp good).2)

-- Synthesis is a proposal only. A tag may carry a value formerly
-- stored in a field. Inverting every branch checks this guess even when
-- several source tags or several guards produce the same destination.
private def constant (key : String) : Expr → Option Expr
  | .op "==" (.var x) (.num k) | .op "==" (.num k) (.var x) =>
    if x == key then some (.num k) else none
  | .op "and" x y => constant key x <|> constant key y
  | _ => none

def inverse (m : Program) (rules : Rules) : Templates :=
  let rows := m.states.flatMap fun (k,fs) =>
    (choices rules (source k fs)).map fun (g,t) =>
      ((t.tag,⟨k,fs.map fun (name,_) =>
        let key := "state_" ++ name
        (name,((t.fields.findSome? (Representation.solve key)) <|> constant key g).getD (.num 0))⟩) : String × Record)
  fun dst => (rows.lookup dst).getD default

def forward (rules : Rules) (s : Record) := (Conversion.select rules s).headD s

def check (m n : Program) (rules : Rules) :=
  let back := inverse m rules
  m.states.all fun (k,fs) =>
    let s := source k fs
    let xs := choices rules s
    let d := domain m s
    proves xs (convert back) s d && xs.all (lawful n d)

def Admitted (m : Program) (r : Record) :=
  ∃ k fs ρ, (k,fs) ∈ m.states ∧ r = (source k fs).evaluate ρ ∧
    (History.Cycle.validity m k).Holds (r.assignment "state")

theorem sound {m n rules} (ok : check m n rules) {r} (mem : Admitted m r) :
    let t := forward rules r
    Conversion.select rules r = [t] ∧
    Coordinates.apply (inverse m rules) t = r ∧
    (n.states.lookup t.tag).map (List.map Prod.fst) = some (t.fields.map Prod.fst) ∧
    (History.Cycle.validity n t.tag).Holds (t.assignment "state") := by
  obtain ⟨k,fs,ρ,h,rfl,good⟩ := mem
  let s := source k fs
  have valid := (domain_iff m s ρ).mpr good
  obtain ⟨single,shape⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ h)
  obtain ⟨t,one,back⟩ := unique single _ ρ valid (fun u => convert_val (inverse m rules) u ρ)
  have wf := lawful_result shape valid (t := t) (by rw [one]; exact List.mem_cons_self)
  rw [from_source] at one
  have f : forward rules (s.evaluate ρ) = t := by unfold forward; rw [one]; rfl
  change Conversion.select rules (s.evaluate ρ) = [forward rules (s.evaluate ρ)] ∧ _
  rw [f]
  exact ⟨one,back,wf⟩

theorem noCollapse {m n rules} (ok : check m n rules) {r s} (hr : Admitted m r) (hs : Admitted m s)
    (same : forward rules r = forward rules s) : r = s :=
  (sound ok hr).2.1.symm.trans ((congrArg (Coordinates.apply (inverse m rules)) same).trans
    (sound ok hs).2.1)

-- Some guarded changes denote one expression on the whole valid source
-- domain. That lets the general transport proof handle wide public events.
def realizes (m : Program) (rules : Rules) (rows : Representation.Rows) :=
  let f := Representation.forward rows
  m.states.all fun (k,fs) =>
    let s := source k fs
    proves (choices rules s) id (convert f s) (domain m s)

theorem agrees {m rules rows} (ok : realizes m rules rows) {r} (mem : Admitted m r) :
    Conversion.select rules r = [Coordinates.apply (Representation.forward rows) r] := by
  obtain ⟨k,fs,ρ,h,rfl,good⟩ := mem
  have valid := (domain_iff m (source k fs) ρ).mpr good
  obtain ⟨t,one,eq⟩ := unique (List.all_eq_true.mp ok _ h) id ρ valid (fun _ => rfl)
  rw [from_source] at one
  rw [one]
  rw [convert_val] at eq
  exact congrArg (fun x => [x]) eq

end Fox.Migration.Guarded
