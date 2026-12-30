import Invoice

/- Billing consumes one of two typed intake outputs as its starting record.
   The source still has a fresh row for its standalone interface. Neither row
   selection nor the independent policy below runs a synthetic approval. -/
namespace Imported
open Fox Tables Realize Minimum Boundary Generated Workflow.Approval
open Compare
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
set_option synthInstance.maxSize 4096

inductive Intake where
  | draft
  | endorsed

def entry : Intake → String
  | .draft => "Ready"
  | .endorsed => "ManagerOnly"

def initial : Intake → BitVec 3
  | .draft => 0
  | .endorsed => 1

abbrev Controller (S : Type) := Machine S String Visible

def specification : Controller (BitVec 3) :=
  ⟨masks, policy.step, fun x e => (policy.reply x e).observe⟩

def ordinary : Controller String :=
  ⟨["Ready","ManagerOnly","FinanceOnly","Both","Issued"],
   Invoice.dest, fun s e => observe (Invoice.raw s e)⟩

variable {S : Type}

structure Realizes (m : Controller S) (start : Intake → S) : Prop where
  enters : ∀ p, start p ∈ m.states
  closed : m.Closed events
  agrees : ∀ p z, Good events z →
    m.trace (start p) z = specification.trace (initial p) z

private theorem names (s : String) (hs : s ∈ ordinary.states) : s ∈ Invoice.states :=
  List.mem_cons_of_mem _ hs

theorem closed : ordinary.Closed events := by
  intro s hs e he
  change s ∈ ["Ready","ManagerOnly","FinanceOnly","Both","Issued"] at hs
  simp only [events,List.mem_cons,List.not_mem_nil,or_false] at hs he
  rcases hs with rfl | rfl | rfl | rfl | rfl <;>
    rcases he with rfl | rfl | rfl | rfl <;> decide +kernel

/-- All five ordinary rows preserve the bit-policy simulation. -/
theorem continuation (s : String) (hs : s ∈ ordinary.states) (z : Word)
    (hz : Good events z) :
    ordinary.trace s z = specification.trace (Invoice.mask s) z := by
  induction z generalizing s with
  | nil => rfl
  | cons e z ih =>
    obtain ⟨he,tail⟩ := List.forall_mem_cons.mp hz
    obtain ⟨_,now,_,_,next⟩ := Invoice.cells s e (names s hs) he
    rw [Machine.trace,Machine.trace,ih _ (closed s hs e he) tail]
    apply List.cons.injEq _ _ _ _ |>.mpr
    exact ⟨now,congrArg (fun x => specification.trace x z) next⟩

theorem realizes : Realizes ordinary entry := by
  refine ⟨fun p => ?_,closed,?_⟩
  · cases p <;> decide
  · intro p z hz
    have inOrdinary : entry p ∈ ordinary.states := by cases p <;> decide
    rw [continuation _ inOrdinary _ hz]
    cases p <;> rfl

def probe : Word := ["Desk.Finance","Desk.Issue"]

theorem contrast :
    specification.trace (initial .draft) probe = [.ok [],.error "Unavailable"] ∧
    specification.trace (initial .endorsed) probe = [.ok [],.ok ["Ledger.Invoice"]] :=
  ⟨rfl,rfl⟩

/-- The different second replies rule out a shared deterministic entry. -/
theorem distinct {m : Controller S} {start : Intake → S} (ok : Realizes m start) :
    start .draft ≠ start .endorsed := by
  intro same
  have good : Good events probe := by unfold Good; decide
  have eq := ok.agrees .draft probe good
  rw [same,ok.agrees _ _ good,contrast.1,contrast.2] at eq
  cases eq

/-- An intake interface may carry arbitrary data. Exact billing through
    the interface is possible precisely when the two outcomes remain distinct.
    The witness compares one known value. For executable decoding, the
    equality test can instead use a supplied DecidableEq instance. -/
theorem encoding {K : Type} (pack : Intake → K) :
    (∃ (S : Type) (m : Controller S) (decode : K → S),
       Realizes m (decode ∘ pack)) ↔ pack .draft ≠ pack .endorsed := by
  constructor
  · rintro ⟨_,_,decode,ok⟩ same
    exact distinct ok (congrArg decode same)
  · intro separated
    classical
    let decode := fun k => if k = pack .endorsed then "ManagerOnly" else "Ready"
    have exactEntry : decode ∘ pack = entry := by
      funext p
      cases p <;> simp [Function.comp,decode,entry,separated]
    exact ⟨String,ordinary,decode,exactEntry.symm ▸ realizes⟩

private theorem splitTrace (m : Controller S) (s : S) (h z : Word) :
    m.trace s (h ++ z) = m.trace s h ++ m.trace (h.foldl m.move s) z := by
  induction h generalizing s with
  | nil => rfl
  | cons e h ih =>
    rw [List.cons_append,Machine.trace,Machine.trace,List.cons_append,List.foldl_cons,ih]

private theorem reachable (m : Controller S) (ok : m.Closed events) (s : S)
    (hs : s ∈ m.states) (h : Word) (hh : Good events h) : h.foldl m.move s ∈ m.states := by
  induction h generalizing s with
  | nil => exact hs
  | cons e h ih =>
    obtain ⟨he,tail⟩ := List.forall_mem_cons.mp hh
    exact ih _ (ok s hs e he) tail

private def histories : List Word := [[],["Desk.Manager"],["Desk.Finance"],
  ["Desk.Manager","Desk.Finance"],["Desk.Manager","Desk.Finance","Desk.Issue"]]

private def tests : Word := ["Desk.Manager","Desk.Finance","Desk.Issue"]

private def signature (m : Controller S) (s : S) := tests.map (m.emit s)

private def signatures :=
  histories.map fun h => signature specification (h.foldl specification.move (initial .draft))

/-- The five signatures after a draft entry already force five states.
    This argument does not assume any reserved state or refusal rule. -/
theorem lower {m : Controller S} {start : Intake → S} (ok : Realizes m start) :
    5 ≤ m.states.length := by
  have unique : signatures.Nodup := by decide +kernel
  have subset : signatures ⊆ m.states.map (signature m) := by
    intro x hx
    obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hx
    have valid : Good events h :=
      (show ∀ z ∈ histories, Good events z by unfold Good; decide) h hh
    refine List.mem_map.mpr ⟨_,reachable m ok.closed _ (ok.enters .draft) h valid,?_⟩
    apply List.map_congr_left
    intro e he
    have legal : Good events [e] :=
      (show ∀ u ∈ tests, Good events [u] by unfold Good; decide) e he
    have eq := ok.agrees .draft (h ++ [e]) (join valid legal)
    rw [splitTrace,splitTrace specification,ok.agrees .draft h valid] at eq
    exact (List.cons.inj (List.append_cancel_left eq)).1
  have bound := unique.length_le_of_subset subset
  rw [List.length_map] at bound
  exact bound

/-- The compiled continuation on any ordinary row uses exactly these
    observations and successors. Closure excludes returning to fresh. -/
theorem compiled (m : Program) (same : m.routes = typedProgram.routes)
    (s : String) (hs : s ∈ ordinary.states) (z : Word) (hz : Good events z) :
    (run m (bare s) z).map (List.map observe) = .ok (ordinary.trace s z) := by
  induction z generalizing s with
  | nil => rfl
  | cons e z ih =>
    obtain ⟨he,tail⟩ := List.forall_mem_cons.mp hz
    obtain ⟨d,_,b,_,_⟩ := Invoice.cells s e (names s hs) he
    have step : decideStep m (bare s) (bare e) = .ok (Invoice.raw s e) := by
      unfold decideStep Program.route at d ⊢
      rw [same]
      exact d
    have rest := ih (Invoice.dest s e) (closed s hs e he) tail
    cases t : run m (bare (Invoice.dest s e)) z with
    | error err => simp [t,Except.map] at rest
    | ok ds =>
      simp [t,Except.map] at rest
      simp only [run,step,b,t,Bind.bind,Except.bind,Pure.pure,Except.pure,
        Except.map,List.map_cons,rest,Machine.trace]
      rfl

theorem result :
    inputLines.map (String.intercalate "\n") = [Invoice.sourceText] ∧
    Parser.DerivedFiles inputLines parsed ∧
    Realizes ordinary entry ∧ ordinary.states.length = 5 ∧ "fresh" ∉ ordinary.states ∧
    (∀ (S : Type) (m : Controller S) (start : Intake → S), Realizes m start →
      5 ≤ m.states.length ∧ start .draft ≠ start .endorsed) ∧
    ∃ m, Source.exampleProgram parsed = .ok m ∧ Correct m ∧
      (∀ p z, Good events z →
        (run m (bare (entry p)) z).map (List.map observe) =
          .ok (specification.trace (initial p) z)) := by
  obtain ⟨text,derived,m,source,correct,_,_,_,_⟩ := Invoice.result
  have routes : (Source.exampleProgram parsed).toOption.map Program.routes =
      some typedProgram.routes := by decide +kernel
  rw [source] at routes
  have same := Option.some.inj routes
  refine ⟨text,derived,realizes,rfl,by decide,fun _ _ _ ok => ⟨lower ok,distinct ok⟩,
    m,source,correct,?_⟩
  intro p z hz
  rw [compiled _ same _ (realizes.enters p) _ hz,realizes.agrees _ _ hz]

#print axioms contrast
#print axioms encoding
#print axioms lower
#print axioms result
end Imported
