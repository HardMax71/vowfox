import VAT_Correction

/- Independent decision threshold, stated in whole pounds.
   The scope and the applicant's supplied facts are specified in README.md. -/
namespace VatStudy
open Generated Fox
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
set_option synthInstance.maxSize 4096

structure Facts where
  net : Int
  box : Int
  deliberate : Bool
  netBounds : 0 ≤ net ∧ net ≤ 6000000
  boxBounds : 0 ≤ box ∧ box ≤ 6000000

def ceiling (box : Int) := max 10000 (min 50000 (box / 100))

def permitted (f : Facts) : Bool :=
  !f.deliberate && decide (f.net ≤ ceiling f.box)

def bare (name : String) : Record := ⟨name,[]⟩

def submit (f : Facts) : Record :=
  ⟨"Desk.Open", [("net",.num f.net), ("box",.num f.box),
    ("deliberate",.num (if f.deliberate then 1 else 0))]⟩

def answer (f : Facts) : Answer :=
  if f.net = 0 then .reject "Empty"
  else .commit (bare (if permitted f then "Choice" else "NoticeOnly")) []

private def opening : Route := typedProgram.routes.head!

theorem opening_ok (f : Facts) :
    decideStep typedProgram (bare "fresh") (submit f) = .ok (answer f) := by
  apply (execution ..).mpr
  refine ⟨opening, rfl, ?_, ?_⟩
  · have ranges (a b : Expr) (ρ : Assignment) (x : Int)
        (eq : a.val ρ = x) (hi : Int) (eb : b.val ρ = hi)
        (bounds : 0 ≤ x ∧ x ≤ hi) :
        (Expr.op "and" (.op "<=" (.num 0) a) (.op "<=" a b)).Holds ρ := by
      simp [Expr.Holds,Expr.val,eq,eb,bounds.1,bounds.2]
    apply (Expr.and_holds ..).mpr
    refine ⟨ranges _ _ _ _ rfl _ rfl f.netBounds, ?_⟩
    apply (Expr.and_holds ..).mpr
    refine ⟨ranges _ _ _ _ rfl _ rfl f.boxBounds,?_⟩
    exact ranges _ _ _ (if f.deliberate then 1 else 0) rfl 1 rfl (by split <;> decide)
  · let excluded := ((if f.deliberate then (1:Int) else 0) = 1 ∨ f.net > 50000) ∨
      (f.net > 10000 ∧ f.net * 100 > f.box)
    let only : Answer := .commit (bare "NoticeOnly") []
    let both : Answer := .commit (bare "Choice") []
    change (¬f.net > 0 ∧ Result.reject "Empty" = answer f) ∨
      (f.net > 0 ∧ (Selected [⟨excluded, only⟩] (answer f) ∨
        (Missing [⟨excluded, only⟩] ∧ some both = some (answer f))))
    have alt : excluded ↔ permitted f = false := by
      unfold excluded permitted ceiling
      cases f.deliberate <;> simp <;> omega
    by_cases zero : f.net = 0
    · exact .inl ⟨by omega,by simp [answer,zero]⟩
    have := f.netBounds
    refine .inr ⟨by omega,?_⟩
    cases hp : permitted f
    · exact .inl ⟨_,List.mem_cons_self,(alt.mpr hp),by simp [answer,zero,hp,only]⟩
    · right
      simp [Missing,alt,hp,both,answer,zero]

inductive Method where
  | m1
  | m2

def port : Method → Record
  | .m1 => bare "Desk.M1"
  | .m2 => bare "Desk.M2"

def action : Method → Record
  | .m1 => bare "Action.AdjustReturn"
  | .m2 => bare "Action.NotifySeparately"

def eligible (f : Facts) : Method → Bool
  | .m1 => permitted f
  | .m2 => true

/-- Only one choice can commit. Refusals leave prior choices intact. -/
def expected (f : Facts) (chosen : Bool) : List Method → List Answer
  | [] => []
  | m :: ms =>
    if chosen || f.net == 0 then .reject "Unavailable" :: expected f chosen ms
    else if eligible f m then .commit (bare "Selected") [action m] :: expected f true ms
    else .reject "SeparateRequired" :: expected f false ms

def run (p : Program) (s : Record) : List Record → Check (List Answer)
  | [] => .ok []
  | e :: es => do
    let a ← decideStep p s e
    let rest ← run p (a.after s) es
    return a :: rest

def row (f : Facts) (chosen : Bool) :=
  if chosen then bare "Selected"
  else (answer f).after (bare "fresh")

def choice (f : Facts) (chosen : Bool) (m : Method) : Answer :=
  if chosen || f.net == 0 then .reject "Unavailable"
  else if eligible f m then .commit (bare "Selected") [action m]
  else .reject "SeparateRequired"

theorem decision (f : Facts) (chosen : Bool) (m : Method) :
    decideStep typedProgram (row f chosen) (port m) = .ok (choice f chosen m) := by
  by_cases zero : f.net = 0 <;> cases hp : permitted f <;> cases chosen <;> cases m <;>
    simp [row,choice,eligible,answer,zero,hp,Result.after] <;> rfl

theorem words (p : Program) (same : p.routes = typedProgram.routes)
    (f : Facts) (chosen : Bool) (ms : List Method) :
    run p (row f chosen) (ms.map port) = .ok (expected f chosen ms) := by
  induction ms generalizing chosen with
  | nil => rfl
  | cons m ms ih =>
    have step := decision f chosen m
    unfold decideStep Program.route at step
    have eq : decideStep p (row f chosen) (port m) = .ok (choice f chosen m) := by
      unfold decideStep Program.route
      rw [same]
      exact step
    rw [List.map_cons, run, eq]
    simp only [Except.bind,Bind.bind]
    by_cases closed : (chosen || f.net == 0) = true
    · simp [choice,closed,Result.after,ih,expected,Pure.pure,Except.pure]
    have no : chosen = false := by
      cases chosen <;> simp at closed ⊢
    have nonzero : f.net ≠ 0 := by simpa [no] using closed
    cases yes : eligible f m
    · simp [choice,nonzero,yes,Result.after,ih,expected,Pure.pure,Except.pure,no]
    · have done := ih true
      rw [show row f true = bare "Selected" from rfl] at done
      simp [choice,closed,yes,Result.after,done,expected,Pure.pure,Except.pure]

def sourceText := include_str "correction.fox"

theorem result :
    inputLines.map (String.intercalate "\n") = [sourceText] ∧
    Parser.DerivedFiles inputLines parsed ∧
    ∃ p, Source.exampleProgram parsed = .ok p ∧ Correct p ∧
      ∀ (f : Facts) (ms : List Method),
        run p (bare "fresh") (submit f :: ms.map port) = .ok (answer f :: expected f false ms) := by
  refine ⟨by decide +kernel,sourceDerived,?_⟩
  obtain ⟨p,compile,_⟩ := examplesVerified
  have facts : (Source.exampleProgram parsed).toOption.map
      (fun p => (p.routes,generateVCs p)) = some (typedProgram.routes,generateVCs typedProgram) := by
    decide +kernel
  rw [compile] at facts
  simp only [Except.toOption,Option.map,Option.some.injEq,Prod.mk.injEq] at facts
  refine ⟨p,compile,verification_sound _ ?_,?_⟩
  · rw [facts.2]
    exact (AllSatisfied.append.mp evidence).1
  intro f ms
  have gate : decideStep p (bare "fresh") (submit f) = .ok (answer f) := by
    unfold decideStep Program.route
    rw [facts.1]
    exact opening_ok f
  rw [run,gate]
  have cont := words p facts.1 f false ms
  change run p ((answer f).after (bare "fresh")) _ = _ at cont
  simp [cont,Except.bind,Bind.bind,Pure.pure,Except.pure]

#print axioms opening_ok
#print axioms decision
#print axioms result
end VatStudy
