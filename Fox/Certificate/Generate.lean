import Fox.Decision.Soundness
import Fox.Certificate.Replay
import Fox.Decision.Resolve
import Fox.Certificate.Embedding

/- Reconstruct the model using Lean constructors, not the solver's comparisons
   of symbolic field lists. No solver output is imported as an axiom. -/
namespace Fox.Proof

private def ctor (k s : String) := k ++ "_" ++ s.replace "." "_"

private def data (k : String) (rows : Schema) : String :=
  let decls := rows.map fun (name,fs) =>
    "  | " ++ ctor k name ++ " : " ++ String.join (fs.map fun _ => "Int → ") ++ k
  "inductive " ++ k ++ " where\n" ++ String.intercalate "\n" decls ++ "\n"

def value (k : String) (r : Record) :=
  "(" ++ k ++ "." ++ ctor k r.tag ++ String.join (r.fields.map fun (_,v) => " " ++ v.lean) ++ ")"

def pattern (k tag p : String) (fs : Fields) :=
  value k ⟨tag,fieldVars p fs⟩

def work (ws : List Record) :=
  "[" ++ String.intercalate ", " (ws.map (value "W")) ++ "]"

def output : Answer → String
  | .reject code => s!"(Result.reject \"{code}\")"
  | .commit s ws => s!"(Result.commit {value "S" s} {work ws})"

def clause (m : Program) (c : Claim) : String := Id.run do
  let mut rhs := ""
  if c.reason != "" then
    rhs := s!"d = Result.reject \"{c.reason}\""
  else if c.forbidden != "" then
    rhs := s!"∀ w ∈ d.work, port w ≠ \"{c.forbidden}\""
  else
    let dest := pattern "S" c.target "next" (m.states.lookup c.target).get!
    let test := if let some fields := c.fields then
      dest ++ " = " ++ value "S" ⟨c.target, fields⟩ else c.guarantee.lean
    let ws := if let some requests := c.work then " ∧ ws = " ++ work requests else ""
    rhs := s!"match d with | .commit {dest} ws => ({test}){ws} | _ => False"
  return s!"({c.condition.lean} → ({rhs}))"

private def definitions (m : Program) (externalTypes : Bool) : String := Id.run do
  let events := if m.timers.isEmpty then m.events else m.events ++ [("after",[])]
  let sinks := if m.sinks.isEmpty then [("empty",[])] else m.sinks
  let mut code := if externalTypes then "" else data "S" m.states ++ data "E" events ++ data "W" sinks
  let mut inv := "def valid : S → Prop\n"
  for (s,fs) in m.states do
    let p := pattern "S" s "state" fs
    let typed := m.bounds fs (fieldVars "state" fs)
    inv := inv ++ s!"  | {p} => {(Expr.conj typed (m.inv s)).lean}\n"
  code := code ++ inv
  let mut port := "def port : W → String\n"
  let mut wf := "def safe : W → Prop\n"
  for (w,fs) in sinks do
    let p := pattern "W" w "msg" fs
    port := port ++ s!"  | {p} => \"{w}\"\n"
    wf := wf ++ s!"  | {p} => {(m.bounds fs (fieldVars "msg" fs)).lean}\n"
  code := code ++ port ++ wf
  let mut domain := "def admitted : S → E → Prop\n"
  let mut rules := "def rules : S → E → List (Arm (Result S W))\n"
  let mut required := "def required : S → E → Result S W → Prop\n"
  let mut rev := "def reversible : S → E → Bool\n"
  for r in m.routes do
    let s := pattern "S" r.state "state" (m.states.lookup r.state).get!
    let e := pattern "E" r.event "event" (events.lookup r.event).get!
    let lhs := s!"  | {s}, {e}"
    domain := domain ++ lhs ++ " => " ++ r.domain.lean ++ "\n"
    rev := rev ++ lhs ++ " => " ++ toString r.reversible ++ "\n"
    let arms := r.rules.map fun arm => s!"⟨{arm.enabled.lean}, {output arm.result}⟩"
    rules := rules ++ lhs ++ " => [" ++ String.intercalate ", " arms ++ "]\n"
    let tests := (if m.complete then [r.coverage.lean] else []) ++ r.claims.map (clause m)
    required := required ++ lhs ++ ", d => " ++
      (if tests.isEmpty then "True" else String.intercalate " ∧ " tests) ++ "\n"
  if !m.timers.isEmpty then
    domain := domain ++ "  | _, _ => False\n"
    rules := rules ++ "  | _, _ => []\n"
    required := required ++ "  | _, _, _ => True\n"
    rev := rev ++ "  | _, _ => false\n"
  code := code ++ domain ++ rules ++ required ++ rev
  code := code ++ "def typed : S → Prop\n"
  for (s,fs) in m.states do
    code := code ++ s!"  | {pattern "S" s "state" fs} => {(m.bounds fs (fieldVars "state" fs)).lean}\n"
  code := code ++ "def timer : S → Option Nat\n"
  for (s,fs) in m.states do
    code := code ++ s!"  | {pattern "S" s "state" fs} => {reprStr (m.timers.lookup s)}\n"
  return code

-- Expanding a conditional key update into all arithmetic cases is costly.
-- A standalone VC may also carry all the guards as a disjunction, even
-- without a conditional update. Let grind share those branches too.
private def conditional (includeOr : Bool) : Expr → Bool
  | .choose .. => true
  | .op o x y => (includeOr && o == .either) || (o matches .round _) ||
      conditional includeOr x || conditional includeOr y
  | _ => false

private def arithmetic (branches : Bool) :=
  if branches then "(first | grind (branches := 65536) | omega)" else "omega"

private def proof (tactic : String) := "
def model : Model S E W where
  initial := .S_fresh
  inv := valid
  admits := admitted
  rules := rules
  required s e d := typed (d.after s) ∧ (∀ w ∈ d.work, safe w) ∧ required s e d ∧ promises s e d
  reversible := reversible

private theorem guardImp (a b : Prop) : (¬a ∨ b) ↔ (a → b) := by
  by_cases h : a <;> simp [h]

theorem translation (s : S) (e : E) :
    model.rules s e = (original s e).expand True ∧
    (model.admits s e ↔ originalDomain s e) ∧
    (model.inv s ↔ originalInv s) ∧
    model.reversible s e = originalRev s e ∧ timer s = originalDelay s := by
  cases s <;> cases e <;>
    dsimp only [model, rules, original, admitted, originalDomain, valid, originalInv,
      reversible, originalRev, timer, originalDelay] <;>
    simp [Handler.expand, Missing, and_assoc, ↓guardImp, not_or]

theorem sameAnswers (s : S) (e : E) (d : Result S W) :
    Selected (model.rules s e) d ↔ (original s e).Answers d := by
  rw [(translation s e).1, Handler.correct, true_and]

theorem sameContracts (s : S) (e : E) : required s e = originalRequired s e := by
  cases s <;> cases e <;> first | rfl | (funext d; simp [required, originalRequired, ↓guardImp, and_assoc])

theorem checked : Local model := by
  constructor
  · exact True.intro
  · intro s e
    cases s <;> cases e <;>
      simp only [model, admitted, rules, required, ↓checks_singleton,
        Proof.Normalize.guardTrue, Proof.Normalize.guardFalse] <;>
      simp [Checks, Missing, Conflict, Bad, Post, Result.after,
        Result.work, required, promises, reversible, valid, safe, typed, port,
        Proof.Normalize.lowerBit, Proof.Normalize.upperBit, Proof.Normalize.idBit, Proof.Normalize.revBit,
        round_down_eq, round_up_eq, round_half_up_eq] <;> " ++ tactic ++ "

theorem allHistories {f : Frame S} (h : Reachable model f) : Valid model f :=
  history checked h

theorem oneDecision (s : S) (e : E) (adm : model.admits s e) :
    ∃ a, Post model s e a ∧ ∀ b, Selected (model.rules s e) b ↔ a = b :=
  decision checked s e adm

theorem sourceDecision (s : S) (e : E) (adm : originalDomain s e) :
    ∃ a, originalRequired s e a ∧ promises s e a ∧
      (originalInv s → originalInv (a.after s)) ∧
      (originalRev s e = true → a.work = []) ∧
      ∀ b, (original s e).Answers b ↔ a = b := by
  obtain ⟨a, post, unique⟩ := oneDecision s e ((translation s e).2.1.mpr adm)
  refine ⟨a, ?_, post.1.2.2.2, ?_, ?_, fun b => (sameAnswers s e b).symm.trans (unique b)⟩
  · rw [← sameContracts]
    exact post.1.2.2.1
  · exact fun h => (translation (a.after s) e).2.2.1.mp
      (post.2.1 ((translation s e).2.2.1.mpr h))
  · rw [← (translation s e).2.2.2.1]
    exact post.2.2

theorem undoSuffix {base final : Frame S} {n} (h : Edits model base final n) :
    undoN n final = base := restore h
"

-- Query.Valid ignores the source label. Preserve the labelled type of every
-- occurrence and reuse a previous proof only for the same proposition and
-- solver evidence. Replaying a different assignment still checks that witness.
private abbrev Proved := Std.HashMap (Expr × Bool × Bool × Assignment) Nat

private def obligation (seen : Proved) (i : Nat) (f : Finding) : String × Proved :=
  let q := f.query
  let key := (q.formula, q.witness, f.sat, f.values)
  let head := s!"-- {q.label}\ntheorem vc{i} : Query.Valid ({(repr q).pretty 10000000} : Query) := by\n"
  if let some previous := seen[key]? then
    (head ++ s!"  exact vc{previous}\n", seen)
  else
    let body := if q.witness then
      s!"  exact Exists.intro ({(repr f.values).pretty 10000000} : Assignment) (by unfold Expr.Holds; decide +kernel)\n"
    else
      "  intro ρ\n  fox_normalize <;> " ++ arithmetic (conditional true q.formula) ++ "\n"
    (head ++ body, seen.insert key i)

def sourceDerivation := "
theorem sourceAccepted : Fox.Parser.acceptsFiles inputLines parsed = true := by
  rw [Fox.Parser.acceptsFiles, exactInput]
  decide +kernel
theorem sourceDerived : Fox.Parser.DerivedFiles inputLines parsed :=
  Fox.Parser.derives_files sourceAccepted
"

private def evidence (fs : Array Finding) : String × Proved := Id.run do
  let mut seen : Proved := {}
  let mut out := ""
  let mut term := "AllSatisfied.nil"
  for f in fs, i in [:fs.size] do
    let (text, next) := obligation seen i f
    seen := next
    out := out ++ text
    term := s!"AllSatisfied.cons vc{fs.size-i-1} ({term})"
  return (out ++ sourceDerivation ++ "
theorem bound : (Source.bindTrees parsed).toOption =
    some (Source.executionImage typedProgram,historyPolicy,localExtra) := by decide +kernel

theorem listed : AllSatisfied expected :=
  " ++ term ++ "

theorem sameQueries : generateVCs typedProgram ++ extensionQueries = expected := by decide +kernel

theorem evidence : AllSatisfied (generateVCs typedProgram ++ extensionQueries) :=
  sameQueries.symm ▸ listed

theorem verified : Correct typedProgram :=
  verification_sound typedProgram (AllSatisfied.append.mp evidence).1

theorem extensionsVerified : Plan.Verified parsed :=
  Plan.bound_sound bound ((AllSatisfied.append (xs := localExtra)
    (ys := History.certifiedQueries typedProgram historyPolicy historyRounds)).mp
      (AllSatisfied.append.mp evidence).2).1

theorem historyVerified : History.Correct typedProgram historyPolicy :=
  History.certified_sound typedProgram historyPolicy historyRounds
    ((AllSatisfied.append (xs := localExtra) (ys := History.certifiedQueries typedProgram historyPolicy historyRounds)).mp
      (AllSatisfied.append.mp evidence).2).2

theorem editsVerified : History.EditsCorrect typedProgram historyPolicy :=
  History.certified_edits typedProgram historyPolicy historyRounds
    ((AllSatisfied.append (xs := localExtra) (ys := History.certifiedQueries typedProgram historyPolicy historyRounds)).mp
      (AllSatisfied.append.mp evidence).2).2

theorem execution (s e : Record) (a : Answer) :
    decideStep typedProgram s e = .ok a ↔ typedProgram.Answers s e a :=
  decideStep_correct typedProgram verified s e a

theorem storedExecution (b : Conformance.Book) (cs : List (Runtime.Command Record))
    (answers : List (List Answer)) (last : Conformance.Book) :
    Conformance.execute (Prepared.machine typedProgram) b cs = .ok (answers,last) ↔
      Conformance.Trace typedProgram b cs answers last :=
  Conformance.trace_iff verified b cs answers last

theorem compiledExecution :
    ∃ src, Source.exampleProgram parsed = .ok src ∧
      Prepared.machine src = Prepared.machine typedProgram ∧
      ∀ b cs answers last, Conformance.execute (Prepared.machine typedProgram) b cs =
        .ok (answers,last) ↔ Conformance.Trace src b cs answers last :=
  Plan.compiled_execution bound verified
", seen)

private def exampleProof (m : Program) :=
  if m.annotations.any (·.kind == "example") then "
theorem examplesChecked : Source.exampleCheck parsed = true := by decide +kernel
theorem examplesVerified : Source.ExamplesVerified parsed := Source.example_sound examplesChecked
" else ""

private def journalProof (m : Program) :=
  if m.annotations.any (·.kind == "journal") then "
theorem journalChecked : Source.journalCheck parsed = true := by decide +kernel

theorem journalVerified : Source.JournalVerified parsed := Source.journal_sound journalChecked
" else ""

private def encoding (k side : String) (rows : Schema) : String := Id.run do
  let mut code := s!"def encode{k} : {k} → Record\n"
  for (tag,fs) in rows do
    let fields := fs.map fun (f,_) => s!"({reprStr f}, Expr.num {side}_{f})"
    code := code ++ s!"  | {pattern k tag side fs} => ⟨{reprStr tag}, [{String.intercalate ", " fields}]⟩\n"
  return code

private def bridge (m : Program) : String := Id.run do
  let events := if m.timers.isEmpty then m.events else m.events ++ [("after",[])]
  let sinks := if m.sinks.isEmpty then [("empty",[])] else m.sinks
  let mut code := encoding "S" "state" m.states ++ encoding "E" "event" events ++ encoding "W" "msg" sinks
  for (s,_) in m.states, i in [:m.states.length] do
    for (e,_) in events, j in [:events.length] do
      let info := (m.routes.find? (fun r => r.state == s && r.event == e)).map fun r =>
        (r.domain,r.rules,r.reversible)
      code := code ++ s!"@[local simp] private theorem route_{i}_{j} : routeData typedProgram {reprStr s} {reprStr e} = {(repr info).pretty 10000000} := by rfl\n"
  return code ++ "
def encodeResult : Result S W → Answer
  | .reject reason => .reject reason
  | .commit t ws => .commit (encodeS t) (ws.map encodeW)

theorem encodedRules (s : S) (e : E) :
    routeView typedProgram (encodeS s) (encodeE e) =
      (model.admits s e,(model.rules s e).map (encodeArm encodeResult),model.reversible s e) := by
  cases s <;> cases e <;>
    simp [routeView,encodeS,encodeE,encodeW,encodeArm,encodeResult,model,admitted,rules,
      reversible,Rule.denote,Expr.Holds,Record.assignment,evaluateAnswer,Record.evaluate,
      Expr.val,List.lookup] <;> (try grind)

theorem runEncoded (s : S) (e : E) (a : Answer) :
    decideStep typedProgram (encodeS s) (encodeE e) = .ok a ↔
      ∃ d, runCase s e = some d ∧ encodeResult d = a := by
  rw [encoded_execution verified (encodedRules s e)]
  simp only [runAgrees,sameAnswers,(translation s e).2.1]
  grind
"

private def applicationProof (timed : Bool) :=
  let check := if timed then " && (!internalEvent e || (delayMs s).isSome)" else ""
  let defs := if timed then "internalEvent, delayMs, " else ""
  "
theorem emittedSelected (s : S) (e : E) (adm : originalDomain s e) :
    Selected (model.rules s e) (decideCase s e) := by
  cases s <;> cases e <;>
    simp [Selected, model, rules, decideCase, originalDomain] at * <;>
    (repeat' split) <;> first | ((try simp_all) <;> omega) | grind

theorem applicationAgrees (s : S) (e : E) (adm : originalDomain s e) (d : Result S W) :
    (original s e).Answers d ↔ decideCase s e = d := by
  obtain ⟨a, _, _, _, _, unique⟩ := sourceDecision s e adm
  have eq := (unique _).mp ((sameAnswers s e _).mp (emittedSelected s e adm))
  exact (unique d).trans (by rw [eq])

theorem acceptsExactly (s : S) (e : E) :
    (validS s && validE e" ++ check ++ ") = true ↔ originalDomain s e := by
  cases s <;> cases e <;> simp [validS, validE, " ++ defs ++ "originalDomain, and_assoc]

theorem runAgrees (s : S) (e : E) (d : Result S W) :
    runCase s e = some d ↔ originalDomain s e ∧ (original s e).Answers d := by
  unfold runCase
  split
  · rename_i h
    have adm := (acceptsExactly s e).mp h
    simp [adm, applicationAgrees s e adm d]
  · rename_i h
    simp [mt (acceptsExactly s e).mpr h]
"

private def runtimeProof (m : Program) :=
  if m.annotations.any (·.kind == "journal") then "
theorem journalBound :
    (Source.journalPlan parsed).toOption.map
      (fun p => (Source.core (Journal.executable p.1),p.2)) =
        some (Source.core journalModel,journalSpec) := by decide +kernel

theorem sameJournalProgram : journalModel = Journal.executable typedProgram := by rfl

theorem postJournalVerified {b id rev cmd d next}
    (prior : Journal.Consistent journalModel journalSpec b)
    (ok : postJournal b id rev cmd = .ok (d,next)) :
    Journal.Consistent journalModel journalSpec next ∧
    Journal.submit typedProgram journalSpec b id rev cmd = .ok (d,next) := by
  obtain ⟨consistency,run⟩ := Journal.checked_sound prior ok
  rw [sameJournalProgram,Journal.submit_executable] at run
  exact ⟨consistency,run⟩
" else "
theorem machineRefines : Runtime.Refines machine model := by
  constructor
  · intro s e d run
    obtain ⟨adm,answer⟩ := (runAgrees s e d).mp run
    exact ⟨(translation s e).2.1.mpr adm,(sameAnswers s e d).mpr answer⟩
  · intro s e
    cases s <;> cases e <;> rfl

theorem postVerified {b id rev now input ds next}
    (prior : Reachable model b.frame) (ok : post b id rev now input = .ok (ds,next)) :
    Reachable model next.frame ∧ Valid model next.frame ∧
      next.outbox = b.outbox ++ ds.flatMap Result.work := by
  have reached := Runtime.post_sound machineRefines prior ok
  exact ⟨reached.1,allHistories reached.1,reached.2⟩

theorem replayVerified {commands last batches}
    (ok : Runtime.replay machine initial commands = .ok (last,batches)) :
    Reachable model last.frame ∧ Valid model last.frame ∧ last.outbox = batches.flatten ∧
    last.processed = (commands.map Runtime.Command.id).reverse ∧
    (commands.map Runtime.Command.id).Nodup := by
  obtain ⟨reached,work,ids,unique⟩ := Runtime.replay_sound machineRefines
    (show Reachable model initial.frame from .initial) ok
  exact ⟨reached,allHistories reached,work,by simpa [initial] using ids,unique⟩

theorem deliveryVerified {R : Type} {encode : W → String} {save update}
    {start receiver : R} {commands last batches delivered rows}
    (replayed : Runtime.replay machine initial commands = .ok (last,batches))
    (checked : Delivery.reconcile save update start (Delivery.requests encode batches)
      delivered rows = .ok receiver) :
    (rows.length = delivered ∨ rows.length = delivered + 1) ∧ rows.length ≤ last.outbox.length ∧
    rows.map Delivery.request = (Delivery.requests encode batches).take rows.length ∧
    (last.outbox.take rows.length).foldlM (fun s w => update s (encode w)) start = .ok receiver :=
  Delivery.reconcile_outbox (replayVerified replayed).2.2.1 checked

theorem resumeVerified {R : Type} {sender key} {encode : W → String} {save update}
    {start : R} {commands last batches ack sent rows result}
    (replayed : Runtime.replay machine initial commands = .ok (last,batches))
    (resumed : Delivery.resume sender key encode save update start batches ack sent rows = .ok result) :
    ((rows.map Delivery.request ++ result.pending).map (·.2.2) = last.outbox.map encode) ∧
    (∀ w ∈ rows.map Delivery.request, ∀ retry : R → Except String R,
      Delivery.accept result.inbox (Delivery.identify sender key w) w.2.2 retry = .ok result.inbox) ∧
    (∀ w ∈ result.pending, result.inbox.seen (Delivery.identify sender key w) = none) := by
  obtain ⟨_,splitWork,_,seen,pending⟩ := Delivery.resume_sound resumed
  refine ⟨?_,fun w h retry => Delivery.duplicate (seen w h) retry,pending⟩
  rw [splitWork,Delivery.payloads,(replayVerified replayed).2.2.1]
"

private def timedProof := "
theorem delayAgrees (s : S) : delayMs s = originalDelay s := by cases s <;> rfl

theorem storedTimer (b : Runtime.Store S W) (now : Nat) (input : Option E)
    (admitted : validS b.frame.current = true) :
    (Runtime.turn machine b now (Runtime.ordinary input)).map Runtime.Turn.answers =
      runTimed b.frame.current (now - b.entered) input :=
  Runtime.timed_turn machine validS E.E_after b now input rfl admitted

theorem timedAgrees (s : S) (age : Nat) (input : Option E) (out : List (Result S W)) :
    runTimed s age input = some out ↔
      Timed.Turn originalDelay (fun t => validS t) internalEvent E.E_after
        (fun t e a => originalDomain t e ∧ (original t e).Answers a) s age input out := by
  rw [← show delayMs = originalDelay from funext delayAgrees]
  exact Timed.correct runAgrees s age input out
"

-- Include the exact library definitions in the certificate. Replay also
-- checks the companion file, so a stale certificate cannot validate an edit.
def includeApplication (name text : String) : String :=
  text ++ "\nopen " ++ name ++ "\nrun_cmd do\n" ++
    "  let actual ← IO.FS.readBinFile (((System.FilePath.mk (← Lean.getFileName)).parent.getD \".\") / " ++ reprStr (name ++ ".lean") ++ ")\n" ++
    "  unless actual == " ++ reprStr text ++ ".toUTF8 do throwError \"application file changed\"\n"

-- The same tactic sequence serves obligations with zero, one or many subgoals.
def tacticOptions :=
  "set_option linter.unusedTactic false\nset_option linter.unreachableTactic false\n" ++
  "set_option linter.unnecessarySeqFocus false\n"

def generate (snapshot : Snapshot) (m : Program) (findings : Array Finding)
    (application : Option (String × String) := none) (probes : Array Finding := #[]) : String :=
  let input := String.intercalate " " ((snapshot.source :: snapshot.libraries).map reprStr)
  -- Discharge independent postconditions separately before splitting
  -- conditional updates. Splitting unrelated conditionals together is costly.
  let tactic := if findings.any (fun f => conditional false f.query.formula) then
    "intros <;> (repeat' apply And.intro) <;> " ++ arithmetic true else arithmetic false
  let (obligations, proved) := evidence findings
  let bits := String.ofList (findings.toList.map fun f => if f.sat then '1' else '0')
  -- Diagnostic answers can affect the coverage gate. Prove each distinct
  -- formula separately, keeping them out of the source obligation sequence.
  let extra := Id.run do
    let mut out := ""
    let mut seen : Std.HashSet (Expr × Bool) := {}
    for f in probes do
      if seen.contains (f.query.formula,f.sat) then continue
      seen := seen.insert (f.query.formula,f.sat)
      let q := { f.query with witness := f.sat }
      let (text, _) := obligation proved (findings.size + seen.size - 1) {f with query := q}
      out := out ++ text
    return out
  let workerImport := if application.isSome then "" else "import Fox.Portable.DecisionProof\n"
  let worker := if application.isSome then "" else "
theorem executableDecisions : Portable.Implements parsed :=
  Portable.implementsProcess (by decide +kernel) bound verified

theorem executablePolicy : Portable.Executable parsed :=
  executableDecisions.executable (by decide +kernel)
"
  tape (findings ++ probes) ++
    "import Fox.ExtensionProof\n" ++ workerImport ++ (application.map (fun x => includeApplication x.1 x.2)).getD "" ++
    "open Fox\nnamespace Generated\n" ++
    "set_option linter.unusedVariables false\nset_option linter.unusedSimpArgs false\n" ++ tacticOptions ++
    "set_option maxHeartbeats 4000000\nset_option maxRecDepth 32768\nset_option synthInstance.maxSize 4096\n" ++
    definitions m application.isSome ++ "fox_source " ++ input ++ " using " ++ reprStr bits ++ "\n" ++
    Embedding.witness (snapshot.source :: snapshot.libraries) ++
    proof tactic ++ obligations ++ extra ++ exampleProof m ++ journalProof m ++ worker ++
    (if application.isSome then applicationProof (!m.timers.isEmpty) ++ bridge m ++ runtimeProof m ++ (if m.timers.isEmpty then "" else timedProof) else "") ++ "end Generated\n"

end Fox.Proof
