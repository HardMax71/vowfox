import Fox.Application.Simultaneous
import Fox.Application.Elapsed
import Fox.CLI.History.Input
import Fox.CLI.Diff.Execution

/- One branch is a prefix and a set of joint clock assignments. The
   representative only chooses the next decision. Final witnesses replay
   the entire order at a single solution of all accumulated constraints. -/
namespace Fox.CLI.History
open Lean (toJson Json)
open Placement Placement.Exhaustion

private def saved (reply : Json) :=
  Json.mkObj (["state","fields","ageMs","stack"].map fun k => (k,reply.getObjValD k))

private def mismatch (call : Call) (reply : Json) :=
  (call.claims.filter fun c => !c.holds reply).map Ask.Fact.name

theorem matches_iff (call : Call) (reply : Json) :
    (mismatch call reply).isEmpty ↔ ∀ f ∈ call.claims, f.holds reply := by
  simp [mismatch,List.isEmpty_iff,List.filter_eq_nil_iff]

-- Extend a contrary prefix. Even on a tie, a named predecessor must
-- occur first. All linked gaps have already been checked by solve.
private def finish (log : Log) (times : Nat → Nat) (left : List Nat) : Check (List Nat) := do
  let pre := log.evidence.pre
  let mut result := #[]
  let mut todo := left
  for _ in [:left.length] do
    let some i := todo.find? (fun i => ready pre todo i &&
        todo.all fun j => times i ≤ times j) | throw "Cyclic precedence links."
    result := result.push i
    todo := todo.erase i
  return result.toList

-- Reconstruct elapsed time independently from successive wire replies.
-- An age copied from a representative branch is never a witness.
private def witness (p : DecisionPolicy) (log : Log) (times : Nat → Nat)
    (ids : List Nat) (expected : Bool) : Check Json := do
  unless ids.mergeSort == log.evidence.ids do throw "inconclusive: incomplete schedule"
  let pre := log.evidence.pre
  let mut last := 0
  let mut seen := []
  let mut frame : Diff.Execution.Frame := {saved := log.initial}
  let mut steps := #[]
  let mut ok := true
  for i in ids do
    let call := log.call i
    unless last ≤ times i && seen.all (fun j => !pre i j) do
      throw "inconclusive: conflicting schedule"
    let req := frame.request ⟨0,times i - last,call.event⟩
    let reply ← decide p false req
    let diff := mismatch call reply
    if !diff.isEmpty then ok := false
    steps := steps.push <| Json.mkObj [("id",toJson call.id),("atMs",toJson (times i)),
      ("request",req),("reply",reply),("mismatches",toJson diff)]
    last := times i
    seen := i :: seen
    frame := {saved := saved reply}
  unless ok == expected do throw "inconclusive: schedule changed on replay"
  return .arr steps

private def evidence (s : Counts) (matching contrary : Option Json) :=
  Json.mkObj [("simultaneous",toJson s.simultaneous),("regions",toJson s.regions),("reused",toJson s.reused),("stable",toJson s.stable),
    ("regionLimit",toJson regionLimit),("callLimit",toJson callLimit),
    ("matching",toJson matching),("contrary",toJson contrary)]

private def stopped (why : String) (data : Json := evidence {} none none) : Result :=
  {text := why,status := "inconclusive",code := 3,
   details := data.setObjVal! "reason" (toJson why)}

private def classify (outcome : Outcomes) (data : Json) : Result := Id.run do
  let kind := outcome.classify
  let (status,code,text) : String × UInt32 × String :=
    match kind with
    | .inconsistent => ("inconsistent",1,"No admissible schedule reproduces the observations.")
    | .ambiguous => ("ambiguous",1,"Some admissible schedules match and some disagree.")
    | .consistent => ("consistent",0,"Every admissible schedule matches the observations.")
  let details := data.mergeObj <| Json.mkObj [
    ("possible",toJson (kind.permits true)),("universal",toJson (!kind.permits false))]
  return {text := text ++ " Use --json for replayable schedules.",status,code,details}

private structure Finding where
  result : Result
  outcome : Option Outcomes := none

private abbrev Task := Problem Record Record Record

private def mixed {q : Task} {p e} : (b : Bool) →
    Certified q p e b → Certified q p e (!b) → Verdict q p e
  | true,yes,no => .mixed yes no
  | false,no,yes => .mixed yes no

private def report (p : DecisionPolicy) (log : Log) (s : Counts) {q : Task} {start}
    (r : Verdict q start log.evidence) (pre : q.pre = log.evidence.pre) : Check Finding := do
  let render := fun {b} (w : Certified q start log.evidence b) =>
    witness p log w.schedule.times w.schedule.ids b
  let data ← match r with
    | .mixed a b => pure (evidence s (some (← render a)) (some (← render b)))
    | .uniform true w _ => pure (evidence s (some (← render w)) none)
    | .uniform false w _ => pure (evidence s none (some (← render w)))
  let out := r.outcomes pre
  return ⟨classify out data,some out⟩

-- A complete reply is compared at its claimed age. advance separately
-- enforces that age. Partial observations never inspect age or wake time.
def problem (p : DecisionPolicy) (log : Log) : Task :=
  let keys := (log.calls.toList.flatMap Call.keys).eraseDups
  let obs := fun i =>
    let call := log.call i
    {input := call.input,age := call.age, accepts := fun f answers =>
      match replyJson p keys answers f (call.age.getD 0) with
      | .error _ => false
      | .ok reply => (mismatch call reply).isEmpty}
  ⟨p.machine,obs,log.evidence.pre,log.calls.size,regionLimit⟩

-- State the evidence in terms of actual array rows. The snapshot is
-- coordinate zero and cannot be substituted for the first observation.
def Log.legal (log : Log) (w : Schedule) :=
  w.times 0 = 0 ∧ w.ids.Perm (List.range' 1 log.calls.size) ∧
  ordered log.evidence.explicit w.val w.ids ∧
  (∀ i (h : i < log.calls.size), log.calls[i].window.low ≤ w.times (i+1) ∧
    w.times (i+1) ≤ log.calls[i].window.high) ∧
  (∀ l ∈ log.evidence.links, l.gap ≤ w.val l.later - w.val l.earlier ∧
    ∀ k ∈ l.limit, w.val l.later - w.val l.earlier ≤ k)

theorem Log.legal_iff (log : Log) (w : Schedule) :
    log.legal w ↔ Admits log.evidence w := by
  unfold legal Admits Evidence.bounds
  rw [log.coordinates]
  apply and_congr_right
  intro zero
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ Iff.rfl))
  simp only [Schedule.val,zero,Int.natCast_zero,Int.sub_zero,Int.ofNat_le]
  constructor
  · intro rows j hj
    obtain ⟨i,hi,hj⟩ := List.mem_range'.mp hj
    rw [hj,Nat.one_mul,Nat.add_comm 1,log.timestamps i hi]
    exact rows i hi
  · intro windows i hi
    rw [← log.timestamps i hi]
    exact windows _ (List.mem_range'.mpr ⟨i,hi,by simp [Nat.add_comm]⟩)

-- This is the classification used by report. It applies to decoded
-- observations, before rendering the result and witnesses as JSON.
theorem classify_calls (p : DecisionPolicy) (log : Log) (f : Frame Record) (age : Nat)
    (r : Verdict (problem p log) ⟨f,⟨0,age⟩⟩ log.evidence) (b : Bool) :
    (r.outcomes rfl).classify.permits b ↔
      ∃ w, log.legal w ∧ Schedules.elapsed p.machine (problem p log).obs w.val 0 age f w.ids = b := by
  rw [Outcomes.classify_exact,← Outcomes.exactly]
  simp only [Log.legal_iff]
  exact r.exactlyElapsed rfl b

private def single (p : DecisionPolicy) (data : Json) : Check Finding := do
  let log ← parse p data
  let (initial,_) ← decodeFrame p log.initial
  let age ← Recorded.readAs log.initial "ageMs"
  let start : Position Record := ⟨initial,⟨0,age⟩⟩
  let q := problem p log
  let e := log.evidence
  match Placement.solve q.size e.compile with
  | .empty _ => throw "The call windows and links admit no timeline."
  | .unknown => throw "inconclusive: no checked initial clock assignment"
  | .point times _ _ =>
    let w : Schedule := ⟨times,← finish log times e.ids⟩
    let b := observes q start w
    let some first := certify q start e w b | throw "inconclusive: invalid initial schedule"
    if q.size ≥ 2 then
      if done : simultaneous q e initial age (times 1) = some b then
        return ← report p log {simultaneous := q.size} (.uniform b first (simultaneous_sound q done)) rfl
    match search q b q.size start e.ids e.compile [] {} with
    | .proven s proof => report p log s.toCounts (.uniform b first proof) rfl
    | .counter s c =>
      let ids := c.prefixRev.reverse ++ (← finish log c.time c.rest)
      let some other := certify q start e ⟨c.time,ids⟩ (!b)
        | throw "inconclusive: unconfirmed alternative schedule"
      report p log s.toCounts (mixed b first other) rfl
    | .stopped s why =>
      let sample ← witness p log w.times w.ids b
      let info := if b then evidence s.toCounts (some sample) none
                  else evidence s.toCounts none (some sample)
      return {result := stopped why info}

-- Each member has a distinct snapshot and a separate ID and clock scope.
-- An open case keeps the whole comparison open, even on a known mismatch.
def batchLimit := 1024

private def review (p : DecisionPolicy) (data : Json) : Check Result := do
  unless (← data.getObj?).contains "cases" do return (← single p data).result
  Recorded.fieldsOnly data ["cases"]
  let cases : Array Json ← Recorded.readAs data "cases"
  if cases.isEmpty then throw "Expected at least one independent case."
  let mut ids : Std.HashSet String := {}
  let mut count := 0
  for c in cases do
    let id : String ← Recorded.readAs c "caseId"
    if id.trimAscii.isEmpty || ids.contains id then throw "Expected distinct nonempty case IDs."
    ids := ids.insert id
    count := count + (← Recorded.readAs c "calls" : Array Json).size
    if count > batchLimit then throw s!"inconclusive: at most {batchLimit} calls per batch"
  let mut outcomes := some Outcomes.unit
  let mut items := #[]
  for c in cases do
    let id : String ← Recorded.readAs c "caseId"
    let raw := Json.obj ((← c.getObj?).erase "caseId")
    let found ← match single p raw with
      | .ok r => pure r
      | .error msg =>
        if msg.startsWith "inconclusive:" then pure {result := stopped msg}
        else throw s!"Case {id}: {msg}"
    outcomes := do
      let x ← outcomes
      let y ← found.outcome
      return (x.independent y).materialize
    let r := found.result
    items := items.push (r.details.mergeObj (Json.mkObj [("caseId",toJson id),
      ("status",toJson r.status),("exitCode",toJson r.code.toNat)]))
  let info := Json.mkObj [("cases",.arr items),("batchLimit",toJson batchLimit)]
  let some all := outcomes | return stopped "Unresolved case in batch." info
  return classify all info

def run (p : DecisionPolicy) (data : String) : Result :=
  match Json.parse data >>= review p with
  | .ok r => r
  | .error msg =>
    if msg.startsWith "inconclusive:" then stopped msg
    else {text := msg,code := 2,status := "invalid",details := Json.mkObj [("reason",toJson msg)]}

end Fox.CLI.History
