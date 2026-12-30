-- vowfox evidence [[],[0],[],[],null,null,[],null,null,null,null,null,null,null,null,null,null,null,null,null,[0],null,null,null,null,[0],null,null,null,null,[0],null,null,null,null,[],null,null,null,null,null,null,null,[],null,null,null,null,[],null,null,null,null,null,null,null,null,null,null,null,[],[],[0],[0],[0],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
import Fox.ExtensionProof
open Fox
namespace Generated
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
set_option synthInstance.maxSize 4096
inductive S where
  | S_fresh : S
  | S_Waiting : Int → S
  | S_Escalated : S
  | S_Closed : S
inductive E where
  | E_Desk_Open : E
  | E_Desk_Flag : E
  | E_Desk_Close : E
  | E_after : E
inductive W where
  | W_Work_Alert : W
  | W_Work_Archive : W
def valid : S → Prop
  | (S.S_fresh) => True
  | (S.S_Waiting state_flag) => (((0 : Int) ≤ state_flag) ∧ (state_flag ≤ (1 : Int)))
  | (S.S_Escalated) => True
  | (S.S_Closed) => True
def port : W → String
  | (W.W_Work_Alert) => "Work.Alert"
  | (W.W_Work_Archive) => "Work.Archive"
def safe : W → Prop
  | (W.W_Work_Alert) => True
  | (W.W_Work_Archive) => True
def admitted : S → E → Prop
  | (S.S_fresh), (E.E_Desk_Open) => True
  | (S.S_fresh), (E.E_Desk_Flag) => True
  | (S.S_fresh), (E.E_Desk_Close) => True
  | (S.S_Waiting state_flag), (E.E_Desk_Open) => (((0 : Int) ≤ state_flag) ∧ (state_flag ≤ (1 : Int)))
  | (S.S_Waiting state_flag), (E.E_Desk_Flag) => (((0 : Int) ≤ state_flag) ∧ (state_flag ≤ (1 : Int)))
  | (S.S_Waiting state_flag), (E.E_Desk_Close) => (((0 : Int) ≤ state_flag) ∧ (state_flag ≤ (1 : Int)))
  | (S.S_Waiting state_flag), (E.E_after) => (((0 : Int) ≤ state_flag) ∧ (state_flag ≤ (1 : Int)))
  | (S.S_Escalated), (E.E_Desk_Open) => True
  | (S.S_Escalated), (E.E_Desk_Flag) => True
  | (S.S_Escalated), (E.E_Desk_Close) => True
  | (S.S_Escalated), (E.E_after) => True
  | (S.S_Closed), (E.E_Desk_Open) => True
  | (S.S_Closed), (E.E_Desk_Flag) => True
  | (S.S_Closed), (E.E_Desk_Close) => True
  | _, _ => False
def rules : S → E → List (Arm (Result S W))
  | (S.S_fresh), (E.E_Desk_Open) => [⟨True, (Result.commit (S.S_Waiting (0 : Int)) [])⟩]
  | (S.S_fresh), (E.E_Desk_Flag) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_fresh), (E.E_Desk_Close) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_Waiting state_flag), (E.E_Desk_Open) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_Waiting state_flag), (E.E_Desk_Flag) => [⟨True, (Result.commit (S.S_Waiting (1 : Int)) [])⟩]
  | (S.S_Waiting state_flag), (E.E_Desk_Close) => [⟨True, (Result.commit (S.S_Closed) [])⟩]
  | (S.S_Waiting state_flag), (E.E_after) => [⟨True, (Result.commit (S.S_Escalated) [(W.W_Work_Alert)])⟩]
  | (S.S_Escalated), (E.E_Desk_Open) => [⟨True, (Result.commit (S.S_Waiting (0 : Int)) [])⟩]
  | (S.S_Escalated), (E.E_Desk_Flag) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_Escalated), (E.E_Desk_Close) => [⟨True, (Result.commit (S.S_Closed) [])⟩]
  | (S.S_Escalated), (E.E_after) => [⟨True, (Result.commit (S.S_Closed) [(W.W_Work_Archive)])⟩]
  | (S.S_Closed), (E.E_Desk_Open) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_Closed), (E.E_Desk_Flag) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_Closed), (E.E_Desk_Close) => [⟨True, (Result.reject "Unavailable")⟩]
  | _, _ => []
def required : S → E → Result S W → Prop
  | (S.S_fresh), (E.E_Desk_Open), d => True ∧ (True → (match d with | .commit (S.S_Waiting next_flag) ws => ((S.S_Waiting next_flag) = (S.S_Waiting (0 : Int))) ∧ ws = [] | _ => False))
  | (S.S_fresh), (E.E_Desk_Flag), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_fresh), (E.E_Desk_Close), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_Waiting state_flag), (E.E_Desk_Open), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_Waiting state_flag), (E.E_Desk_Flag), d => True ∧ (True → (match d with | .commit (S.S_Waiting next_flag) ws => ((S.S_Waiting next_flag) = (S.S_Waiting (1 : Int))) ∧ ws = [] | _ => False))
  | (S.S_Waiting state_flag), (E.E_Desk_Close), d => True ∧ (True → (match d with | .commit (S.S_Closed) ws => ((S.S_Closed) = (S.S_Closed)) ∧ ws = [] | _ => False))
  | (S.S_Waiting state_flag), (E.E_after), d => True ∧ (True → (match d with | .commit (S.S_Escalated) ws => ((S.S_Escalated) = (S.S_Escalated)) ∧ ws = [(W.W_Work_Alert)] | _ => False))
  | (S.S_Escalated), (E.E_Desk_Open), d => True ∧ (True → (match d with | .commit (S.S_Waiting next_flag) ws => ((S.S_Waiting next_flag) = (S.S_Waiting (0 : Int))) ∧ ws = [] | _ => False))
  | (S.S_Escalated), (E.E_Desk_Flag), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_Escalated), (E.E_Desk_Close), d => True ∧ (True → (match d with | .commit (S.S_Closed) ws => ((S.S_Closed) = (S.S_Closed)) ∧ ws = [] | _ => False))
  | (S.S_Escalated), (E.E_after), d => True ∧ (True → (match d with | .commit (S.S_Closed) ws => ((S.S_Closed) = (S.S_Closed)) ∧ ws = [(W.W_Work_Archive)] | _ => False))
  | (S.S_Closed), (E.E_Desk_Open), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_Closed), (E.E_Desk_Flag), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_Closed), (E.E_Desk_Close), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | _, _, _ => True
def reversible : S → E → Bool
  | (S.S_fresh), (E.E_Desk_Open) => false
  | (S.S_fresh), (E.E_Desk_Flag) => false
  | (S.S_fresh), (E.E_Desk_Close) => false
  | (S.S_Waiting state_flag), (E.E_Desk_Open) => false
  | (S.S_Waiting state_flag), (E.E_Desk_Flag) => false
  | (S.S_Waiting state_flag), (E.E_Desk_Close) => false
  | (S.S_Waiting state_flag), (E.E_after) => false
  | (S.S_Escalated), (E.E_Desk_Open) => false
  | (S.S_Escalated), (E.E_Desk_Flag) => false
  | (S.S_Escalated), (E.E_Desk_Close) => false
  | (S.S_Escalated), (E.E_after) => false
  | (S.S_Closed), (E.E_Desk_Open) => false
  | (S.S_Closed), (E.E_Desk_Flag) => false
  | (S.S_Closed), (E.E_Desk_Close) => false
  | _, _ => false
def typed : S → Prop
  | (S.S_fresh) => True
  | (S.S_Waiting state_flag) => (((0 : Int) ≤ state_flag) ∧ (state_flag ≤ (1 : Int)))
  | (S.S_Escalated) => True
  | (S.S_Closed) => True
def timer : S → Option Nat
  | (S.S_fresh) => none
  | (S.S_Waiting state_flag) => some 2
  | (S.S_Escalated) => some 4
  | (S.S_Closed) => none
fox_source "module Study.Escalation\n// Millisecond constants deliberately small to expose all boundary classes.\nkey Ticket\ntype Count = Int[0..1]\nsource Desk = Open | Flag | Close\nsink Work = Alert | Archive\n\nprocess Monitor by Ticket {\n  state Waiting(flag: Count) | Escalated | Closed\n  start Desk.Open -> Waiting(flag = 0)\n  in Waiting(flag) {\n    on Desk.Flag -> Waiting(flag = 1)\n    on Desk.Close -> Closed\n    after 2ms -> Escalated emit Work.Alert\n  }\n  in Escalated {\n    on Desk.Open -> Waiting(flag = 0)\n    on Desk.Close -> Closed\n    after 4ms -> Closed emit Work.Archive\n  }\n  otherwise reject Unavailable\n}\n\ncontracts complete otherwise reject Unavailable\ncontract Begin { in fresh on Desk.Open must commit Waiting(flag = 0) requests exactly [] }\ncontract Mark { in Waiting on Desk.Flag must commit Waiting(flag = 1) requests exactly [] }\ncontract Finish { in Waiting | Escalated on Desk.Close must commit Closed requests exactly [] }\ncontract AlertStaff { in Waiting after 2ms must commit Escalated requests exactly [Work.Alert] }\ncontract Retry { in Escalated on Desk.Open must commit Waiting(flag = 0) requests exactly [] }\ncontract End { in Escalated after 4ms must commit Closed requests exactly [Work.Archive] }\n" using "1111001000000000000010000100001000010000000100001000000000001111111"
def snapshotBytes : List (List (List Nat)) := [[[109, 111, 100, 117, 108, 101, 32, 83, 116, 117, 100, 121, 46, 69, 115, 99, 97, 108, 97, 116, 105, 111, 110], [47, 47, 32, 77, 105, 108, 108, 105, 115, 101, 99, 111, 110, 100, 32, 99, 111, 110, 115, 116, 97, 110, 116, 115, 32, 100, 101, 108, 105, 98, 101, 114, 97, 116, 101, 108, 121, 32, 115, 109, 97, 108, 108, 32, 116, 111, 32, 101, 120, 112, 111, 115, 101, 32, 97, 108, 108, 32, 98, 111, 117, 110, 100, 97, 114, 121, 32, 99, 108, 97, 115, 115, 101, 115, 46], [107, 101, 121, 32, 84, 105, 99, 107, 101, 116], [116, 121, 112, 101, 32, 67, 111, 117, 110, 116, 32, 61, 32, 73, 110, 116, 91, 48, 46, 46, 49, 93], [115, 111, 117, 114, 99, 101, 32, 68, 101, 115, 107, 32, 61, 32, 79, 112, 101, 110, 32, 124, 32, 70, 108, 97, 103, 32, 124, 32, 67, 108, 111, 115, 101], [115, 105, 110, 107, 32, 87, 111, 114, 107, 32, 61, 32, 65, 108, 101, 114, 116, 32, 124, 32, 65, 114, 99, 104, 105, 118, 101], [], [112, 114, 111, 99, 101, 115, 115, 32, 77, 111, 110, 105, 116, 111, 114, 32, 98, 121, 32, 84, 105, 99, 107, 101, 116, 32, 123], [32, 32, 115, 116, 97, 116, 101, 32, 87, 97, 105, 116, 105, 110, 103, 40, 102, 108, 97, 103, 58, 32, 67, 111, 117, 110, 116, 41, 32, 124, 32, 69, 115, 99, 97, 108, 97, 116, 101, 100, 32, 124, 32, 67, 108, 111, 115, 101, 100], [32, 32, 115, 116, 97, 114, 116, 32, 68, 101, 115, 107, 46, 79, 112, 101, 110, 32, 45, 62, 32, 87, 97, 105, 116, 105, 110, 103, 40, 102, 108, 97, 103, 32, 61, 32, 48, 41], [32, 32, 105, 110, 32, 87, 97, 105, 116, 105, 110, 103, 40, 102, 108, 97, 103, 41, 32, 123], [32, 32, 32, 32, 111, 110, 32, 68, 101, 115, 107, 46, 70, 108, 97, 103, 32, 45, 62, 32, 87, 97, 105, 116, 105, 110, 103, 40, 102, 108, 97, 103, 32, 61, 32, 49, 41], [32, 32, 32, 32, 111, 110, 32, 68, 101, 115, 107, 46, 67, 108, 111, 115, 101, 32, 45, 62, 32, 67, 108, 111, 115, 101, 100], [32, 32, 32, 32, 97, 102, 116, 101, 114, 32, 50, 109, 115, 32, 45, 62, 32, 69, 115, 99, 97, 108, 97, 116, 101, 100, 32, 101, 109, 105, 116, 32, 87, 111, 114, 107, 46, 65, 108, 101, 114, 116], [32, 32, 125], [32, 32, 105, 110, 32, 69, 115, 99, 97, 108, 97, 116, 101, 100, 32, 123], [32, 32, 32, 32, 111, 110, 32, 68, 101, 115, 107, 46, 79, 112, 101, 110, 32, 45, 62, 32, 87, 97, 105, 116, 105, 110, 103, 40, 102, 108, 97, 103, 32, 61, 32, 48, 41], [32, 32, 32, 32, 111, 110, 32, 68, 101, 115, 107, 46, 67, 108, 111, 115, 101, 32, 45, 62, 32, 67, 108, 111, 115, 101, 100], [32, 32, 32, 32, 97, 102, 116, 101, 114, 32, 52, 109, 115, 32, 45, 62, 32, 67, 108, 111, 115, 101, 100, 32, 101, 109, 105, 116, 32, 87, 111, 114, 107, 46, 65, 114, 99, 104, 105, 118, 101], [32, 32, 125], [32, 32, 111, 116, 104, 101, 114, 119, 105, 115, 101, 32, 114, 101, 106, 101, 99, 116, 32, 85, 110, 97, 118, 97, 105, 108, 97, 98, 108, 101], [125], [], [99, 111, 110, 116, 114, 97, 99, 116, 115, 32, 99, 111, 109, 112, 108, 101, 116, 101, 32, 111, 116, 104, 101, 114, 119, 105, 115, 101, 32, 114, 101, 106, 101, 99, 116, 32, 85, 110, 97, 118, 97, 105, 108, 97, 98, 108, 101], [99, 111, 110, 116, 114, 97, 99, 116, 32, 66, 101, 103, 105, 110, 32, 123, 32, 105, 110, 32, 102, 114, 101, 115, 104, 32, 111, 110, 32, 68, 101, 115, 107, 46, 79, 112, 101, 110, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 87, 97, 105, 116, 105, 110, 103, 40, 102, 108, 97, 103, 32, 61, 32, 48, 41, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 93, 32, 125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 77, 97, 114, 107, 32, 123, 32, 105, 110, 32, 87, 97, 105, 116, 105, 110, 103, 32, 111, 110, 32, 68, 101, 115, 107, 46, 70, 108, 97, 103, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 87, 97, 105, 116, 105, 110, 103, 40, 102, 108, 97, 103, 32, 61, 32, 49, 41, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 93, 32, 125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 70, 105, 110, 105, 115, 104, 32, 123, 32, 105, 110, 32, 87, 97, 105, 116, 105, 110, 103, 32, 124, 32, 69, 115, 99, 97, 108, 97, 116, 101, 100, 32, 111, 110, 32, 68, 101, 115, 107, 46, 67, 108, 111, 115, 101, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 67, 108, 111, 115, 101, 100, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 93, 32, 125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 65, 108, 101, 114, 116, 83, 116, 97, 102, 102, 32, 123, 32, 105, 110, 32, 87, 97, 105, 116, 105, 110, 103, 32, 97, 102, 116, 101, 114, 32, 50, 109, 115, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 69, 115, 99, 97, 108, 97, 116, 101, 100, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 87, 111, 114, 107, 46, 65, 108, 101, 114, 116, 93, 32, 125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 82, 101, 116, 114, 121, 32, 123, 32, 105, 110, 32, 69, 115, 99, 97, 108, 97, 116, 101, 100, 32, 111, 110, 32, 68, 101, 115, 107, 46, 79, 112, 101, 110, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 87, 97, 105, 116, 105, 110, 103, 40, 102, 108, 97, 103, 32, 61, 32, 48, 41, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 93, 32, 125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 69, 110, 100, 32, 123, 32, 105, 110, 32, 69, 115, 99, 97, 108, 97, 116, 101, 100, 32, 97, 102, 116, 101, 114, 32, 52, 109, 115, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 67, 108, 111, 115, 101, 100, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 87, 111, 114, 107, 46, 65, 114, 99, 104, 105, 118, 101, 93, 32, 125], []]]
theorem exactInput : Fox.Embedding.chunks inputLines = snapshotBytes := by decide +kernel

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
      simp only [model, admitted, rules, ↓checks_singleton] <;>
      simp [Checks, Missing, Conflict, Bad, Post, Result.after,
        Result.work, required, promises, reversible, valid, safe, typed, port,
        round_down, round_up, round_half_up] <;> omega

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
-- inhabited fresh
theorem vc0 : Query.Valid ({ label := "inhabited fresh", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- inhabited Waiting
theorem vc1 : Query.Valid ({ label := "inhabited Waiting", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_flag")) (Fox.Expr.op "<=" (Fox.Expr.var "state_flag") (Fox.Expr.num 1)), witness := true } : Query) := by
  exact Exists.intro ([("state_flag", 0)] : Assignment) (by rfl)
-- inhabited Escalated
theorem vc2 : Query.Valid ({ label := "inhabited Escalated", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- inhabited Closed
theorem vc3 : Query.Valid ({ label := "inhabited Closed", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- fresh / Desk.Open guard gap
theorem vc4 : Query.Valid ({ label := "fresh / Desk.Open guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Open contract gap
theorem vc5 : Query.Valid ({ label := "fresh / Desk.Open contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Open line 10 feasible branch
theorem vc6 : Query.Valid ({ label := "fresh / Desk.Open line 10 feasible branch", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- fresh / Desk.Open line 10 output range
theorem vc7 : Query.Valid ({ label := "fresh / Desk.Open line 10 output range", formula := Fox.Expr.op "not" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.num 0)) (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.num 1))) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Open line 10 contract Begin
theorem vc8 : Query.Valid ({ label := "fresh / Desk.Open line 10 contract Begin", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.op "==" (Fox.Expr.num 0) (Fox.Expr.num 0))) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Flag guard gap
theorem vc9 : Query.Valid ({ label := "fresh / Desk.Flag guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Flag contract gap
theorem vc10 : Query.Valid ({ label := "fresh / Desk.Flag contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Flag line 8 contract fallback
theorem vc11 : Query.Valid ({ label := "fresh / Desk.Flag line 8 contract fallback", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Close guard gap
theorem vc12 : Query.Valid ({ label := "fresh / Desk.Close guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Close contract gap
theorem vc13 : Query.Valid ({ label := "fresh / Desk.Close contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Close line 8 contract fallback
theorem vc14 : Query.Valid ({ label := "fresh / Desk.Close line 8 contract fallback", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Waiting / Desk.Open guard gap
theorem vc15 : Query.Valid ({ label := "Waiting / Desk.Open guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_flag")) (Fox.Expr.op "<=" (Fox.Expr.var "state_flag") (Fox.Expr.num 1))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Waiting / Desk.Open contract gap
theorem vc16 : Query.Valid ({ label := "Waiting / Desk.Open contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_flag")) (Fox.Expr.op "<=" (Fox.Expr.var "state_flag") (Fox.Expr.num 1))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Waiting / Desk.Open line 8 contract fallback
theorem vc17 : Query.Valid ({ label := "Waiting / Desk.Open line 8 contract fallback", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_flag")) (Fox.Expr.op "<=" (Fox.Expr.var "state_flag") (Fox.Expr.num 1))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Waiting / Desk.Flag guard gap
theorem vc18 : Query.Valid ({ label := "Waiting / Desk.Flag guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_flag")) (Fox.Expr.op "<=" (Fox.Expr.var "state_flag") (Fox.Expr.num 1))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Waiting / Desk.Flag contract gap
theorem vc19 : Query.Valid ({ label := "Waiting / Desk.Flag contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_flag")) (Fox.Expr.op "<=" (Fox.Expr.var "state_flag") (Fox.Expr.num 1))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Waiting / Desk.Flag line 12 feasible branch
theorem vc20 : Query.Valid ({ label := "Waiting / Desk.Flag line 12 feasible branch", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_flag")) (Fox.Expr.op "<=" (Fox.Expr.var "state_flag") (Fox.Expr.num 1)), witness := true } : Query) := by
  exact Exists.intro ([("state_flag", 0)] : Assignment) (by rfl)
-- Waiting / Desk.Flag line 12 output range
theorem vc21 : Query.Valid ({ label := "Waiting / Desk.Flag line 12 output range", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_flag")) (Fox.Expr.op "<=" (Fox.Expr.var "state_flag") (Fox.Expr.num 1))) (Fox.Expr.op "not" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.num 1)) (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 1))) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Waiting / Desk.Flag line 12 contract Mark
theorem vc22 : Query.Valid ({ label := "Waiting / Desk.Flag line 12 contract Mark", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_flag")) (Fox.Expr.op "<=" (Fox.Expr.var "state_flag") (Fox.Expr.num 1))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.op "==" (Fox.Expr.num 1) (Fox.Expr.num 1))) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Waiting / Desk.Close guard gap
theorem vc23 : Query.Valid ({ label := "Waiting / Desk.Close guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_flag")) (Fox.Expr.op "<=" (Fox.Expr.var "state_flag") (Fox.Expr.num 1))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Waiting / Desk.Close contract gap
theorem vc24 : Query.Valid ({ label := "Waiting / Desk.Close contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_flag")) (Fox.Expr.op "<=" (Fox.Expr.var "state_flag") (Fox.Expr.num 1))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Waiting / Desk.Close line 13 feasible branch
theorem vc25 : Query.Valid ({ label := "Waiting / Desk.Close line 13 feasible branch", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_flag")) (Fox.Expr.op "<=" (Fox.Expr.var "state_flag") (Fox.Expr.num 1)), witness := true } : Query) := by
  exact Exists.intro ([("state_flag", 0)] : Assignment) (by rfl)
-- Waiting / Desk.Close line 13 output range
theorem vc26 : Query.Valid ({ label := "Waiting / Desk.Close line 13 output range", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_flag")) (Fox.Expr.op "<=" (Fox.Expr.var "state_flag") (Fox.Expr.num 1))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Waiting / Desk.Close line 13 contract Finish
theorem vc27 : Query.Valid ({ label := "Waiting / Desk.Close line 13 contract Finish", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_flag")) (Fox.Expr.op "<=" (Fox.Expr.var "state_flag") (Fox.Expr.num 1))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Waiting / after guard gap
theorem vc28 : Query.Valid ({ label := "Waiting / after guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_flag")) (Fox.Expr.op "<=" (Fox.Expr.var "state_flag") (Fox.Expr.num 1))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Waiting / after contract gap
theorem vc29 : Query.Valid ({ label := "Waiting / after contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_flag")) (Fox.Expr.op "<=" (Fox.Expr.var "state_flag") (Fox.Expr.num 1))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Waiting / after line 14 feasible branch
theorem vc30 : Query.Valid ({ label := "Waiting / after line 14 feasible branch", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_flag")) (Fox.Expr.op "<=" (Fox.Expr.var "state_flag") (Fox.Expr.num 1)), witness := true } : Query) := by
  exact Exists.intro ([("state_flag", 0)] : Assignment) (by rfl)
-- Waiting / after line 14 output range
theorem vc31 : Query.Valid ({ label := "Waiting / after line 14 output range", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_flag")) (Fox.Expr.op "<=" (Fox.Expr.var "state_flag") (Fox.Expr.num 1))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Waiting / after line 14 contract AlertStaff
theorem vc32 : Query.Valid ({ label := "Waiting / after line 14 contract AlertStaff", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_flag")) (Fox.Expr.op "<=" (Fox.Expr.var "state_flag") (Fox.Expr.num 1))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Escalated / Desk.Open guard gap
theorem vc33 : Query.Valid ({ label := "Escalated / Desk.Open guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Escalated / Desk.Open contract gap
theorem vc34 : Query.Valid ({ label := "Escalated / Desk.Open contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Escalated / Desk.Open line 17 feasible branch
theorem vc35 : Query.Valid ({ label := "Escalated / Desk.Open line 17 feasible branch", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- Escalated / Desk.Open line 17 output range
theorem vc36 : Query.Valid ({ label := "Escalated / Desk.Open line 17 output range", formula := Fox.Expr.op "not" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.num 0)) (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.num 1))) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Escalated / Desk.Open line 17 contract Retry
theorem vc37 : Query.Valid ({ label := "Escalated / Desk.Open line 17 contract Retry", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.op "==" (Fox.Expr.num 0) (Fox.Expr.num 0))) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Escalated / Desk.Flag guard gap
theorem vc38 : Query.Valid ({ label := "Escalated / Desk.Flag guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Escalated / Desk.Flag contract gap
theorem vc39 : Query.Valid ({ label := "Escalated / Desk.Flag contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Escalated / Desk.Flag line 8 contract fallback
theorem vc40 : Query.Valid ({ label := "Escalated / Desk.Flag line 8 contract fallback", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Escalated / Desk.Close guard gap
theorem vc41 : Query.Valid ({ label := "Escalated / Desk.Close guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Escalated / Desk.Close contract gap
theorem vc42 : Query.Valid ({ label := "Escalated / Desk.Close contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Escalated / Desk.Close line 18 feasible branch
theorem vc43 : Query.Valid ({ label := "Escalated / Desk.Close line 18 feasible branch", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- Escalated / Desk.Close line 18 output range
theorem vc44 : Query.Valid ({ label := "Escalated / Desk.Close line 18 output range", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Escalated / Desk.Close line 18 contract Finish
theorem vc45 : Query.Valid ({ label := "Escalated / Desk.Close line 18 contract Finish", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Escalated / after guard gap
theorem vc46 : Query.Valid ({ label := "Escalated / after guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Escalated / after contract gap
theorem vc47 : Query.Valid ({ label := "Escalated / after contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Escalated / after line 19 feasible branch
theorem vc48 : Query.Valid ({ label := "Escalated / after line 19 feasible branch", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- Escalated / after line 19 output range
theorem vc49 : Query.Valid ({ label := "Escalated / after line 19 output range", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Escalated / after line 19 contract End
theorem vc50 : Query.Valid ({ label := "Escalated / after line 19 contract End", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Closed / Desk.Open guard gap
theorem vc51 : Query.Valid ({ label := "Closed / Desk.Open guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Closed / Desk.Open contract gap
theorem vc52 : Query.Valid ({ label := "Closed / Desk.Open contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Closed / Desk.Open line 8 contract fallback
theorem vc53 : Query.Valid ({ label := "Closed / Desk.Open line 8 contract fallback", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Closed / Desk.Flag guard gap
theorem vc54 : Query.Valid ({ label := "Closed / Desk.Flag guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Closed / Desk.Flag contract gap
theorem vc55 : Query.Valid ({ label := "Closed / Desk.Flag contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Closed / Desk.Flag line 8 contract fallback
theorem vc56 : Query.Valid ({ label := "Closed / Desk.Flag line 8 contract fallback", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Closed / Desk.Close guard gap
theorem vc57 : Query.Valid ({ label := "Closed / Desk.Close guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Closed / Desk.Close contract gap
theorem vc58 : Query.Valid ({ label := "Closed / Desk.Close contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Closed / Desk.Close line 8 contract fallback
theorem vc59 : Query.Valid ({ label := "Closed / Desk.Close line 8 contract fallback", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- opening commit
theorem vc60 : Query.Valid ({ label := "opening commit", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- applicable Begin
theorem vc61 : Query.Valid ({ label := "applicable Begin", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- applicable Mark
theorem vc62 : Query.Valid ({ label := "applicable Mark", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_flag")) (Fox.Expr.op "<=" (Fox.Expr.var "state_flag") (Fox.Expr.num 1)), witness := true } : Query) := by
  exact Exists.intro ([("state_flag", 0)] : Assignment) (by rfl)
-- applicable Finish
theorem vc63 : Query.Valid ({ label := "applicable Finish", formula := Fox.Expr.op "or" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_flag")) (Fox.Expr.op "<=" (Fox.Expr.var "state_flag") (Fox.Expr.num 1))) (Fox.Expr.truth true), witness := true } : Query) := by
  exact Exists.intro ([("state_flag", 0)] : Assignment) (by rfl)
-- applicable AlertStaff
theorem vc64 : Query.Valid ({ label := "applicable AlertStaff", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_flag")) (Fox.Expr.op "<=" (Fox.Expr.var "state_flag") (Fox.Expr.num 1)), witness := true } : Query) := by
  exact Exists.intro ([("state_flag", 0)] : Assignment) (by rfl)
-- applicable Retry
theorem vc65 : Query.Valid ({ label := "applicable Retry", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- applicable End
theorem vc66 : Query.Valid ({ label := "applicable End", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)

theorem sourceAccepted : Fox.Parser.acceptsFiles inputLines parsed = true := by
  rw [Fox.Parser.acceptsFiles, exactInput]
  decide +kernel
theorem sourceDerived : Fox.Parser.DerivedFiles inputLines parsed :=
  Fox.Parser.derives_files sourceAccepted

theorem bound : (Source.bindTrees parsed).toOption =
    some (Source.core typedProgram,historyPolicy,localExtra) := by decide +kernel

theorem listed : AllSatisfied expected :=
  AllSatisfied.cons vc0 (AllSatisfied.cons vc1 (AllSatisfied.cons vc2 (AllSatisfied.cons vc3 (AllSatisfied.cons vc4 (AllSatisfied.cons vc5 (AllSatisfied.cons vc6 (AllSatisfied.cons vc7 (AllSatisfied.cons vc8 (AllSatisfied.cons vc9 (AllSatisfied.cons vc10 (AllSatisfied.cons vc11 (AllSatisfied.cons vc12 (AllSatisfied.cons vc13 (AllSatisfied.cons vc14 (AllSatisfied.cons vc15 (AllSatisfied.cons vc16 (AllSatisfied.cons vc17 (AllSatisfied.cons vc18 (AllSatisfied.cons vc19 (AllSatisfied.cons vc20 (AllSatisfied.cons vc21 (AllSatisfied.cons vc22 (AllSatisfied.cons vc23 (AllSatisfied.cons vc24 (AllSatisfied.cons vc25 (AllSatisfied.cons vc26 (AllSatisfied.cons vc27 (AllSatisfied.cons vc28 (AllSatisfied.cons vc29 (AllSatisfied.cons vc30 (AllSatisfied.cons vc31 (AllSatisfied.cons vc32 (AllSatisfied.cons vc33 (AllSatisfied.cons vc34 (AllSatisfied.cons vc35 (AllSatisfied.cons vc36 (AllSatisfied.cons vc37 (AllSatisfied.cons vc38 (AllSatisfied.cons vc39 (AllSatisfied.cons vc40 (AllSatisfied.cons vc41 (AllSatisfied.cons vc42 (AllSatisfied.cons vc43 (AllSatisfied.cons vc44 (AllSatisfied.cons vc45 (AllSatisfied.cons vc46 (AllSatisfied.cons vc47 (AllSatisfied.cons vc48 (AllSatisfied.cons vc49 (AllSatisfied.cons vc50 (AllSatisfied.cons vc51 (AllSatisfied.cons vc52 (AllSatisfied.cons vc53 (AllSatisfied.cons vc54 (AllSatisfied.cons vc55 (AllSatisfied.cons vc56 (AllSatisfied.cons vc57 (AllSatisfied.cons vc58 (AllSatisfied.cons vc59 (AllSatisfied.cons vc60 (AllSatisfied.cons vc61 (AllSatisfied.cons vc62 (AllSatisfied.cons vc63 (AllSatisfied.cons vc64 (AllSatisfied.cons vc65 (AllSatisfied.cons vc66 (AllSatisfied.nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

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
-- contract Begin
theorem vc67 : Query.Valid ({ label := "contract Begin", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- contract Mark
theorem vc68 : Query.Valid ({ label := "contract Mark", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.num 0)) (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.num 1)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- branch 1 of Waiting / Desk.Flag (line 12)
theorem vc69 : Query.Valid ({ label := "branch 1 of Waiting / Desk.Flag (line 12)", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.num 1)) (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 1)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
end Generated
