-- vowfox evidence [[],[0],[0],null,null,[],null,null,null,null,null,null,null,null,null,null,null,null,null,[0],null,null,null,null,null,null,null,null,null,null,null,null,null,[0],null,null,null,null,[2],null,null,null,[],[],[0],[0],[2],[],[],[],[],[],null,[],null,[],null,[],null,[],[],null,[]]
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
  | S_Available : Int → S
  | S_Out : Int → S
inductive E where
  | E_Desk_Register : E
  | E_Desk_Borrow : E
  | E_Desk_Return : E
inductive W where
  | W_Work_Listed : W
  | W_Work_Lent : W
  | W_Work_Received : W
def valid : S → Prop
  | (S.S_fresh) => True
  | (S.S_Available state_n) => (((0 : Int) ≤ state_n) ∧ (state_n ≤ (2 : Int)))
  | (S.S_Out state_n) => (((0 : Int) ≤ state_n) ∧ (state_n ≤ (2 : Int)))
def port : W → String
  | (W.W_Work_Listed) => "Work.Listed"
  | (W.W_Work_Lent) => "Work.Lent"
  | (W.W_Work_Received) => "Work.Received"
def safe : W → Prop
  | (W.W_Work_Listed) => True
  | (W.W_Work_Lent) => True
  | (W.W_Work_Received) => True
def admitted : S → E → Prop
  | (S.S_fresh), (E.E_Desk_Register) => True
  | (S.S_fresh), (E.E_Desk_Borrow) => True
  | (S.S_fresh), (E.E_Desk_Return) => True
  | (S.S_Available state_n), (E.E_Desk_Register) => (((0 : Int) ≤ state_n) ∧ (state_n ≤ (2 : Int)))
  | (S.S_Available state_n), (E.E_Desk_Borrow) => (((0 : Int) ≤ state_n) ∧ (state_n ≤ (2 : Int)))
  | (S.S_Available state_n), (E.E_Desk_Return) => (((0 : Int) ≤ state_n) ∧ (state_n ≤ (2 : Int)))
  | (S.S_Out state_n), (E.E_Desk_Register) => (((0 : Int) ≤ state_n) ∧ (state_n ≤ (2 : Int)))
  | (S.S_Out state_n), (E.E_Desk_Borrow) => (((0 : Int) ≤ state_n) ∧ (state_n ≤ (2 : Int)))
  | (S.S_Out state_n), (E.E_Desk_Return) => (((0 : Int) ≤ state_n) ∧ (state_n ≤ (2 : Int)))
def rules : S → E → List (Arm (Result S W))
  | (S.S_fresh), (E.E_Desk_Register) => [⟨True, (Result.commit (S.S_Available (0 : Int)) [(W.W_Work_Listed)])⟩]
  | (S.S_fresh), (E.E_Desk_Borrow) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_fresh), (E.E_Desk_Return) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_Available state_n), (E.E_Desk_Register) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_Available state_n), (E.E_Desk_Borrow) => [⟨True, (Result.commit (S.S_Out state_n) [(W.W_Work_Lent)])⟩]
  | (S.S_Available state_n), (E.E_Desk_Return) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_Out state_n), (E.E_Desk_Register) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_Out state_n), (E.E_Desk_Borrow) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_Out state_n), (E.E_Desk_Return) => [⟨(state_n < (2 : Int)), (Result.commit (S.S_Available (state_n + (1 : Int))) [(W.W_Work_Received)])⟩, ⟨(¬ (state_n < (2 : Int))), (Result.commit (S.S_Available state_n) [(W.W_Work_Received)])⟩]
def required : S → E → Result S W → Prop
  | (S.S_fresh), (E.E_Desk_Register), d => True ∧ (True → (match d with | .commit (S.S_Available next_n) ws => ((S.S_Available next_n) = (S.S_Available (0 : Int))) ∧ ws = [(W.W_Work_Listed)] | _ => False))
  | (S.S_fresh), (E.E_Desk_Borrow), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_fresh), (E.E_Desk_Return), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_Available state_n), (E.E_Desk_Register), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_Available state_n), (E.E_Desk_Borrow), d => True ∧ (True → (match d with | .commit (S.S_Out next_n) ws => ((S.S_Out next_n) = (S.S_Out state_n)) ∧ ws = [(W.W_Work_Lent)] | _ => False))
  | (S.S_Available state_n), (E.E_Desk_Return), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_Out state_n), (E.E_Desk_Register), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_Out state_n), (E.E_Desk_Borrow), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_Out state_n), (E.E_Desk_Return), d => ((state_n < (2 : Int)) ∨ (state_n = (2 : Int))) ∧ ((state_n < (2 : Int)) → (match d with | .commit (S.S_Available next_n) ws => ((S.S_Available next_n) = (S.S_Available (state_n + (1 : Int)))) ∧ ws = [(W.W_Work_Received)] | _ => False)) ∧ ((state_n = (2 : Int)) → (match d with | .commit (S.S_Available next_n) ws => ((S.S_Available next_n) = (S.S_Available state_n)) ∧ ws = [(W.W_Work_Received)] | _ => False))
def reversible : S → E → Bool
  | (S.S_fresh), (E.E_Desk_Register) => false
  | (S.S_fresh), (E.E_Desk_Borrow) => false
  | (S.S_fresh), (E.E_Desk_Return) => false
  | (S.S_Available state_n), (E.E_Desk_Register) => false
  | (S.S_Available state_n), (E.E_Desk_Borrow) => false
  | (S.S_Available state_n), (E.E_Desk_Return) => false
  | (S.S_Out state_n), (E.E_Desk_Register) => false
  | (S.S_Out state_n), (E.E_Desk_Borrow) => false
  | (S.S_Out state_n), (E.E_Desk_Return) => false
def typed : S → Prop
  | (S.S_fresh) => True
  | (S.S_Available state_n) => (((0 : Int) ≤ state_n) ∧ (state_n ≤ (2 : Int)))
  | (S.S_Out state_n) => (((0 : Int) ≤ state_n) ∧ (state_n ≤ (2 : Int)))
def timer : S → Option Nat
  | (S.S_fresh) => none
  | (S.S_Available state_n) => none
  | (S.S_Out state_n) => none
fox_source "module Study.Loans\nkey CopyId\ntype Count = Int[0..2]\nsource Desk = Register | Borrow | Return\nsink Work = Listed | Lent | Received\n\nprocess Circulation by CopyId {\n  state Available(n: Count) | Out(n: Count)\n  start Desk.Register -> Available(n = 0) emit Work.Listed\n  in Available(n) {\n    on Desk.Borrow -> Out(n) emit Work.Lent\n  }\n  in Out(n) {\n    on Desk.Return {\n      when n < 2 -> Available(n = n + 1) emit Work.Received\n      else -> Available(n) emit Work.Received\n    }\n  }\n  otherwise reject Unavailable\n}\n\ncontracts complete otherwise reject Unavailable\ncontract ListCopy { in fresh on Desk.Register must commit Available(n = 0) requests exactly [Work.Listed] }\ncontract LendCopy { in Available on Desk.Borrow must commit Out(n = state.n) requests exactly [Work.Lent] }\ncontract CountReturn { in Out on Desk.Return when state.n < 2 must commit Available(n = state.n + 1) requests exactly [Work.Received] }\ncontract FurtherReturn { in Out on Desk.Return when state.n == 2 must commit Available(n = state.n) requests exactly [Work.Received] }\n" using "11100100000000000001000000000000010000100011111"
def snapshotBytes : List (List (List Nat)) := [[[109, 111, 100, 117, 108, 101, 32, 83, 116, 117, 100, 121, 46, 76, 111, 97, 110, 115], [107, 101, 121, 32, 67, 111, 112, 121, 73, 100], [116, 121, 112, 101, 32, 67, 111, 117, 110, 116, 32, 61, 32, 73, 110, 116, 91, 48, 46, 46, 50, 93], [115, 111, 117, 114, 99, 101, 32, 68, 101, 115, 107, 32, 61, 32, 82, 101, 103, 105, 115, 116, 101, 114, 32, 124, 32, 66, 111, 114, 114, 111, 119, 32, 124, 32, 82, 101, 116, 117, 114, 110], [115, 105, 110, 107, 32, 87, 111, 114, 107, 32, 61, 32, 76, 105, 115, 116, 101, 100, 32, 124, 32, 76, 101, 110, 116, 32, 124, 32, 82, 101, 99, 101, 105, 118, 101, 100], [], [112, 114, 111, 99, 101, 115, 115, 32, 67, 105, 114, 99, 117, 108, 97, 116, 105, 111, 110, 32, 98, 121, 32, 67, 111, 112, 121, 73, 100, 32, 123], [32, 32, 115, 116, 97, 116, 101, 32, 65, 118, 97, 105, 108, 97, 98, 108, 101, 40, 110, 58, 32, 67, 111, 117, 110, 116, 41, 32, 124, 32, 79, 117, 116, 40, 110, 58, 32, 67, 111, 117, 110, 116, 41], [32, 32, 115, 116, 97, 114, 116, 32, 68, 101, 115, 107, 46, 82, 101, 103, 105, 115, 116, 101, 114, 32, 45, 62, 32, 65, 118, 97, 105, 108, 97, 98, 108, 101, 40, 110, 32, 61, 32, 48, 41, 32, 101, 109, 105, 116, 32, 87, 111, 114, 107, 46, 76, 105, 115, 116, 101, 100], [32, 32, 105, 110, 32, 65, 118, 97, 105, 108, 97, 98, 108, 101, 40, 110, 41, 32, 123], [32, 32, 32, 32, 111, 110, 32, 68, 101, 115, 107, 46, 66, 111, 114, 114, 111, 119, 32, 45, 62, 32, 79, 117, 116, 40, 110, 41, 32, 101, 109, 105, 116, 32, 87, 111, 114, 107, 46, 76, 101, 110, 116], [32, 32, 125], [32, 32, 105, 110, 32, 79, 117, 116, 40, 110, 41, 32, 123], [32, 32, 32, 32, 111, 110, 32, 68, 101, 115, 107, 46, 82, 101, 116, 117, 114, 110, 32, 123], [32, 32, 32, 32, 32, 32, 119, 104, 101, 110, 32, 110, 32, 60, 32, 50, 32, 45, 62, 32, 65, 118, 97, 105, 108, 97, 98, 108, 101, 40, 110, 32, 61, 32, 110, 32, 43, 32, 49, 41, 32, 101, 109, 105, 116, 32, 87, 111, 114, 107, 46, 82, 101, 99, 101, 105, 118, 101, 100], [32, 32, 32, 32, 32, 32, 101, 108, 115, 101, 32, 45, 62, 32, 65, 118, 97, 105, 108, 97, 98, 108, 101, 40, 110, 41, 32, 101, 109, 105, 116, 32, 87, 111, 114, 107, 46, 82, 101, 99, 101, 105, 118, 101, 100], [32, 32, 32, 32, 125], [32, 32, 125], [32, 32, 111, 116, 104, 101, 114, 119, 105, 115, 101, 32, 114, 101, 106, 101, 99, 116, 32, 85, 110, 97, 118, 97, 105, 108, 97, 98, 108, 101], [125], [], [99, 111, 110, 116, 114, 97, 99, 116, 115, 32, 99, 111, 109, 112, 108, 101, 116, 101, 32, 111, 116, 104, 101, 114, 119, 105, 115, 101, 32, 114, 101, 106, 101, 99, 116, 32, 85, 110, 97, 118, 97, 105, 108, 97, 98, 108, 101], [99, 111, 110, 116, 114, 97, 99, 116, 32, 76, 105, 115, 116, 67, 111, 112, 121, 32, 123, 32, 105, 110, 32, 102, 114, 101, 115, 104, 32, 111, 110, 32, 68, 101, 115, 107, 46, 82, 101, 103, 105, 115, 116, 101, 114, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 65, 118, 97, 105, 108, 97, 98, 108, 101, 40, 110, 32, 61, 32, 48, 41, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 87, 111, 114, 107, 46, 76, 105, 115, 116, 101, 100, 93, 32, 125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 76, 101, 110, 100, 67, 111, 112, 121, 32, 123, 32, 105, 110, 32, 65, 118, 97, 105, 108, 97, 98, 108, 101, 32, 111, 110, 32, 68, 101, 115, 107, 46, 66, 111, 114, 114, 111, 119, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 79, 117, 116, 40, 110, 32, 61, 32, 115, 116, 97, 116, 101, 46, 110, 41, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 87, 111, 114, 107, 46, 76, 101, 110, 116, 93, 32, 125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 67, 111, 117, 110, 116, 82, 101, 116, 117, 114, 110, 32, 123, 32, 105, 110, 32, 79, 117, 116, 32, 111, 110, 32, 68, 101, 115, 107, 46, 82, 101, 116, 117, 114, 110, 32, 119, 104, 101, 110, 32, 115, 116, 97, 116, 101, 46, 110, 32, 60, 32, 50, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 65, 118, 97, 105, 108, 97, 98, 108, 101, 40, 110, 32, 61, 32, 115, 116, 97, 116, 101, 46, 110, 32, 43, 32, 49, 41, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 87, 111, 114, 107, 46, 82, 101, 99, 101, 105, 118, 101, 100, 93, 32, 125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 70, 117, 114, 116, 104, 101, 114, 82, 101, 116, 117, 114, 110, 32, 123, 32, 105, 110, 32, 79, 117, 116, 32, 111, 110, 32, 68, 101, 115, 107, 46, 82, 101, 116, 117, 114, 110, 32, 119, 104, 101, 110, 32, 115, 116, 97, 116, 101, 46, 110, 32, 61, 61, 32, 50, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 65, 118, 97, 105, 108, 97, 98, 108, 101, 40, 110, 32, 61, 32, 115, 116, 97, 116, 101, 46, 110, 41, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 87, 111, 114, 107, 46, 82, 101, 99, 101, 105, 118, 101, 100, 93, 32, 125], []]]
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
-- inhabited Available
theorem vc1 : Query.Valid ({ label := "inhabited Available", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_n")) (Fox.Expr.op "<=" (Fox.Expr.var "state_n") (Fox.Expr.num 2)), witness := true } : Query) := by
  exact Exists.intro ([("state_n", 0)] : Assignment) (by rfl)
-- inhabited Out
theorem vc2 : Query.Valid ({ label := "inhabited Out", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_n")) (Fox.Expr.op "<=" (Fox.Expr.var "state_n") (Fox.Expr.num 2)), witness := true } : Query) := by
  exact Exists.intro ([("state_n", 0)] : Assignment) (by rfl)
-- fresh / Desk.Register guard gap
theorem vc3 : Query.Valid ({ label := "fresh / Desk.Register guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Register contract gap
theorem vc4 : Query.Valid ({ label := "fresh / Desk.Register contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Register line 9 feasible branch
theorem vc5 : Query.Valid ({ label := "fresh / Desk.Register line 9 feasible branch", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- fresh / Desk.Register line 9 output range
theorem vc6 : Query.Valid ({ label := "fresh / Desk.Register line 9 output range", formula := Fox.Expr.op "not" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.num 0)) (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.num 2))) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Register line 9 contract ListCopy
theorem vc7 : Query.Valid ({ label := "fresh / Desk.Register line 9 contract ListCopy", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.op "==" (Fox.Expr.num 0) (Fox.Expr.num 0))) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Borrow guard gap
theorem vc8 : Query.Valid ({ label := "fresh / Desk.Borrow guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Borrow contract gap
theorem vc9 : Query.Valid ({ label := "fresh / Desk.Borrow contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Borrow line 7 contract fallback
theorem vc10 : Query.Valid ({ label := "fresh / Desk.Borrow line 7 contract fallback", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Return guard gap
theorem vc11 : Query.Valid ({ label := "fresh / Desk.Return guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Return contract gap
theorem vc12 : Query.Valid ({ label := "fresh / Desk.Return contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Return line 7 contract fallback
theorem vc13 : Query.Valid ({ label := "fresh / Desk.Return line 7 contract fallback", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Available / Desk.Register guard gap
theorem vc14 : Query.Valid ({ label := "Available / Desk.Register guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_n")) (Fox.Expr.op "<=" (Fox.Expr.var "state_n") (Fox.Expr.num 2))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Available / Desk.Register contract gap
theorem vc15 : Query.Valid ({ label := "Available / Desk.Register contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_n")) (Fox.Expr.op "<=" (Fox.Expr.var "state_n") (Fox.Expr.num 2))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Available / Desk.Register line 7 contract fallback
theorem vc16 : Query.Valid ({ label := "Available / Desk.Register line 7 contract fallback", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_n")) (Fox.Expr.op "<=" (Fox.Expr.var "state_n") (Fox.Expr.num 2))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Available / Desk.Borrow guard gap
theorem vc17 : Query.Valid ({ label := "Available / Desk.Borrow guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_n")) (Fox.Expr.op "<=" (Fox.Expr.var "state_n") (Fox.Expr.num 2))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Available / Desk.Borrow contract gap
theorem vc18 : Query.Valid ({ label := "Available / Desk.Borrow contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_n")) (Fox.Expr.op "<=" (Fox.Expr.var "state_n") (Fox.Expr.num 2))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Available / Desk.Borrow line 11 feasible branch
theorem vc19 : Query.Valid ({ label := "Available / Desk.Borrow line 11 feasible branch", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_n")) (Fox.Expr.op "<=" (Fox.Expr.var "state_n") (Fox.Expr.num 2)), witness := true } : Query) := by
  exact Exists.intro ([("state_n", 0)] : Assignment) (by rfl)
-- Available / Desk.Borrow line 11 output range
theorem vc20 : Query.Valid ({ label := "Available / Desk.Borrow line 11 output range", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_n")) (Fox.Expr.op "<=" (Fox.Expr.var "state_n") (Fox.Expr.num 2))) (Fox.Expr.op "not" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_n")) (Fox.Expr.op "<=" (Fox.Expr.var "state_n") (Fox.Expr.num 2))) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Available / Desk.Borrow line 11 contract LendCopy
theorem vc21 : Query.Valid ({ label := "Available / Desk.Borrow line 11 contract LendCopy", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_n")) (Fox.Expr.op "<=" (Fox.Expr.var "state_n") (Fox.Expr.num 2))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.op "==" (Fox.Expr.var "state_n") (Fox.Expr.var "state_n"))) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Available / Desk.Return guard gap
theorem vc22 : Query.Valid ({ label := "Available / Desk.Return guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_n")) (Fox.Expr.op "<=" (Fox.Expr.var "state_n") (Fox.Expr.num 2))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Available / Desk.Return contract gap
theorem vc23 : Query.Valid ({ label := "Available / Desk.Return contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_n")) (Fox.Expr.op "<=" (Fox.Expr.var "state_n") (Fox.Expr.num 2))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Available / Desk.Return line 7 contract fallback
theorem vc24 : Query.Valid ({ label := "Available / Desk.Return line 7 contract fallback", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_n")) (Fox.Expr.op "<=" (Fox.Expr.var "state_n") (Fox.Expr.num 2))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Out / Desk.Register guard gap
theorem vc25 : Query.Valid ({ label := "Out / Desk.Register guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_n")) (Fox.Expr.op "<=" (Fox.Expr.var "state_n") (Fox.Expr.num 2))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Out / Desk.Register contract gap
theorem vc26 : Query.Valid ({ label := "Out / Desk.Register contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_n")) (Fox.Expr.op "<=" (Fox.Expr.var "state_n") (Fox.Expr.num 2))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Out / Desk.Register line 7 contract fallback
theorem vc27 : Query.Valid ({ label := "Out / Desk.Register line 7 contract fallback", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_n")) (Fox.Expr.op "<=" (Fox.Expr.var "state_n") (Fox.Expr.num 2))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Out / Desk.Borrow guard gap
theorem vc28 : Query.Valid ({ label := "Out / Desk.Borrow guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_n")) (Fox.Expr.op "<=" (Fox.Expr.var "state_n") (Fox.Expr.num 2))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Out / Desk.Borrow contract gap
theorem vc29 : Query.Valid ({ label := "Out / Desk.Borrow contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_n")) (Fox.Expr.op "<=" (Fox.Expr.var "state_n") (Fox.Expr.num 2))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Out / Desk.Borrow line 7 contract fallback
theorem vc30 : Query.Valid ({ label := "Out / Desk.Borrow line 7 contract fallback", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_n")) (Fox.Expr.op "<=" (Fox.Expr.var "state_n") (Fox.Expr.num 2))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Out / Desk.Return guard gap
theorem vc31 : Query.Valid ({ label := "Out / Desk.Return guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_n")) (Fox.Expr.op "<=" (Fox.Expr.var "state_n") (Fox.Expr.num 2))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "<" (Fox.Expr.var "state_n") (Fox.Expr.num 2)) (Fox.Expr.op "not" (Fox.Expr.op "<" (Fox.Expr.var "state_n") (Fox.Expr.num 2)) (Fox.Expr.truth true))) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Out / Desk.Return contract gap
theorem vc32 : Query.Valid ({ label := "Out / Desk.Return contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_n")) (Fox.Expr.op "<=" (Fox.Expr.var "state_n") (Fox.Expr.num 2))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "<" (Fox.Expr.var "state_n") (Fox.Expr.num 2)) (Fox.Expr.op "==" (Fox.Expr.var "state_n") (Fox.Expr.num 2))) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Out / Desk.Return line 15 feasible branch
theorem vc33 : Query.Valid ({ label := "Out / Desk.Return line 15 feasible branch", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_n")) (Fox.Expr.op "<=" (Fox.Expr.var "state_n") (Fox.Expr.num 2))) (Fox.Expr.op "<" (Fox.Expr.var "state_n") (Fox.Expr.num 2)), witness := true } : Query) := by
  exact Exists.intro ([("state_n", 0)] : Assignment) (by rfl)
-- Out / Desk.Return line 15 guard overlap
theorem vc34 : Query.Valid ({ label := "Out / Desk.Return line 15 guard overlap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_n")) (Fox.Expr.op "<=" (Fox.Expr.var "state_n") (Fox.Expr.num 2))) (Fox.Expr.op "and" (Fox.Expr.op "<" (Fox.Expr.var "state_n") (Fox.Expr.num 2)) (Fox.Expr.op "not" (Fox.Expr.op "<" (Fox.Expr.var "state_n") (Fox.Expr.num 2)) (Fox.Expr.truth true))), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Out / Desk.Return line 15 output range
theorem vc35 : Query.Valid ({ label := "Out / Desk.Return line 15 output range", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_n")) (Fox.Expr.op "<=" (Fox.Expr.var "state_n") (Fox.Expr.num 2))) (Fox.Expr.op "and" (Fox.Expr.op "<" (Fox.Expr.var "state_n") (Fox.Expr.num 2)) (Fox.Expr.op "not" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.op "+" (Fox.Expr.var "state_n") (Fox.Expr.num 1))) (Fox.Expr.op "<=" (Fox.Expr.op "+" (Fox.Expr.var "state_n") (Fox.Expr.num 1)) (Fox.Expr.num 2))) (Fox.Expr.truth true))), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Out / Desk.Return line 15 contract CountReturn
theorem vc36 : Query.Valid ({ label := "Out / Desk.Return line 15 contract CountReturn", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_n")) (Fox.Expr.op "<=" (Fox.Expr.var "state_n") (Fox.Expr.num 2))) (Fox.Expr.op "and" (Fox.Expr.op "<" (Fox.Expr.var "state_n") (Fox.Expr.num 2)) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.op "<" (Fox.Expr.var "state_n") (Fox.Expr.num 2)) (Fox.Expr.truth true)) (Fox.Expr.op "==" (Fox.Expr.op "+" (Fox.Expr.var "state_n") (Fox.Expr.num 1)) (Fox.Expr.op "+" (Fox.Expr.var "state_n") (Fox.Expr.num 1)))) (Fox.Expr.truth true))), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Out / Desk.Return line 15 contract FurtherReturn
theorem vc37 : Query.Valid ({ label := "Out / Desk.Return line 15 contract FurtherReturn", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_n")) (Fox.Expr.op "<=" (Fox.Expr.var "state_n") (Fox.Expr.num 2))) (Fox.Expr.op "and" (Fox.Expr.op "<" (Fox.Expr.var "state_n") (Fox.Expr.num 2)) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.var "state_n") (Fox.Expr.num 2)) (Fox.Expr.truth true)) (Fox.Expr.op "==" (Fox.Expr.var "state_n") (Fox.Expr.op "+" (Fox.Expr.var "state_n") (Fox.Expr.num 1)))) (Fox.Expr.truth true))), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Out / Desk.Return line 16 feasible branch
theorem vc38 : Query.Valid ({ label := "Out / Desk.Return line 16 feasible branch", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_n")) (Fox.Expr.op "<=" (Fox.Expr.var "state_n") (Fox.Expr.num 2))) (Fox.Expr.op "not" (Fox.Expr.op "<" (Fox.Expr.var "state_n") (Fox.Expr.num 2)) (Fox.Expr.truth true)), witness := true } : Query) := by
  exact Exists.intro ([("state_n", 2)] : Assignment) (by rfl)
-- Out / Desk.Return line 16 output range
theorem vc39 : Query.Valid ({ label := "Out / Desk.Return line 16 output range", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_n")) (Fox.Expr.op "<=" (Fox.Expr.var "state_n") (Fox.Expr.num 2))) (Fox.Expr.op "and" (Fox.Expr.op "not" (Fox.Expr.op "<" (Fox.Expr.var "state_n") (Fox.Expr.num 2)) (Fox.Expr.truth true)) (Fox.Expr.op "not" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_n")) (Fox.Expr.op "<=" (Fox.Expr.var "state_n") (Fox.Expr.num 2))) (Fox.Expr.truth true))), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Out / Desk.Return line 16 contract CountReturn
theorem vc40 : Query.Valid ({ label := "Out / Desk.Return line 16 contract CountReturn", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_n")) (Fox.Expr.op "<=" (Fox.Expr.var "state_n") (Fox.Expr.num 2))) (Fox.Expr.op "and" (Fox.Expr.op "not" (Fox.Expr.op "<" (Fox.Expr.var "state_n") (Fox.Expr.num 2)) (Fox.Expr.truth true)) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.op "<" (Fox.Expr.var "state_n") (Fox.Expr.num 2)) (Fox.Expr.truth true)) (Fox.Expr.op "==" (Fox.Expr.op "+" (Fox.Expr.var "state_n") (Fox.Expr.num 1)) (Fox.Expr.var "state_n"))) (Fox.Expr.truth true))), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Out / Desk.Return line 16 contract FurtherReturn
theorem vc41 : Query.Valid ({ label := "Out / Desk.Return line 16 contract FurtherReturn", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_n")) (Fox.Expr.op "<=" (Fox.Expr.var "state_n") (Fox.Expr.num 2))) (Fox.Expr.op "and" (Fox.Expr.op "not" (Fox.Expr.op "<" (Fox.Expr.var "state_n") (Fox.Expr.num 2)) (Fox.Expr.truth true)) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.var "state_n") (Fox.Expr.num 2)) (Fox.Expr.truth true)) (Fox.Expr.op "==" (Fox.Expr.var "state_n") (Fox.Expr.var "state_n"))) (Fox.Expr.truth true))), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- opening commit
theorem vc42 : Query.Valid ({ label := "opening commit", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- applicable ListCopy
theorem vc43 : Query.Valid ({ label := "applicable ListCopy", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- applicable LendCopy
theorem vc44 : Query.Valid ({ label := "applicable LendCopy", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_n")) (Fox.Expr.op "<=" (Fox.Expr.var "state_n") (Fox.Expr.num 2)), witness := true } : Query) := by
  exact Exists.intro ([("state_n", 0)] : Assignment) (by rfl)
-- applicable CountReturn
theorem vc45 : Query.Valid ({ label := "applicable CountReturn", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_n")) (Fox.Expr.op "<=" (Fox.Expr.var "state_n") (Fox.Expr.num 2))) (Fox.Expr.op "<" (Fox.Expr.var "state_n") (Fox.Expr.num 2)), witness := true } : Query) := by
  exact Exists.intro ([("state_n", 0)] : Assignment) (by rfl)
-- applicable FurtherReturn
theorem vc46 : Query.Valid ({ label := "applicable FurtherReturn", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "state_n")) (Fox.Expr.op "<=" (Fox.Expr.var "state_n") (Fox.Expr.num 2))) (Fox.Expr.op "==" (Fox.Expr.var "state_n") (Fox.Expr.num 2)), witness := true } : Query) := by
  exact Exists.intro ([("state_n", 2)] : Assignment) (by rfl)

theorem sourceAccepted : Fox.Parser.acceptsFiles inputLines parsed = true := by
  rw [Fox.Parser.acceptsFiles, exactInput]
  decide +kernel
theorem sourceDerived : Fox.Parser.DerivedFiles inputLines parsed :=
  Fox.Parser.derives_files sourceAccepted

theorem bound : (Source.bindTrees parsed).toOption =
    some (Source.core typedProgram,historyPolicy,localExtra) := by decide +kernel

theorem listed : AllSatisfied expected :=
  AllSatisfied.cons vc0 (AllSatisfied.cons vc1 (AllSatisfied.cons vc2 (AllSatisfied.cons vc3 (AllSatisfied.cons vc4 (AllSatisfied.cons vc5 (AllSatisfied.cons vc6 (AllSatisfied.cons vc7 (AllSatisfied.cons vc8 (AllSatisfied.cons vc9 (AllSatisfied.cons vc10 (AllSatisfied.cons vc11 (AllSatisfied.cons vc12 (AllSatisfied.cons vc13 (AllSatisfied.cons vc14 (AllSatisfied.cons vc15 (AllSatisfied.cons vc16 (AllSatisfied.cons vc17 (AllSatisfied.cons vc18 (AllSatisfied.cons vc19 (AllSatisfied.cons vc20 (AllSatisfied.cons vc21 (AllSatisfied.cons vc22 (AllSatisfied.cons vc23 (AllSatisfied.cons vc24 (AllSatisfied.cons vc25 (AllSatisfied.cons vc26 (AllSatisfied.cons vc27 (AllSatisfied.cons vc28 (AllSatisfied.cons vc29 (AllSatisfied.cons vc30 (AllSatisfied.cons vc31 (AllSatisfied.cons vc32 (AllSatisfied.cons vc33 (AllSatisfied.cons vc34 (AllSatisfied.cons vc35 (AllSatisfied.cons vc36 (AllSatisfied.cons vc37 (AllSatisfied.cons vc38 (AllSatisfied.cons vc39 (AllSatisfied.cons vc40 (AllSatisfied.cons vc41 (AllSatisfied.cons vc42 (AllSatisfied.cons vc43 (AllSatisfied.cons vc44 (AllSatisfied.cons vc45 (AllSatisfied.cons vc46 (AllSatisfied.nil)))))))))))))))))))))))))))))))))))))))))))))))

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
-- contract ListCopy
theorem vc47 : Query.Valid ({ label := "contract ListCopy", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- contract LendCopy
theorem vc48 : Query.Valid ({ label := "contract LendCopy", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.num 0)) (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.num 2)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- contract CountReturn
theorem vc49 : Query.Valid ({ label := "contract CountReturn", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.num 0)) (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.num 2))) (Fox.Expr.op "<" (Fox.Expr.num 0) (Fox.Expr.num 2)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- contract FurtherReturn
theorem vc50 : Query.Valid ({ label := "contract FurtherReturn", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.num 0)) (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.num 2))) (Fox.Expr.op "==" (Fox.Expr.num 0) (Fox.Expr.num 2)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- branch 2 of Out / Desk.Return (line 16)
theorem vc51 : Query.Valid ({ label := "branch 2 of Out / Desk.Return (line 16)", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.num 0)) (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.num 2))) (Fox.Expr.op "not" (Fox.Expr.op "<" (Fox.Expr.num 0) (Fox.Expr.num 2)) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- branch 1 of Available / Desk.Borrow (line 11)
theorem vc52 : Query.Valid ({ label := "branch 1 of Available / Desk.Borrow (line 11)", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.num 1)) (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 2)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- contract FurtherReturn
theorem vc53 : Query.Valid ({ label := "contract FurtherReturn", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.num 1)) (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 2))) (Fox.Expr.op "==" (Fox.Expr.num 1) (Fox.Expr.num 2)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- branch 1 of Out / Desk.Return (line 15)
theorem vc54 : Query.Valid ({ label := "branch 1 of Out / Desk.Return (line 15)", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.num 1)) (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 2))) (Fox.Expr.op "<" (Fox.Expr.num 1) (Fox.Expr.num 2)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- branch 2 of Out / Desk.Return (line 16)
theorem vc55 : Query.Valid ({ label := "branch 2 of Out / Desk.Return (line 16)", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.num 1)) (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 2))) (Fox.Expr.op "not" (Fox.Expr.op "<" (Fox.Expr.num 1) (Fox.Expr.num 2)) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- branch 1 of Available / Desk.Borrow (line 11)
theorem vc56 : Query.Valid ({ label := "branch 1 of Available / Desk.Borrow (line 11)", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.num 2)) (Fox.Expr.op "<=" (Fox.Expr.num 2) (Fox.Expr.num 2)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- contract FurtherReturn
theorem vc57 : Query.Valid ({ label := "contract FurtherReturn", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.num 2)) (Fox.Expr.op "<=" (Fox.Expr.num 2) (Fox.Expr.num 2))) (Fox.Expr.op "==" (Fox.Expr.num 2) (Fox.Expr.num 2)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- branch 1 of Out / Desk.Return (line 15)
theorem vc58 : Query.Valid ({ label := "branch 1 of Out / Desk.Return (line 15)", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.num 2)) (Fox.Expr.op "<=" (Fox.Expr.num 2) (Fox.Expr.num 2))) (Fox.Expr.op "<" (Fox.Expr.num 2) (Fox.Expr.num 2)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- branch 2 of Out / Desk.Return (line 16)
theorem vc59 : Query.Valid ({ label := "branch 2 of Out / Desk.Return (line 16)", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.num 2)) (Fox.Expr.op "<=" (Fox.Expr.num 2) (Fox.Expr.num 2))) (Fox.Expr.op "not" (Fox.Expr.op "<" (Fox.Expr.num 2) (Fox.Expr.num 2)) (Fox.Expr.truth true)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
end Generated
