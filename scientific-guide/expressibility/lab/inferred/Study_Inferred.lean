-- vowfox evidence [[],[1],[],[1],[1],[1],[1],[],null,null,[],null,null,null,null,[],null,null,null,null,[],null,null,null,null,null,null,null,[],null,null,null,null,null,null,null,[1],null,null,null,null,[2],null,null,null,null,null,[1],null,null,null,null,[1],null,null,null,null,null,null,null,[1],null,null,null,null,null,null,null,[],null,null,null,null,[],null,null,null,null,[],null,null,null,null,[],null,null,null,null,[],null,null,null,null,[],null,null,null,null,[1],null,null,null,null,null,null,null,null,null,null,[1],null,null,null,null,null,null,null,null,null,null,[1],null,null,null,null,null,null,null,null,null,null,null,null,null,null,null,null,[1],null,null,null,null,[1],null,null,null,null,[2],null,null,null,null,null,[1],null,null,null,null,[1],null,null,null,null,null,null,null,null,null,null,null,null,null,[1],null,null,null,null,null,null,null,null,null,null,[1],null,null,null,null,null,null,null,null,null,null,[],null,null,null,null,[],null,null,null,null,[],null,null,null,null,[],null,null,null,null,[],null,null,null,null,[],null,null,[],[],[],[],[],[1],[2],[1],[1],[1],[],[],[],[],[],[],[1],[1],[1],[1],[1],[2],[1],[1],[1],[1],[],[],[],[],[],[],[],[],[],[],[],[],[],[],null,[],null,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],null,null,[],[],[],[],[],[],[],[],null,null,[],[],[],[],null,[],null,[],[],[],[],[],null,null,[],[],[],[],[],[],[],[],null,null,[],[],[],[],[],[],[],null,null,[],[],[],[],[],[],[],[],null,null,[],[],[],[],[],null,null,[],[],[],[],[],[],[],[],null,null,[],[],[],[],[],null,null,[],[],[],[],[],[],[],[],null,null,[],[],[],[],[],null,null,[],[],[],[],[],[],[],[],null,null,[],[],[],[],[],null,null,[],[],[],[],[],[],[],[],null,null,[],[],[],[],[],null,null,[],[],[],[],[],[],[],[],null,null,[],[],[],[],[],null,null,[],[],[],[],[],[],[],[],null,null,[],[],[],[],[],null,null,[],[],[],[],[],[],[],[],null,null,[],[],[],[],[],null,null,[],[],[],[],[],[],[],[],null,null,[],[],[],[],[],null,null,[],[],[],[],[],[],[],[],null,null,[],[],[],[],[],null,null,[],[],[],[],[],[],[],[],null,null,[],[],[],[],[],null,null,[],[],[],[],[],[],[],[],null,null,[],[],[],[],[],null,null,[],[],[],[],[],[],[],[],null,null,[],[],[],[],[],null,null,[],[],[],[],[],[],[],[],null,null,[],[],[],[],[],null,null,[],[],[],[],[],[],[],[],null,null,[],[],[],[],[],[],[],null,[],[],[],[],[],[],[],null,null,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],null,null,[],[],[],[],[],[],[],null,[],[],[],[]]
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
  | S_R0 : Int → S
  | S_R1 : S
  | S_R2 : Int → S
  | S_R3 : Int → S
  | S_R4 : Int → S
  | S_R5 : Int → S
  | S_R6 : S
inductive E where
  | E_Input_Day : E
  | E_Input_Determine : E
  | E_Input_Fee : E
  | E_Input_FeeReply : E
  | E_Input_Info : E
  | E_Input_InfoReply : E
inductive W where
  | W_Work_Accepted : W
  | W_Work_Exhausted : W
  | W_Work_Met : W
  | W_Work_Miss : W
  | W_Work_Paused : W
  | W_Work_Tick : W
  | W_Work_Timely : W
def valid : S → Prop
  | (S.S_fresh) => True
  | (S.S_R0 state_left) => (((1 : Int) ≤ state_left) ∧ (state_left ≤ (20 : Int)))
  | (S.S_R1) => True
  | (S.S_R2 state_left) => (((1 : Int) ≤ state_left) ∧ (state_left ≤ (20 : Int)))
  | (S.S_R3 state_left) => (((1 : Int) ≤ state_left) ∧ (state_left ≤ (20 : Int)))
  | (S.S_R4 state_left) => (((1 : Int) ≤ state_left) ∧ (state_left ≤ (20 : Int)))
  | (S.S_R5 state_left) => (((1 : Int) ≤ state_left) ∧ (state_left ≤ (20 : Int)))
  | (S.S_R6) => True
def port : W → String
  | (W.W_Work_Accepted) => "Work.Accepted"
  | (W.W_Work_Exhausted) => "Work.Exhausted"
  | (W.W_Work_Met) => "Work.Met"
  | (W.W_Work_Miss) => "Work.Miss"
  | (W.W_Work_Paused) => "Work.Paused"
  | (W.W_Work_Tick) => "Work.Tick"
  | (W.W_Work_Timely) => "Work.Timely"
def safe : W → Prop
  | (W.W_Work_Accepted) => True
  | (W.W_Work_Exhausted) => True
  | (W.W_Work_Met) => True
  | (W.W_Work_Miss) => True
  | (W.W_Work_Paused) => True
  | (W.W_Work_Tick) => True
  | (W.W_Work_Timely) => True
def admitted : S → E → Prop
  | (S.S_fresh), (E.E_Input_Day) => True
  | (S.S_fresh), (E.E_Input_Determine) => True
  | (S.S_fresh), (E.E_Input_Fee) => True
  | (S.S_fresh), (E.E_Input_FeeReply) => True
  | (S.S_fresh), (E.E_Input_Info) => True
  | (S.S_fresh), (E.E_Input_InfoReply) => True
  | (S.S_R0 state_left), (E.E_Input_Day) => (((1 : Int) ≤ state_left) ∧ (state_left ≤ (20 : Int)))
  | (S.S_R0 state_left), (E.E_Input_Determine) => (((1 : Int) ≤ state_left) ∧ (state_left ≤ (20 : Int)))
  | (S.S_R0 state_left), (E.E_Input_Fee) => (((1 : Int) ≤ state_left) ∧ (state_left ≤ (20 : Int)))
  | (S.S_R0 state_left), (E.E_Input_FeeReply) => (((1 : Int) ≤ state_left) ∧ (state_left ≤ (20 : Int)))
  | (S.S_R0 state_left), (E.E_Input_Info) => (((1 : Int) ≤ state_left) ∧ (state_left ≤ (20 : Int)))
  | (S.S_R0 state_left), (E.E_Input_InfoReply) => (((1 : Int) ≤ state_left) ∧ (state_left ≤ (20 : Int)))
  | (S.S_R1), (E.E_Input_Day) => True
  | (S.S_R1), (E.E_Input_Determine) => True
  | (S.S_R1), (E.E_Input_Fee) => True
  | (S.S_R1), (E.E_Input_FeeReply) => True
  | (S.S_R1), (E.E_Input_Info) => True
  | (S.S_R1), (E.E_Input_InfoReply) => True
  | (S.S_R2 state_left), (E.E_Input_Day) => (((1 : Int) ≤ state_left) ∧ (state_left ≤ (20 : Int)))
  | (S.S_R2 state_left), (E.E_Input_Determine) => (((1 : Int) ≤ state_left) ∧ (state_left ≤ (20 : Int)))
  | (S.S_R2 state_left), (E.E_Input_Fee) => (((1 : Int) ≤ state_left) ∧ (state_left ≤ (20 : Int)))
  | (S.S_R2 state_left), (E.E_Input_FeeReply) => (((1 : Int) ≤ state_left) ∧ (state_left ≤ (20 : Int)))
  | (S.S_R2 state_left), (E.E_Input_Info) => (((1 : Int) ≤ state_left) ∧ (state_left ≤ (20 : Int)))
  | (S.S_R2 state_left), (E.E_Input_InfoReply) => (((1 : Int) ≤ state_left) ∧ (state_left ≤ (20 : Int)))
  | (S.S_R3 state_left), (E.E_Input_Day) => (((1 : Int) ≤ state_left) ∧ (state_left ≤ (20 : Int)))
  | (S.S_R3 state_left), (E.E_Input_Determine) => (((1 : Int) ≤ state_left) ∧ (state_left ≤ (20 : Int)))
  | (S.S_R3 state_left), (E.E_Input_Fee) => (((1 : Int) ≤ state_left) ∧ (state_left ≤ (20 : Int)))
  | (S.S_R3 state_left), (E.E_Input_FeeReply) => (((1 : Int) ≤ state_left) ∧ (state_left ≤ (20 : Int)))
  | (S.S_R3 state_left), (E.E_Input_Info) => (((1 : Int) ≤ state_left) ∧ (state_left ≤ (20 : Int)))
  | (S.S_R3 state_left), (E.E_Input_InfoReply) => (((1 : Int) ≤ state_left) ∧ (state_left ≤ (20 : Int)))
  | (S.S_R4 state_left), (E.E_Input_Day) => (((1 : Int) ≤ state_left) ∧ (state_left ≤ (20 : Int)))
  | (S.S_R4 state_left), (E.E_Input_Determine) => (((1 : Int) ≤ state_left) ∧ (state_left ≤ (20 : Int)))
  | (S.S_R4 state_left), (E.E_Input_Fee) => (((1 : Int) ≤ state_left) ∧ (state_left ≤ (20 : Int)))
  | (S.S_R4 state_left), (E.E_Input_FeeReply) => (((1 : Int) ≤ state_left) ∧ (state_left ≤ (20 : Int)))
  | (S.S_R4 state_left), (E.E_Input_Info) => (((1 : Int) ≤ state_left) ∧ (state_left ≤ (20 : Int)))
  | (S.S_R4 state_left), (E.E_Input_InfoReply) => (((1 : Int) ≤ state_left) ∧ (state_left ≤ (20 : Int)))
  | (S.S_R5 state_left), (E.E_Input_Day) => (((1 : Int) ≤ state_left) ∧ (state_left ≤ (20 : Int)))
  | (S.S_R5 state_left), (E.E_Input_Determine) => (((1 : Int) ≤ state_left) ∧ (state_left ≤ (20 : Int)))
  | (S.S_R5 state_left), (E.E_Input_Fee) => (((1 : Int) ≤ state_left) ∧ (state_left ≤ (20 : Int)))
  | (S.S_R5 state_left), (E.E_Input_FeeReply) => (((1 : Int) ≤ state_left) ∧ (state_left ≤ (20 : Int)))
  | (S.S_R5 state_left), (E.E_Input_Info) => (((1 : Int) ≤ state_left) ∧ (state_left ≤ (20 : Int)))
  | (S.S_R5 state_left), (E.E_Input_InfoReply) => (((1 : Int) ≤ state_left) ∧ (state_left ≤ (20 : Int)))
  | (S.S_R6), (E.E_Input_Day) => True
  | (S.S_R6), (E.E_Input_Determine) => True
  | (S.S_R6), (E.E_Input_Fee) => True
  | (S.S_R6), (E.E_Input_FeeReply) => True
  | (S.S_R6), (E.E_Input_Info) => True
  | (S.S_R6), (E.E_Input_InfoReply) => True
def rules : S → E → List (Arm (Result S W))
  | (S.S_fresh), (E.E_Input_Day) => [⟨True, (Result.commit (S.S_R0 (19 : Int)) [(W.W_Work_Tick)])⟩]
  | (S.S_fresh), (E.E_Input_Determine) => [⟨True, (Result.commit (S.S_R1) [(W.W_Work_Timely)])⟩]
  | (S.S_fresh), (E.E_Input_Fee) => [⟨True, (Result.commit (S.S_R2 (20 : Int)) [(W.W_Work_Accepted)])⟩]
  | (S.S_fresh), (E.E_Input_FeeReply) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_fresh), (E.E_Input_Info) => [⟨True, (Result.commit (S.S_R3 (20 : Int)) [(W.W_Work_Accepted)])⟩]
  | (S.S_fresh), (E.E_Input_InfoReply) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_R0 state_left), (E.E_Input_Day) => [⟨(state_left = (1 : Int)), (Result.commit (S.S_R6) [(W.W_Work_Exhausted)])⟩, ⟨(¬ (state_left = (1 : Int))), (Result.commit (S.S_R0 (state_left - (1 : Int))) [(W.W_Work_Tick)])⟩]
  | (S.S_R0 state_left), (E.E_Input_Determine) => [⟨True, (Result.commit (S.S_R1) [(W.W_Work_Timely)])⟩]
  | (S.S_R0 state_left), (E.E_Input_Fee) => [⟨True, (Result.commit (S.S_R2 state_left) [(W.W_Work_Accepted)])⟩]
  | (S.S_R0 state_left), (E.E_Input_FeeReply) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_R0 state_left), (E.E_Input_Info) => [⟨True, (Result.commit (S.S_R3 state_left) [(W.W_Work_Accepted)])⟩]
  | (S.S_R0 state_left), (E.E_Input_InfoReply) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_R1), (E.E_Input_Day) => [⟨True, (Result.commit (S.S_R1) [(W.W_Work_Met)])⟩]
  | (S.S_R1), (E.E_Input_Determine) => [⟨True, (Result.commit (S.S_R1) [(W.W_Work_Met)])⟩]
  | (S.S_R1), (E.E_Input_Fee) => [⟨True, (Result.commit (S.S_R1) [(W.W_Work_Met)])⟩]
  | (S.S_R1), (E.E_Input_FeeReply) => [⟨True, (Result.commit (S.S_R1) [(W.W_Work_Met)])⟩]
  | (S.S_R1), (E.E_Input_Info) => [⟨True, (Result.commit (S.S_R1) [(W.W_Work_Met)])⟩]
  | (S.S_R1), (E.E_Input_InfoReply) => [⟨True, (Result.commit (S.S_R1) [(W.W_Work_Met)])⟩]
  | (S.S_R2 state_left), (E.E_Input_Day) => [⟨True, (Result.commit (S.S_R2 state_left) [(W.W_Work_Paused)])⟩]
  | (S.S_R2 state_left), (E.E_Input_Determine) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_R2 state_left), (E.E_Input_Fee) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_R2 state_left), (E.E_Input_FeeReply) => [⟨True, (Result.commit (S.S_R0 state_left) [(W.W_Work_Accepted)])⟩]
  | (S.S_R2 state_left), (E.E_Input_Info) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_R2 state_left), (E.E_Input_InfoReply) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_R3 state_left), (E.E_Input_Day) => [⟨True, (Result.commit (S.S_R3 state_left) [(W.W_Work_Paused)])⟩]
  | (S.S_R3 state_left), (E.E_Input_Determine) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_R3 state_left), (E.E_Input_Fee) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_R3 state_left), (E.E_Input_FeeReply) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_R3 state_left), (E.E_Input_Info) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_R3 state_left), (E.E_Input_InfoReply) => [⟨True, (Result.commit (S.S_R4 state_left) [(W.W_Work_Accepted)])⟩]
  | (S.S_R4 state_left), (E.E_Input_Day) => [⟨(state_left = (1 : Int)), (Result.commit (S.S_R6) [(W.W_Work_Exhausted)])⟩, ⟨(¬ (state_left = (1 : Int))), (Result.commit (S.S_R4 (state_left - (1 : Int))) [(W.W_Work_Tick)])⟩]
  | (S.S_R4 state_left), (E.E_Input_Determine) => [⟨True, (Result.commit (S.S_R1) [(W.W_Work_Timely)])⟩]
  | (S.S_R4 state_left), (E.E_Input_Fee) => [⟨True, (Result.commit (S.S_R5 state_left) [(W.W_Work_Accepted)])⟩]
  | (S.S_R4 state_left), (E.E_Input_FeeReply) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_R4 state_left), (E.E_Input_Info) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_R4 state_left), (E.E_Input_InfoReply) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_R5 state_left), (E.E_Input_Day) => [⟨True, (Result.commit (S.S_R5 state_left) [(W.W_Work_Paused)])⟩]
  | (S.S_R5 state_left), (E.E_Input_Determine) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_R5 state_left), (E.E_Input_Fee) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_R5 state_left), (E.E_Input_FeeReply) => [⟨True, (Result.commit (S.S_R4 state_left) [(W.W_Work_Accepted)])⟩]
  | (S.S_R5 state_left), (E.E_Input_Info) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_R5 state_left), (E.E_Input_InfoReply) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_R6), (E.E_Input_Day) => [⟨True, (Result.commit (S.S_R6) [(W.W_Work_Miss)])⟩]
  | (S.S_R6), (E.E_Input_Determine) => [⟨True, (Result.commit (S.S_R6) [(W.W_Work_Miss)])⟩]
  | (S.S_R6), (E.E_Input_Fee) => [⟨True, (Result.commit (S.S_R6) [(W.W_Work_Miss)])⟩]
  | (S.S_R6), (E.E_Input_FeeReply) => [⟨True, (Result.commit (S.S_R6) [(W.W_Work_Miss)])⟩]
  | (S.S_R6), (E.E_Input_Info) => [⟨True, (Result.commit (S.S_R6) [(W.W_Work_Miss)])⟩]
  | (S.S_R6), (E.E_Input_InfoReply) => [⟨True, (Result.commit (S.S_R6) [(W.W_Work_Miss)])⟩]
def required : S → E → Result S W → Prop
  | (S.S_fresh), (E.E_Input_Day), d => True ∧ (True → (match d with | .commit (S.S_R0 next_left) ws => ((S.S_R0 next_left) = (S.S_R0 (19 : Int))) ∧ ws = [(W.W_Work_Tick)] | _ => False))
  | (S.S_fresh), (E.E_Input_Determine), d => True ∧ (True → (match d with | .commit (S.S_R1) ws => ((S.S_R1) = (S.S_R1)) ∧ ws = [(W.W_Work_Timely)] | _ => False))
  | (S.S_fresh), (E.E_Input_Fee), d => True ∧ (True → (match d with | .commit (S.S_R2 next_left) ws => ((S.S_R2 next_left) = (S.S_R2 (20 : Int))) ∧ ws = [(W.W_Work_Accepted)] | _ => False))
  | (S.S_fresh), (E.E_Input_FeeReply), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_fresh), (E.E_Input_Info), d => True ∧ (True → (match d with | .commit (S.S_R3 next_left) ws => ((S.S_R3 next_left) = (S.S_R3 (20 : Int))) ∧ ws = [(W.W_Work_Accepted)] | _ => False))
  | (S.S_fresh), (E.E_Input_InfoReply), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_R0 state_left), (E.E_Input_Day), d => ((state_left = (1 : Int)) ∨ (state_left > (1 : Int))) ∧ ((state_left = (1 : Int)) → (match d with | .commit (S.S_R6) ws => ((S.S_R6) = (S.S_R6)) ∧ ws = [(W.W_Work_Exhausted)] | _ => False)) ∧ ((state_left > (1 : Int)) → (match d with | .commit (S.S_R0 next_left) ws => ((S.S_R0 next_left) = (S.S_R0 (state_left - (1 : Int)))) ∧ ws = [(W.W_Work_Tick)] | _ => False))
  | (S.S_R0 state_left), (E.E_Input_Determine), d => True ∧ (True → (match d with | .commit (S.S_R1) ws => ((S.S_R1) = (S.S_R1)) ∧ ws = [(W.W_Work_Timely)] | _ => False))
  | (S.S_R0 state_left), (E.E_Input_Fee), d => True ∧ (True → (match d with | .commit (S.S_R2 next_left) ws => ((S.S_R2 next_left) = (S.S_R2 state_left)) ∧ ws = [(W.W_Work_Accepted)] | _ => False))
  | (S.S_R0 state_left), (E.E_Input_FeeReply), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_R0 state_left), (E.E_Input_Info), d => True ∧ (True → (match d with | .commit (S.S_R3 next_left) ws => ((S.S_R3 next_left) = (S.S_R3 state_left)) ∧ ws = [(W.W_Work_Accepted)] | _ => False))
  | (S.S_R0 state_left), (E.E_Input_InfoReply), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_R1), (E.E_Input_Day), d => True ∧ (True → (match d with | .commit (S.S_R1) ws => ((S.S_R1) = (S.S_R1)) ∧ ws = [(W.W_Work_Met)] | _ => False))
  | (S.S_R1), (E.E_Input_Determine), d => True ∧ (True → (match d with | .commit (S.S_R1) ws => ((S.S_R1) = (S.S_R1)) ∧ ws = [(W.W_Work_Met)] | _ => False))
  | (S.S_R1), (E.E_Input_Fee), d => True ∧ (True → (match d with | .commit (S.S_R1) ws => ((S.S_R1) = (S.S_R1)) ∧ ws = [(W.W_Work_Met)] | _ => False))
  | (S.S_R1), (E.E_Input_FeeReply), d => True ∧ (True → (match d with | .commit (S.S_R1) ws => ((S.S_R1) = (S.S_R1)) ∧ ws = [(W.W_Work_Met)] | _ => False))
  | (S.S_R1), (E.E_Input_Info), d => True ∧ (True → (match d with | .commit (S.S_R1) ws => ((S.S_R1) = (S.S_R1)) ∧ ws = [(W.W_Work_Met)] | _ => False))
  | (S.S_R1), (E.E_Input_InfoReply), d => True ∧ (True → (match d with | .commit (S.S_R1) ws => ((S.S_R1) = (S.S_R1)) ∧ ws = [(W.W_Work_Met)] | _ => False))
  | (S.S_R2 state_left), (E.E_Input_Day), d => True ∧ (True → (match d with | .commit (S.S_R2 next_left) ws => ((S.S_R2 next_left) = (S.S_R2 state_left)) ∧ ws = [(W.W_Work_Paused)] | _ => False))
  | (S.S_R2 state_left), (E.E_Input_Determine), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_R2 state_left), (E.E_Input_Fee), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_R2 state_left), (E.E_Input_FeeReply), d => True ∧ (True → (match d with | .commit (S.S_R0 next_left) ws => ((S.S_R0 next_left) = (S.S_R0 state_left)) ∧ ws = [(W.W_Work_Accepted)] | _ => False))
  | (S.S_R2 state_left), (E.E_Input_Info), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_R2 state_left), (E.E_Input_InfoReply), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_R3 state_left), (E.E_Input_Day), d => True ∧ (True → (match d with | .commit (S.S_R3 next_left) ws => ((S.S_R3 next_left) = (S.S_R3 state_left)) ∧ ws = [(W.W_Work_Paused)] | _ => False))
  | (S.S_R3 state_left), (E.E_Input_Determine), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_R3 state_left), (E.E_Input_Fee), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_R3 state_left), (E.E_Input_FeeReply), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_R3 state_left), (E.E_Input_Info), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_R3 state_left), (E.E_Input_InfoReply), d => True ∧ (True → (match d with | .commit (S.S_R4 next_left) ws => ((S.S_R4 next_left) = (S.S_R4 state_left)) ∧ ws = [(W.W_Work_Accepted)] | _ => False))
  | (S.S_R4 state_left), (E.E_Input_Day), d => ((state_left = (1 : Int)) ∨ (state_left > (1 : Int))) ∧ ((state_left = (1 : Int)) → (match d with | .commit (S.S_R6) ws => ((S.S_R6) = (S.S_R6)) ∧ ws = [(W.W_Work_Exhausted)] | _ => False)) ∧ ((state_left > (1 : Int)) → (match d with | .commit (S.S_R4 next_left) ws => ((S.S_R4 next_left) = (S.S_R4 (state_left - (1 : Int)))) ∧ ws = [(W.W_Work_Tick)] | _ => False))
  | (S.S_R4 state_left), (E.E_Input_Determine), d => True ∧ (True → (match d with | .commit (S.S_R1) ws => ((S.S_R1) = (S.S_R1)) ∧ ws = [(W.W_Work_Timely)] | _ => False))
  | (S.S_R4 state_left), (E.E_Input_Fee), d => True ∧ (True → (match d with | .commit (S.S_R5 next_left) ws => ((S.S_R5 next_left) = (S.S_R5 state_left)) ∧ ws = [(W.W_Work_Accepted)] | _ => False))
  | (S.S_R4 state_left), (E.E_Input_FeeReply), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_R4 state_left), (E.E_Input_Info), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_R4 state_left), (E.E_Input_InfoReply), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_R5 state_left), (E.E_Input_Day), d => True ∧ (True → (match d with | .commit (S.S_R5 next_left) ws => ((S.S_R5 next_left) = (S.S_R5 state_left)) ∧ ws = [(W.W_Work_Paused)] | _ => False))
  | (S.S_R5 state_left), (E.E_Input_Determine), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_R5 state_left), (E.E_Input_Fee), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_R5 state_left), (E.E_Input_FeeReply), d => True ∧ (True → (match d with | .commit (S.S_R4 next_left) ws => ((S.S_R4 next_left) = (S.S_R4 state_left)) ∧ ws = [(W.W_Work_Accepted)] | _ => False))
  | (S.S_R5 state_left), (E.E_Input_Info), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_R5 state_left), (E.E_Input_InfoReply), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_R6), (E.E_Input_Day), d => True ∧ (True → (match d with | .commit (S.S_R6) ws => ((S.S_R6) = (S.S_R6)) ∧ ws = [(W.W_Work_Miss)] | _ => False))
  | (S.S_R6), (E.E_Input_Determine), d => True ∧ (True → (match d with | .commit (S.S_R6) ws => ((S.S_R6) = (S.S_R6)) ∧ ws = [(W.W_Work_Miss)] | _ => False))
  | (S.S_R6), (E.E_Input_Fee), d => True ∧ (True → (match d with | .commit (S.S_R6) ws => ((S.S_R6) = (S.S_R6)) ∧ ws = [(W.W_Work_Miss)] | _ => False))
  | (S.S_R6), (E.E_Input_FeeReply), d => True ∧ (True → (match d with | .commit (S.S_R6) ws => ((S.S_R6) = (S.S_R6)) ∧ ws = [(W.W_Work_Miss)] | _ => False))
  | (S.S_R6), (E.E_Input_Info), d => True ∧ (True → (match d with | .commit (S.S_R6) ws => ((S.S_R6) = (S.S_R6)) ∧ ws = [(W.W_Work_Miss)] | _ => False))
  | (S.S_R6), (E.E_Input_InfoReply), d => True ∧ (True → (match d with | .commit (S.S_R6) ws => ((S.S_R6) = (S.S_R6)) ∧ ws = [(W.W_Work_Miss)] | _ => False))
def reversible : S → E → Bool
  | (S.S_fresh), (E.E_Input_Day) => false
  | (S.S_fresh), (E.E_Input_Determine) => false
  | (S.S_fresh), (E.E_Input_Fee) => false
  | (S.S_fresh), (E.E_Input_FeeReply) => false
  | (S.S_fresh), (E.E_Input_Info) => false
  | (S.S_fresh), (E.E_Input_InfoReply) => false
  | (S.S_R0 state_left), (E.E_Input_Day) => false
  | (S.S_R0 state_left), (E.E_Input_Determine) => false
  | (S.S_R0 state_left), (E.E_Input_Fee) => false
  | (S.S_R0 state_left), (E.E_Input_FeeReply) => false
  | (S.S_R0 state_left), (E.E_Input_Info) => false
  | (S.S_R0 state_left), (E.E_Input_InfoReply) => false
  | (S.S_R1), (E.E_Input_Day) => false
  | (S.S_R1), (E.E_Input_Determine) => false
  | (S.S_R1), (E.E_Input_Fee) => false
  | (S.S_R1), (E.E_Input_FeeReply) => false
  | (S.S_R1), (E.E_Input_Info) => false
  | (S.S_R1), (E.E_Input_InfoReply) => false
  | (S.S_R2 state_left), (E.E_Input_Day) => false
  | (S.S_R2 state_left), (E.E_Input_Determine) => false
  | (S.S_R2 state_left), (E.E_Input_Fee) => false
  | (S.S_R2 state_left), (E.E_Input_FeeReply) => false
  | (S.S_R2 state_left), (E.E_Input_Info) => false
  | (S.S_R2 state_left), (E.E_Input_InfoReply) => false
  | (S.S_R3 state_left), (E.E_Input_Day) => false
  | (S.S_R3 state_left), (E.E_Input_Determine) => false
  | (S.S_R3 state_left), (E.E_Input_Fee) => false
  | (S.S_R3 state_left), (E.E_Input_FeeReply) => false
  | (S.S_R3 state_left), (E.E_Input_Info) => false
  | (S.S_R3 state_left), (E.E_Input_InfoReply) => false
  | (S.S_R4 state_left), (E.E_Input_Day) => false
  | (S.S_R4 state_left), (E.E_Input_Determine) => false
  | (S.S_R4 state_left), (E.E_Input_Fee) => false
  | (S.S_R4 state_left), (E.E_Input_FeeReply) => false
  | (S.S_R4 state_left), (E.E_Input_Info) => false
  | (S.S_R4 state_left), (E.E_Input_InfoReply) => false
  | (S.S_R5 state_left), (E.E_Input_Day) => false
  | (S.S_R5 state_left), (E.E_Input_Determine) => false
  | (S.S_R5 state_left), (E.E_Input_Fee) => false
  | (S.S_R5 state_left), (E.E_Input_FeeReply) => false
  | (S.S_R5 state_left), (E.E_Input_Info) => false
  | (S.S_R5 state_left), (E.E_Input_InfoReply) => false
  | (S.S_R6), (E.E_Input_Day) => false
  | (S.S_R6), (E.E_Input_Determine) => false
  | (S.S_R6), (E.E_Input_Fee) => false
  | (S.S_R6), (E.E_Input_FeeReply) => false
  | (S.S_R6), (E.E_Input_Info) => false
  | (S.S_R6), (E.E_Input_InfoReply) => false
def typed : S → Prop
  | (S.S_fresh) => True
  | (S.S_R0 state_left) => (((1 : Int) ≤ state_left) ∧ (state_left ≤ (20 : Int)))
  | (S.S_R1) => True
  | (S.S_R2 state_left) => (((1 : Int) ≤ state_left) ∧ (state_left ≤ (20 : Int)))
  | (S.S_R3 state_left) => (((1 : Int) ≤ state_left) ∧ (state_left ≤ (20 : Int)))
  | (S.S_R4 state_left) => (((1 : Int) ≤ state_left) ∧ (state_left ≤ (20 : Int)))
  | (S.S_R5 state_left) => (((1 : Int) ≤ state_left) ∧ (state_left ≤ (20 : Int)))
  | (S.S_R6) => True
def timer : S → Option Nat
  | (S.S_fresh) => none
  | (S.S_R0 state_left) => none
  | (S.S_R1) => none
  | (S.S_R2 state_left) => none
  | (S.S_R3 state_left) => none
  | (S.S_R4 state_left) => none
  | (S.S_R5 state_left) => none
  | (S.S_R6) => none
fox_source "module Study.Inferred\nkey CaseId\ntype Count = Int[1..20]\nsource Input = Day | Determine | Fee | FeeReply | Info | InfoReply\nsink Work = Accepted | Exhausted | Met | Miss | Paused | Tick | Timely\n\nprocess Monitor by CaseId {\n  state R0(left: Count) | R1 | R2(left: Count) | R3(left: Count) | R4(left: Count) | R5(left: Count) | R6\n  start Input.Day -> R0(left = 19) emit Work.Tick\n  start Input.Determine -> R1 emit Work.Timely\n  start Input.Fee -> R2(left = 20) emit Work.Accepted\n  start Input.Info -> R3(left = 20) emit Work.Accepted\n  in R0(left) {\n    on Input.Day {\n      when left == 1 -> R6 emit Work.Exhausted\n      else -> R0(left = left - 1) emit Work.Tick\n    }\n    on Input.Determine -> R1 emit Work.Timely\n    on Input.Fee -> R2(left = left) emit Work.Accepted\n    on Input.Info -> R3(left = left) emit Work.Accepted\n  }\n  in R1 {\n    on Input.Day -> R1 emit Work.Met\n    on Input.Determine -> R1 emit Work.Met\n    on Input.Fee -> R1 emit Work.Met\n    on Input.FeeReply -> R1 emit Work.Met\n    on Input.Info -> R1 emit Work.Met\n    on Input.InfoReply -> R1 emit Work.Met\n  }\n  in R2(left) {\n    on Input.Day -> R2(left = left) emit Work.Paused\n    on Input.FeeReply -> R0(left = left) emit Work.Accepted\n  }\n  in R3(left) {\n    on Input.Day -> R3(left = left) emit Work.Paused\n    on Input.InfoReply -> R4(left = left) emit Work.Accepted\n  }\n  in R4(left) {\n    on Input.Day {\n      when left == 1 -> R6 emit Work.Exhausted\n      else -> R4(left = left - 1) emit Work.Tick\n    }\n    on Input.Determine -> R1 emit Work.Timely\n    on Input.Fee -> R5(left = left) emit Work.Accepted\n  }\n  in R5(left) {\n    on Input.Day -> R5(left = left) emit Work.Paused\n    on Input.FeeReply -> R4(left = left) emit Work.Accepted\n  }\n  in R6 {\n    on Input.Day -> R6 emit Work.Miss\n    on Input.Determine -> R6 emit Work.Miss\n    on Input.Fee -> R6 emit Work.Miss\n    on Input.FeeReply -> R6 emit Work.Miss\n    on Input.Info -> R6 emit Work.Miss\n    on Input.InfoReply -> R6 emit Work.Miss\n  }\n  otherwise reject Unavailable\n}\n\ncontracts complete otherwise reject Unavailable\ncontract Route1 { in fresh on Input.Day must commit R0(left = 19) requests exactly [Work.Tick] }\ncontract Route2 { in fresh on Input.Determine must commit R1 requests exactly [Work.Timely] }\ncontract Route3 { in fresh on Input.Fee must commit R2(left = 20) requests exactly [Work.Accepted] }\ncontract Route4 { in fresh on Input.Info must commit R3(left = 20) requests exactly [Work.Accepted] }\ncontract Route5 { in R0 on Input.Day when state.left == 1 must commit R6 requests exactly [Work.Exhausted] }\ncontract Route6 { in R0 on Input.Day when state.left > 1 must commit R0(left = state.left - 1) requests exactly [Work.Tick] }\ncontract Route7 { in R0 on Input.Determine must commit R1 requests exactly [Work.Timely] }\ncontract Route8 { in R0 on Input.Fee must commit R2(left = state.left) requests exactly [Work.Accepted] }\ncontract Route9 { in R0 on Input.Info must commit R3(left = state.left) requests exactly [Work.Accepted] }\ncontract Route10 { in R1 on Input.Day must commit R1 requests exactly [Work.Met] }\ncontract Route11 { in R1 on Input.Determine must commit R1 requests exactly [Work.Met] }\ncontract Route12 { in R1 on Input.Fee must commit R1 requests exactly [Work.Met] }\ncontract Route13 { in R1 on Input.FeeReply must commit R1 requests exactly [Work.Met] }\ncontract Route14 { in R1 on Input.Info must commit R1 requests exactly [Work.Met] }\ncontract Route15 { in R1 on Input.InfoReply must commit R1 requests exactly [Work.Met] }\ncontract Route16 { in R2 on Input.Day must commit R2(left = state.left) requests exactly [Work.Paused] }\ncontract Route17 { in R2 on Input.FeeReply must commit R0(left = state.left) requests exactly [Work.Accepted] }\ncontract Route18 { in R3 on Input.Day must commit R3(left = state.left) requests exactly [Work.Paused] }\ncontract Route19 { in R3 on Input.InfoReply must commit R4(left = state.left) requests exactly [Work.Accepted] }\ncontract Route20 { in R4 on Input.Day when state.left == 1 must commit R6 requests exactly [Work.Exhausted] }\ncontract Route21 { in R4 on Input.Day when state.left > 1 must commit R4(left = state.left - 1) requests exactly [Work.Tick] }\ncontract Route22 { in R4 on Input.Determine must commit R1 requests exactly [Work.Timely] }\ncontract Route23 { in R4 on Input.Fee must commit R5(left = state.left) requests exactly [Work.Accepted] }\ncontract Route24 { in R5 on Input.Day must commit R5(left = state.left) requests exactly [Work.Paused] }\ncontract Route25 { in R5 on Input.FeeReply must commit R4(left = state.left) requests exactly [Work.Accepted] }\ncontract Route26 { in R6 on Input.Day must commit R6 requests exactly [Work.Miss] }\ncontract Route27 { in R6 on Input.Determine must commit R6 requests exactly [Work.Miss] }\ncontract Route28 { in R6 on Input.Fee must commit R6 requests exactly [Work.Miss] }\ncontract Route29 { in R6 on Input.FeeReply must commit R6 requests exactly [Work.Miss] }\ncontract Route30 { in R6 on Input.Info must commit R6 requests exactly [Work.Miss] }\ncontract Route31 { in R6 on Input.InfoReply must commit R6 requests exactly [Work.Miss] }\n" using "11111111001000010000100000001000000010000100000100001000000010000000100001000010000100001000010000100000000001000000000010000000000000000100001000010000010000100000000000001000000000010000000000100001000010000100001000010011111111111111111111111111111111"
def snapshotBytes : List (List (List Nat)) := [[[109, 111, 100, 117, 108, 101, 32, 83, 116, 117, 100, 121, 46, 73, 110, 102, 101, 114, 114, 101, 100], [107, 101, 121, 32, 67, 97, 115, 101, 73, 100], [116, 121, 112, 101, 32, 67, 111, 117, 110, 116, 32, 61, 32, 73, 110, 116, 91, 49, 46, 46, 50, 48, 93], [115, 111, 117, 114, 99, 101, 32, 73, 110, 112, 117, 116, 32, 61, 32, 68, 97, 121, 32, 124, 32, 68, 101, 116, 101, 114, 109, 105, 110, 101, 32, 124, 32, 70, 101, 101, 32, 124, 32, 70, 101, 101, 82, 101, 112, 108, 121, 32, 124, 32, 73, 110, 102, 111, 32, 124, 32, 73, 110, 102, 111, 82, 101, 112, 108, 121], [115, 105, 110, 107, 32, 87, 111, 114, 107, 32, 61, 32, 65, 99, 99, 101, 112, 116, 101, 100, 32, 124, 32, 69, 120, 104, 97, 117, 115, 116, 101, 100, 32, 124, 32, 77, 101, 116, 32, 124, 32, 77, 105, 115, 115, 32, 124, 32, 80, 97, 117, 115, 101, 100, 32, 124, 32, 84, 105, 99, 107, 32, 124, 32, 84, 105, 109, 101, 108, 121], [], [112, 114, 111, 99, 101, 115, 115, 32, 77, 111, 110, 105, 116, 111, 114, 32, 98, 121, 32, 67, 97, 115, 101, 73, 100, 32, 123], [32, 32, 115, 116, 97, 116, 101, 32, 82, 48, 40, 108, 101, 102, 116, 58, 32, 67, 111, 117, 110, 116, 41, 32, 124, 32, 82, 49, 32, 124, 32, 82, 50, 40, 108, 101, 102, 116, 58, 32, 67, 111, 117, 110, 116, 41, 32, 124, 32, 82, 51, 40, 108, 101, 102, 116, 58, 32, 67, 111, 117, 110, 116, 41, 32, 124, 32, 82, 52, 40, 108, 101, 102, 116, 58, 32, 67, 111, 117, 110, 116, 41, 32, 124, 32, 82, 53, 40, 108, 101, 102, 116, 58, 32, 67, 111, 117, 110, 116, 41, 32, 124, 32, 82, 54], [32, 32, 115, 116, 97, 114, 116, 32, 73, 110, 112, 117, 116, 46, 68, 97, 121, 32, 45, 62, 32, 82, 48, 40, 108, 101, 102, 116, 32, 61, 32, 49, 57, 41, 32, 101, 109, 105, 116, 32, 87, 111, 114, 107, 46, 84, 105, 99, 107], [32, 32, 115, 116, 97, 114, 116, 32, 73, 110, 112, 117, 116, 46, 68, 101, 116, 101, 114, 109, 105, 110, 101, 32, 45, 62, 32, 82, 49, 32, 101, 109, 105, 116, 32, 87, 111, 114, 107, 46, 84, 105, 109, 101, 108, 121], [32, 32, 115, 116, 97, 114, 116, 32, 73, 110, 112, 117, 116, 46, 70, 101, 101, 32, 45, 62, 32, 82, 50, 40, 108, 101, 102, 116, 32, 61, 32, 50, 48, 41, 32, 101, 109, 105, 116, 32, 87, 111, 114, 107, 46, 65, 99, 99, 101, 112, 116, 101, 100], [32, 32, 115, 116, 97, 114, 116, 32, 73, 110, 112, 117, 116, 46, 73, 110, 102, 111, 32, 45, 62, 32, 82, 51, 40, 108, 101, 102, 116, 32, 61, 32, 50, 48, 41, 32, 101, 109, 105, 116, 32, 87, 111, 114, 107, 46, 65, 99, 99, 101, 112, 116, 101, 100], [32, 32, 105, 110, 32, 82, 48, 40, 108, 101, 102, 116, 41, 32, 123], [32, 32, 32, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 68, 97, 121, 32, 123], [32, 32, 32, 32, 32, 32, 119, 104, 101, 110, 32, 108, 101, 102, 116, 32, 61, 61, 32, 49, 32, 45, 62, 32, 82, 54, 32, 101, 109, 105, 116, 32, 87, 111, 114, 107, 46, 69, 120, 104, 97, 117, 115, 116, 101, 100], [32, 32, 32, 32, 32, 32, 101, 108, 115, 101, 32, 45, 62, 32, 82, 48, 40, 108, 101, 102, 116, 32, 61, 32, 108, 101, 102, 116, 32, 45, 32, 49, 41, 32, 101, 109, 105, 116, 32, 87, 111, 114, 107, 46, 84, 105, 99, 107], [32, 32, 32, 32, 125], [32, 32, 32, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 68, 101, 116, 101, 114, 109, 105, 110, 101, 32, 45, 62, 32, 82, 49, 32, 101, 109, 105, 116, 32, 87, 111, 114, 107, 46, 84, 105, 109, 101, 108, 121], [32, 32, 32, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 70, 101, 101, 32, 45, 62, 32, 82, 50, 40, 108, 101, 102, 116, 32, 61, 32, 108, 101, 102, 116, 41, 32, 101, 109, 105, 116, 32, 87, 111, 114, 107, 46, 65, 99, 99, 101, 112, 116, 101, 100], [32, 32, 32, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 73, 110, 102, 111, 32, 45, 62, 32, 82, 51, 40, 108, 101, 102, 116, 32, 61, 32, 108, 101, 102, 116, 41, 32, 101, 109, 105, 116, 32, 87, 111, 114, 107, 46, 65, 99, 99, 101, 112, 116, 101, 100], [32, 32, 125], [32, 32, 105, 110, 32, 82, 49, 32, 123], [32, 32, 32, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 68, 97, 121, 32, 45, 62, 32, 82, 49, 32, 101, 109, 105, 116, 32, 87, 111, 114, 107, 46, 77, 101, 116], [32, 32, 32, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 68, 101, 116, 101, 114, 109, 105, 110, 101, 32, 45, 62, 32, 82, 49, 32, 101, 109, 105, 116, 32, 87, 111, 114, 107, 46, 77, 101, 116], [32, 32, 32, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 70, 101, 101, 32, 45, 62, 32, 82, 49, 32, 101, 109, 105, 116, 32, 87, 111, 114, 107, 46, 77, 101, 116], [32, 32, 32, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 70, 101, 101, 82, 101, 112, 108, 121, 32, 45, 62, 32, 82, 49, 32, 101, 109, 105, 116, 32, 87, 111, 114, 107, 46, 77, 101, 116], [32, 32, 32, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 73, 110, 102, 111, 32, 45, 62, 32, 82, 49, 32, 101, 109, 105, 116, 32, 87, 111, 114, 107, 46, 77, 101, 116], [32, 32, 32, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 73, 110, 102, 111, 82, 101, 112, 108, 121, 32, 45, 62, 32, 82, 49, 32, 101, 109, 105, 116, 32, 87, 111, 114, 107, 46, 77, 101, 116], [32, 32, 125], [32, 32, 105, 110, 32, 82, 50, 40, 108, 101, 102, 116, 41, 32, 123], [32, 32, 32, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 68, 97, 121, 32, 45, 62, 32, 82, 50, 40, 108, 101, 102, 116, 32, 61, 32, 108, 101, 102, 116, 41, 32, 101, 109, 105, 116, 32, 87, 111, 114, 107, 46, 80, 97, 117, 115, 101, 100], [32, 32, 32, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 70, 101, 101, 82, 101, 112, 108, 121, 32, 45, 62, 32, 82, 48, 40, 108, 101, 102, 116, 32, 61, 32, 108, 101, 102, 116, 41, 32, 101, 109, 105, 116, 32, 87, 111, 114, 107, 46, 65, 99, 99, 101, 112, 116, 101, 100], [32, 32, 125], [32, 32, 105, 110, 32, 82, 51, 40, 108, 101, 102, 116, 41, 32, 123], [32, 32, 32, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 68, 97, 121, 32, 45, 62, 32, 82, 51, 40, 108, 101, 102, 116, 32, 61, 32, 108, 101, 102, 116, 41, 32, 101, 109, 105, 116, 32, 87, 111, 114, 107, 46, 80, 97, 117, 115, 101, 100], [32, 32, 32, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 73, 110, 102, 111, 82, 101, 112, 108, 121, 32, 45, 62, 32, 82, 52, 40, 108, 101, 102, 116, 32, 61, 32, 108, 101, 102, 116, 41, 32, 101, 109, 105, 116, 32, 87, 111, 114, 107, 46, 65, 99, 99, 101, 112, 116, 101, 100], [32, 32, 125], [32, 32, 105, 110, 32, 82, 52, 40, 108, 101, 102, 116, 41, 32, 123], [32, 32, 32, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 68, 97, 121, 32, 123], [32, 32, 32, 32, 32, 32, 119, 104, 101, 110, 32, 108, 101, 102, 116, 32, 61, 61, 32, 49, 32, 45, 62, 32, 82, 54, 32, 101, 109, 105, 116, 32, 87, 111, 114, 107, 46, 69, 120, 104, 97, 117, 115, 116, 101, 100], [32, 32, 32, 32, 32, 32, 101, 108, 115, 101, 32, 45, 62, 32, 82, 52, 40, 108, 101, 102, 116, 32, 61, 32, 108, 101, 102, 116, 32, 45, 32, 49, 41, 32, 101, 109, 105, 116, 32, 87, 111, 114, 107, 46, 84, 105, 99, 107], [32, 32, 32, 32, 125], [32, 32, 32, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 68, 101, 116, 101, 114, 109, 105, 110, 101, 32, 45, 62, 32, 82, 49, 32, 101, 109, 105, 116, 32, 87, 111, 114, 107, 46, 84, 105, 109, 101, 108, 121], [32, 32, 32, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 70, 101, 101, 32, 45, 62, 32, 82, 53, 40, 108, 101, 102, 116, 32, 61, 32, 108, 101, 102, 116, 41, 32, 101, 109, 105, 116, 32, 87, 111, 114, 107, 46, 65, 99, 99, 101, 112, 116, 101, 100], [32, 32, 125], [32, 32, 105, 110, 32, 82, 53, 40, 108, 101, 102, 116, 41, 32, 123], [32, 32, 32, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 68, 97, 121, 32, 45, 62, 32, 82, 53, 40, 108, 101, 102, 116, 32, 61, 32, 108, 101, 102, 116, 41, 32, 101, 109, 105, 116, 32, 87, 111, 114, 107, 46, 80, 97, 117, 115, 101, 100], [32, 32, 32, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 70, 101, 101, 82, 101, 112, 108, 121, 32, 45, 62, 32, 82, 52, 40, 108, 101, 102, 116, 32, 61, 32, 108, 101, 102, 116, 41, 32, 101, 109, 105, 116, 32, 87, 111, 114, 107, 46, 65, 99, 99, 101, 112, 116, 101, 100], [32, 32, 125], [32, 32, 105, 110, 32, 82, 54, 32, 123], [32, 32, 32, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 68, 97, 121, 32, 45, 62, 32, 82, 54, 32, 101, 109, 105, 116, 32, 87, 111, 114, 107, 46, 77, 105, 115, 115], [32, 32, 32, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 68, 101, 116, 101, 114, 109, 105, 110, 101, 32, 45, 62, 32, 82, 54, 32, 101, 109, 105, 116, 32, 87, 111, 114, 107, 46, 77, 105, 115, 115], [32, 32, 32, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 70, 101, 101, 32, 45, 62, 32, 82, 54, 32, 101, 109, 105, 116, 32, 87, 111, 114, 107, 46, 77, 105, 115, 115], [32, 32, 32, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 70, 101, 101, 82, 101, 112, 108, 121, 32, 45, 62, 32, 82, 54, 32, 101, 109, 105, 116, 32, 87, 111, 114, 107, 46, 77, 105, 115, 115], [32, 32, 32, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 73, 110, 102, 111, 32, 45, 62, 32, 82, 54, 32, 101, 109, 105, 116, 32, 87, 111, 114, 107, 46, 77, 105, 115, 115], [32, 32, 32, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 73, 110, 102, 111, 82, 101, 112, 108, 121, 32, 45, 62, 32, 82, 54, 32, 101, 109, 105, 116, 32, 87, 111, 114, 107, 46, 77, 105, 115, 115], [32, 32, 125], [32, 32, 111, 116, 104, 101, 114, 119, 105, 115, 101, 32, 114, 101, 106, 101, 99, 116, 32, 85, 110, 97, 118, 97, 105, 108, 97, 98, 108, 101], [125], [], [99, 111, 110, 116, 114, 97, 99, 116, 115, 32, 99, 111, 109, 112, 108, 101, 116, 101, 32, 111, 116, 104, 101, 114, 119, 105, 115, 101, 32, 114, 101, 106, 101, 99, 116, 32, 85, 110, 97, 118, 97, 105, 108, 97, 98, 108, 101], [99, 111, 110, 116, 114, 97, 99, 116, 32, 82, 111, 117, 116, 101, 49, 32, 123, 32, 105, 110, 32, 102, 114, 101, 115, 104, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 68, 97, 121, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 82, 48, 40, 108, 101, 102, 116, 32, 61, 32, 49, 57, 41, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 87, 111, 114, 107, 46, 84, 105, 99, 107, 93, 32, 125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 82, 111, 117, 116, 101, 50, 32, 123, 32, 105, 110, 32, 102, 114, 101, 115, 104, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 68, 101, 116, 101, 114, 109, 105, 110, 101, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 82, 49, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 87, 111, 114, 107, 46, 84, 105, 109, 101, 108, 121, 93, 32, 125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 82, 111, 117, 116, 101, 51, 32, 123, 32, 105, 110, 32, 102, 114, 101, 115, 104, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 70, 101, 101, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 82, 50, 40, 108, 101, 102, 116, 32, 61, 32, 50, 48, 41, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 87, 111, 114, 107, 46, 65, 99, 99, 101, 112, 116, 101, 100, 93, 32, 125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 82, 111, 117, 116, 101, 52, 32, 123, 32, 105, 110, 32, 102, 114, 101, 115, 104, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 73, 110, 102, 111, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 82, 51, 40, 108, 101, 102, 116, 32, 61, 32, 50, 48, 41, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 87, 111, 114, 107, 46, 65, 99, 99, 101, 112, 116, 101, 100, 93, 32, 125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 82, 111, 117, 116, 101, 53, 32, 123, 32, 105, 110, 32, 82, 48, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 68, 97, 121, 32, 119, 104, 101, 110, 32, 115, 116, 97, 116, 101, 46, 108, 101, 102, 116, 32, 61, 61, 32, 49, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 82, 54, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 87, 111, 114, 107, 46, 69, 120, 104, 97, 117, 115, 116, 101, 100, 93, 32, 125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 82, 111, 117, 116, 101, 54, 32, 123, 32, 105, 110, 32, 82, 48, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 68, 97, 121, 32, 119, 104, 101, 110, 32, 115, 116, 97, 116, 101, 46, 108, 101, 102, 116, 32, 62, 32, 49, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 82, 48, 40, 108, 101, 102, 116, 32, 61, 32, 115, 116, 97, 116, 101, 46, 108, 101, 102, 116, 32, 45, 32, 49, 41, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 87, 111, 114, 107, 46, 84, 105, 99, 107, 93, 32, 125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 82, 111, 117, 116, 101, 55, 32, 123, 32, 105, 110, 32, 82, 48, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 68, 101, 116, 101, 114, 109, 105, 110, 101, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 82, 49, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 87, 111, 114, 107, 46, 84, 105, 109, 101, 108, 121, 93, 32, 125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 82, 111, 117, 116, 101, 56, 32, 123, 32, 105, 110, 32, 82, 48, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 70, 101, 101, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 82, 50, 40, 108, 101, 102, 116, 32, 61, 32, 115, 116, 97, 116, 101, 46, 108, 101, 102, 116, 41, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 87, 111, 114, 107, 46, 65, 99, 99, 101, 112, 116, 101, 100, 93, 32, 125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 82, 111, 117, 116, 101, 57, 32, 123, 32, 105, 110, 32, 82, 48, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 73, 110, 102, 111, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 82, 51, 40, 108, 101, 102, 116, 32, 61, 32, 115, 116, 97, 116, 101, 46, 108, 101, 102, 116, 41, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 87, 111, 114, 107, 46, 65, 99, 99, 101, 112, 116, 101, 100, 93, 32, 125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 82, 111, 117, 116, 101, 49, 48, 32, 123, 32, 105, 110, 32, 82, 49, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 68, 97, 121, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 82, 49, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 87, 111, 114, 107, 46, 77, 101, 116, 93, 32, 125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 82, 111, 117, 116, 101, 49, 49, 32, 123, 32, 105, 110, 32, 82, 49, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 68, 101, 116, 101, 114, 109, 105, 110, 101, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 82, 49, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 87, 111, 114, 107, 46, 77, 101, 116, 93, 32, 125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 82, 111, 117, 116, 101, 49, 50, 32, 123, 32, 105, 110, 32, 82, 49, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 70, 101, 101, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 82, 49, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 87, 111, 114, 107, 46, 77, 101, 116, 93, 32, 125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 82, 111, 117, 116, 101, 49, 51, 32, 123, 32, 105, 110, 32, 82, 49, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 70, 101, 101, 82, 101, 112, 108, 121, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 82, 49, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 87, 111, 114, 107, 46, 77, 101, 116, 93, 32, 125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 82, 111, 117, 116, 101, 49, 52, 32, 123, 32, 105, 110, 32, 82, 49, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 73, 110, 102, 111, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 82, 49, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 87, 111, 114, 107, 46, 77, 101, 116, 93, 32, 125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 82, 111, 117, 116, 101, 49, 53, 32, 123, 32, 105, 110, 32, 82, 49, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 73, 110, 102, 111, 82, 101, 112, 108, 121, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 82, 49, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 87, 111, 114, 107, 46, 77, 101, 116, 93, 32, 125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 82, 111, 117, 116, 101, 49, 54, 32, 123, 32, 105, 110, 32, 82, 50, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 68, 97, 121, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 82, 50, 40, 108, 101, 102, 116, 32, 61, 32, 115, 116, 97, 116, 101, 46, 108, 101, 102, 116, 41, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 87, 111, 114, 107, 46, 80, 97, 117, 115, 101, 100, 93, 32, 125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 82, 111, 117, 116, 101, 49, 55, 32, 123, 32, 105, 110, 32, 82, 50, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 70, 101, 101, 82, 101, 112, 108, 121, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 82, 48, 40, 108, 101, 102, 116, 32, 61, 32, 115, 116, 97, 116, 101, 46, 108, 101, 102, 116, 41, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 87, 111, 114, 107, 46, 65, 99, 99, 101, 112, 116, 101, 100, 93, 32, 125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 82, 111, 117, 116, 101, 49, 56, 32, 123, 32, 105, 110, 32, 82, 51, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 68, 97, 121, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 82, 51, 40, 108, 101, 102, 116, 32, 61, 32, 115, 116, 97, 116, 101, 46, 108, 101, 102, 116, 41, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 87, 111, 114, 107, 46, 80, 97, 117, 115, 101, 100, 93, 32, 125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 82, 111, 117, 116, 101, 49, 57, 32, 123, 32, 105, 110, 32, 82, 51, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 73, 110, 102, 111, 82, 101, 112, 108, 121, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 82, 52, 40, 108, 101, 102, 116, 32, 61, 32, 115, 116, 97, 116, 101, 46, 108, 101, 102, 116, 41, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 87, 111, 114, 107, 46, 65, 99, 99, 101, 112, 116, 101, 100, 93, 32, 125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 82, 111, 117, 116, 101, 50, 48, 32, 123, 32, 105, 110, 32, 82, 52, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 68, 97, 121, 32, 119, 104, 101, 110, 32, 115, 116, 97, 116, 101, 46, 108, 101, 102, 116, 32, 61, 61, 32, 49, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 82, 54, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 87, 111, 114, 107, 46, 69, 120, 104, 97, 117, 115, 116, 101, 100, 93, 32, 125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 82, 111, 117, 116, 101, 50, 49, 32, 123, 32, 105, 110, 32, 82, 52, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 68, 97, 121, 32, 119, 104, 101, 110, 32, 115, 116, 97, 116, 101, 46, 108, 101, 102, 116, 32, 62, 32, 49, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 82, 52, 40, 108, 101, 102, 116, 32, 61, 32, 115, 116, 97, 116, 101, 46, 108, 101, 102, 116, 32, 45, 32, 49, 41, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 87, 111, 114, 107, 46, 84, 105, 99, 107, 93, 32, 125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 82, 111, 117, 116, 101, 50, 50, 32, 123, 32, 105, 110, 32, 82, 52, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 68, 101, 116, 101, 114, 109, 105, 110, 101, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 82, 49, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 87, 111, 114, 107, 46, 84, 105, 109, 101, 108, 121, 93, 32, 125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 82, 111, 117, 116, 101, 50, 51, 32, 123, 32, 105, 110, 32, 82, 52, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 70, 101, 101, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 82, 53, 40, 108, 101, 102, 116, 32, 61, 32, 115, 116, 97, 116, 101, 46, 108, 101, 102, 116, 41, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 87, 111, 114, 107, 46, 65, 99, 99, 101, 112, 116, 101, 100, 93, 32, 125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 82, 111, 117, 116, 101, 50, 52, 32, 123, 32, 105, 110, 32, 82, 53, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 68, 97, 121, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 82, 53, 40, 108, 101, 102, 116, 32, 61, 32, 115, 116, 97, 116, 101, 46, 108, 101, 102, 116, 41, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 87, 111, 114, 107, 46, 80, 97, 117, 115, 101, 100, 93, 32, 125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 82, 111, 117, 116, 101, 50, 53, 32, 123, 32, 105, 110, 32, 82, 53, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 70, 101, 101, 82, 101, 112, 108, 121, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 82, 52, 40, 108, 101, 102, 116, 32, 61, 32, 115, 116, 97, 116, 101, 46, 108, 101, 102, 116, 41, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 87, 111, 114, 107, 46, 65, 99, 99, 101, 112, 116, 101, 100, 93, 32, 125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 82, 111, 117, 116, 101, 50, 54, 32, 123, 32, 105, 110, 32, 82, 54, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 68, 97, 121, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 82, 54, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 87, 111, 114, 107, 46, 77, 105, 115, 115, 93, 32, 125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 82, 111, 117, 116, 101, 50, 55, 32, 123, 32, 105, 110, 32, 82, 54, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 68, 101, 116, 101, 114, 109, 105, 110, 101, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 82, 54, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 87, 111, 114, 107, 46, 77, 105, 115, 115, 93, 32, 125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 82, 111, 117, 116, 101, 50, 56, 32, 123, 32, 105, 110, 32, 82, 54, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 70, 101, 101, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 82, 54, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 87, 111, 114, 107, 46, 77, 105, 115, 115, 93, 32, 125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 82, 111, 117, 116, 101, 50, 57, 32, 123, 32, 105, 110, 32, 82, 54, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 70, 101, 101, 82, 101, 112, 108, 121, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 82, 54, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 87, 111, 114, 107, 46, 77, 105, 115, 115, 93, 32, 125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 82, 111, 117, 116, 101, 51, 48, 32, 123, 32, 105, 110, 32, 82, 54, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 73, 110, 102, 111, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 82, 54, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 87, 111, 114, 107, 46, 77, 105, 115, 115, 93, 32, 125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 82, 111, 117, 116, 101, 51, 49, 32, 123, 32, 105, 110, 32, 82, 54, 32, 111, 110, 32, 73, 110, 112, 117, 116, 46, 73, 110, 102, 111, 82, 101, 112, 108, 121, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 82, 54, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 87, 111, 114, 107, 46, 77, 105, 115, 115, 93, 32, 125], []]]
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
-- inhabited R0
theorem vc1 : Query.Valid ({ label := "inhabited R0", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([("state_left", 1)] : Assignment) (by rfl)
-- inhabited R1
theorem vc2 : Query.Valid ({ label := "inhabited R1", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- inhabited R2
theorem vc3 : Query.Valid ({ label := "inhabited R2", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([("state_left", 1)] : Assignment) (by rfl)
-- inhabited R3
theorem vc4 : Query.Valid ({ label := "inhabited R3", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([("state_left", 1)] : Assignment) (by rfl)
-- inhabited R4
theorem vc5 : Query.Valid ({ label := "inhabited R4", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([("state_left", 1)] : Assignment) (by rfl)
-- inhabited R5
theorem vc6 : Query.Valid ({ label := "inhabited R5", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([("state_left", 1)] : Assignment) (by rfl)
-- inhabited R6
theorem vc7 : Query.Valid ({ label := "inhabited R6", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- fresh / Input.Day guard gap
theorem vc8 : Query.Valid ({ label := "fresh / Input.Day guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Input.Day contract gap
theorem vc9 : Query.Valid ({ label := "fresh / Input.Day contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Input.Day line 9 feasible branch
theorem vc10 : Query.Valid ({ label := "fresh / Input.Day line 9 feasible branch", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- fresh / Input.Day line 9 output range
theorem vc11 : Query.Valid ({ label := "fresh / Input.Day line 9 output range", formula := Fox.Expr.op "not" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 19)) (Fox.Expr.op "<=" (Fox.Expr.num 19) (Fox.Expr.num 20))) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Input.Day line 9 contract Route1
theorem vc12 : Query.Valid ({ label := "fresh / Input.Day line 9 contract Route1", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.op "==" (Fox.Expr.num 19) (Fox.Expr.num 19))) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Input.Determine guard gap
theorem vc13 : Query.Valid ({ label := "fresh / Input.Determine guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Input.Determine contract gap
theorem vc14 : Query.Valid ({ label := "fresh / Input.Determine contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Input.Determine line 10 feasible branch
theorem vc15 : Query.Valid ({ label := "fresh / Input.Determine line 10 feasible branch", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- fresh / Input.Determine line 10 output range
theorem vc16 : Query.Valid ({ label := "fresh / Input.Determine line 10 output range", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Input.Determine line 10 contract Route2
theorem vc17 : Query.Valid ({ label := "fresh / Input.Determine line 10 contract Route2", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Input.Fee guard gap
theorem vc18 : Query.Valid ({ label := "fresh / Input.Fee guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Input.Fee contract gap
theorem vc19 : Query.Valid ({ label := "fresh / Input.Fee contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Input.Fee line 11 feasible branch
theorem vc20 : Query.Valid ({ label := "fresh / Input.Fee line 11 feasible branch", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- fresh / Input.Fee line 11 output range
theorem vc21 : Query.Valid ({ label := "fresh / Input.Fee line 11 output range", formula := Fox.Expr.op "not" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 20)) (Fox.Expr.op "<=" (Fox.Expr.num 20) (Fox.Expr.num 20))) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Input.Fee line 11 contract Route3
theorem vc22 : Query.Valid ({ label := "fresh / Input.Fee line 11 contract Route3", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.op "==" (Fox.Expr.num 20) (Fox.Expr.num 20))) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Input.FeeReply guard gap
theorem vc23 : Query.Valid ({ label := "fresh / Input.FeeReply guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Input.FeeReply contract gap
theorem vc24 : Query.Valid ({ label := "fresh / Input.FeeReply contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Input.FeeReply line 7 contract fallback
theorem vc25 : Query.Valid ({ label := "fresh / Input.FeeReply line 7 contract fallback", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Input.Info guard gap
theorem vc26 : Query.Valid ({ label := "fresh / Input.Info guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Input.Info contract gap
theorem vc27 : Query.Valid ({ label := "fresh / Input.Info contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Input.Info line 12 feasible branch
theorem vc28 : Query.Valid ({ label := "fresh / Input.Info line 12 feasible branch", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- fresh / Input.Info line 12 output range
theorem vc29 : Query.Valid ({ label := "fresh / Input.Info line 12 output range", formula := Fox.Expr.op "not" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 20)) (Fox.Expr.op "<=" (Fox.Expr.num 20) (Fox.Expr.num 20))) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Input.Info line 12 contract Route4
theorem vc30 : Query.Valid ({ label := "fresh / Input.Info line 12 contract Route4", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.op "==" (Fox.Expr.num 20) (Fox.Expr.num 20))) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Input.InfoReply guard gap
theorem vc31 : Query.Valid ({ label := "fresh / Input.InfoReply guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Input.InfoReply contract gap
theorem vc32 : Query.Valid ({ label := "fresh / Input.InfoReply contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Input.InfoReply line 7 contract fallback
theorem vc33 : Query.Valid ({ label := "fresh / Input.InfoReply line 7 contract fallback", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R0 / Input.Day guard gap
theorem vc34 : Query.Valid ({ label := "R0 / Input.Day guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "==" (Fox.Expr.var "state_left") (Fox.Expr.num 1)) (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.var "state_left") (Fox.Expr.num 1)) (Fox.Expr.truth true))) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R0 / Input.Day contract gap
theorem vc35 : Query.Valid ({ label := "R0 / Input.Day contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "==" (Fox.Expr.var "state_left") (Fox.Expr.num 1)) (Fox.Expr.op ">" (Fox.Expr.var "state_left") (Fox.Expr.num 1))) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R0 / Input.Day line 15 feasible branch
theorem vc36 : Query.Valid ({ label := "R0 / Input.Day line 15 feasible branch", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "==" (Fox.Expr.var "state_left") (Fox.Expr.num 1)), witness := true } : Query) := by
  exact Exists.intro ([("state_left", 1)] : Assignment) (by rfl)
-- R0 / Input.Day line 15 guard overlap
theorem vc37 : Query.Valid ({ label := "R0 / Input.Day line 15 guard overlap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "and" (Fox.Expr.op "==" (Fox.Expr.var "state_left") (Fox.Expr.num 1)) (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.var "state_left") (Fox.Expr.num 1)) (Fox.Expr.truth true))), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R0 / Input.Day line 15 output range
theorem vc38 : Query.Valid ({ label := "R0 / Input.Day line 15 output range", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "and" (Fox.Expr.op "==" (Fox.Expr.var "state_left") (Fox.Expr.num 1)) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true))), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R0 / Input.Day line 15 contract Route5
theorem vc39 : Query.Valid ({ label := "R0 / Input.Day line 15 contract Route5", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "and" (Fox.Expr.op "==" (Fox.Expr.var "state_left") (Fox.Expr.num 1)) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.var "state_left") (Fox.Expr.num 1)) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true))), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R0 / Input.Day line 15 contract Route6
theorem vc40 : Query.Valid ({ label := "R0 / Input.Day line 15 contract Route6", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "and" (Fox.Expr.op "==" (Fox.Expr.var "state_left") (Fox.Expr.num 1)) (Fox.Expr.op "not" (Fox.Expr.op "not" (Fox.Expr.op ">" (Fox.Expr.var "state_left") (Fox.Expr.num 1)) (Fox.Expr.truth true)) (Fox.Expr.truth true))), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R0 / Input.Day line 16 feasible branch
theorem vc41 : Query.Valid ({ label := "R0 / Input.Day line 16 feasible branch", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.var "state_left") (Fox.Expr.num 1)) (Fox.Expr.truth true)), witness := true } : Query) := by
  exact Exists.intro ([("state_left", 2)] : Assignment) (by rfl)
-- R0 / Input.Day line 16 output range
theorem vc42 : Query.Valid ({ label := "R0 / Input.Day line 16 output range", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "and" (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.var "state_left") (Fox.Expr.num 1)) (Fox.Expr.truth true)) (Fox.Expr.op "not" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.op "-" (Fox.Expr.var "state_left") (Fox.Expr.num 1))) (Fox.Expr.op "<=" (Fox.Expr.op "-" (Fox.Expr.var "state_left") (Fox.Expr.num 1)) (Fox.Expr.num 20))) (Fox.Expr.truth true))), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R0 / Input.Day line 16 contract Route5
theorem vc43 : Query.Valid ({ label := "R0 / Input.Day line 16 contract Route5", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "and" (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.var "state_left") (Fox.Expr.num 1)) (Fox.Expr.truth true)) (Fox.Expr.op "not" (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.var "state_left") (Fox.Expr.num 1)) (Fox.Expr.truth true)) (Fox.Expr.truth true))), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R0 / Input.Day line 16 contract Route6
theorem vc44 : Query.Valid ({ label := "R0 / Input.Day line 16 contract Route6", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "and" (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.var "state_left") (Fox.Expr.num 1)) (Fox.Expr.truth true)) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.op ">" (Fox.Expr.var "state_left") (Fox.Expr.num 1)) (Fox.Expr.truth true)) (Fox.Expr.op "==" (Fox.Expr.op "-" (Fox.Expr.var "state_left") (Fox.Expr.num 1)) (Fox.Expr.op "-" (Fox.Expr.var "state_left") (Fox.Expr.num 1)))) (Fox.Expr.truth true))), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R0 / Input.Determine guard gap
theorem vc45 : Query.Valid ({ label := "R0 / Input.Determine guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R0 / Input.Determine contract gap
theorem vc46 : Query.Valid ({ label := "R0 / Input.Determine contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R0 / Input.Determine line 18 feasible branch
theorem vc47 : Query.Valid ({ label := "R0 / Input.Determine line 18 feasible branch", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([("state_left", 1)] : Assignment) (by rfl)
-- R0 / Input.Determine line 18 output range
theorem vc48 : Query.Valid ({ label := "R0 / Input.Determine line 18 output range", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R0 / Input.Determine line 18 contract Route7
theorem vc49 : Query.Valid ({ label := "R0 / Input.Determine line 18 contract Route7", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R0 / Input.Fee guard gap
theorem vc50 : Query.Valid ({ label := "R0 / Input.Fee guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R0 / Input.Fee contract gap
theorem vc51 : Query.Valid ({ label := "R0 / Input.Fee contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R0 / Input.Fee line 19 feasible branch
theorem vc52 : Query.Valid ({ label := "R0 / Input.Fee line 19 feasible branch", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([("state_left", 1)] : Assignment) (by rfl)
-- R0 / Input.Fee line 19 output range
theorem vc53 : Query.Valid ({ label := "R0 / Input.Fee line 19 output range", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R0 / Input.Fee line 19 contract Route8
theorem vc54 : Query.Valid ({ label := "R0 / Input.Fee line 19 contract Route8", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.op "==" (Fox.Expr.var "state_left") (Fox.Expr.var "state_left"))) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R0 / Input.FeeReply guard gap
theorem vc55 : Query.Valid ({ label := "R0 / Input.FeeReply guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R0 / Input.FeeReply contract gap
theorem vc56 : Query.Valid ({ label := "R0 / Input.FeeReply contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R0 / Input.FeeReply line 7 contract fallback
theorem vc57 : Query.Valid ({ label := "R0 / Input.FeeReply line 7 contract fallback", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R0 / Input.Info guard gap
theorem vc58 : Query.Valid ({ label := "R0 / Input.Info guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R0 / Input.Info contract gap
theorem vc59 : Query.Valid ({ label := "R0 / Input.Info contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R0 / Input.Info line 20 feasible branch
theorem vc60 : Query.Valid ({ label := "R0 / Input.Info line 20 feasible branch", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([("state_left", 1)] : Assignment) (by rfl)
-- R0 / Input.Info line 20 output range
theorem vc61 : Query.Valid ({ label := "R0 / Input.Info line 20 output range", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R0 / Input.Info line 20 contract Route9
theorem vc62 : Query.Valid ({ label := "R0 / Input.Info line 20 contract Route9", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.op "==" (Fox.Expr.var "state_left") (Fox.Expr.var "state_left"))) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R0 / Input.InfoReply guard gap
theorem vc63 : Query.Valid ({ label := "R0 / Input.InfoReply guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R0 / Input.InfoReply contract gap
theorem vc64 : Query.Valid ({ label := "R0 / Input.InfoReply contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R0 / Input.InfoReply line 7 contract fallback
theorem vc65 : Query.Valid ({ label := "R0 / Input.InfoReply line 7 contract fallback", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R1 / Input.Day guard gap
theorem vc66 : Query.Valid ({ label := "R1 / Input.Day guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R1 / Input.Day contract gap
theorem vc67 : Query.Valid ({ label := "R1 / Input.Day contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R1 / Input.Day line 23 feasible branch
theorem vc68 : Query.Valid ({ label := "R1 / Input.Day line 23 feasible branch", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- R1 / Input.Day line 23 output range
theorem vc69 : Query.Valid ({ label := "R1 / Input.Day line 23 output range", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R1 / Input.Day line 23 contract Route10
theorem vc70 : Query.Valid ({ label := "R1 / Input.Day line 23 contract Route10", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R1 / Input.Determine guard gap
theorem vc71 : Query.Valid ({ label := "R1 / Input.Determine guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R1 / Input.Determine contract gap
theorem vc72 : Query.Valid ({ label := "R1 / Input.Determine contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R1 / Input.Determine line 24 feasible branch
theorem vc73 : Query.Valid ({ label := "R1 / Input.Determine line 24 feasible branch", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- R1 / Input.Determine line 24 output range
theorem vc74 : Query.Valid ({ label := "R1 / Input.Determine line 24 output range", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R1 / Input.Determine line 24 contract Route11
theorem vc75 : Query.Valid ({ label := "R1 / Input.Determine line 24 contract Route11", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R1 / Input.Fee guard gap
theorem vc76 : Query.Valid ({ label := "R1 / Input.Fee guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R1 / Input.Fee contract gap
theorem vc77 : Query.Valid ({ label := "R1 / Input.Fee contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R1 / Input.Fee line 25 feasible branch
theorem vc78 : Query.Valid ({ label := "R1 / Input.Fee line 25 feasible branch", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- R1 / Input.Fee line 25 output range
theorem vc79 : Query.Valid ({ label := "R1 / Input.Fee line 25 output range", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R1 / Input.Fee line 25 contract Route12
theorem vc80 : Query.Valid ({ label := "R1 / Input.Fee line 25 contract Route12", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R1 / Input.FeeReply guard gap
theorem vc81 : Query.Valid ({ label := "R1 / Input.FeeReply guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R1 / Input.FeeReply contract gap
theorem vc82 : Query.Valid ({ label := "R1 / Input.FeeReply contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R1 / Input.FeeReply line 26 feasible branch
theorem vc83 : Query.Valid ({ label := "R1 / Input.FeeReply line 26 feasible branch", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- R1 / Input.FeeReply line 26 output range
theorem vc84 : Query.Valid ({ label := "R1 / Input.FeeReply line 26 output range", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R1 / Input.FeeReply line 26 contract Route13
theorem vc85 : Query.Valid ({ label := "R1 / Input.FeeReply line 26 contract Route13", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R1 / Input.Info guard gap
theorem vc86 : Query.Valid ({ label := "R1 / Input.Info guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R1 / Input.Info contract gap
theorem vc87 : Query.Valid ({ label := "R1 / Input.Info contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R1 / Input.Info line 27 feasible branch
theorem vc88 : Query.Valid ({ label := "R1 / Input.Info line 27 feasible branch", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- R1 / Input.Info line 27 output range
theorem vc89 : Query.Valid ({ label := "R1 / Input.Info line 27 output range", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R1 / Input.Info line 27 contract Route14
theorem vc90 : Query.Valid ({ label := "R1 / Input.Info line 27 contract Route14", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R1 / Input.InfoReply guard gap
theorem vc91 : Query.Valid ({ label := "R1 / Input.InfoReply guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R1 / Input.InfoReply contract gap
theorem vc92 : Query.Valid ({ label := "R1 / Input.InfoReply contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R1 / Input.InfoReply line 28 feasible branch
theorem vc93 : Query.Valid ({ label := "R1 / Input.InfoReply line 28 feasible branch", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- R1 / Input.InfoReply line 28 output range
theorem vc94 : Query.Valid ({ label := "R1 / Input.InfoReply line 28 output range", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R1 / Input.InfoReply line 28 contract Route15
theorem vc95 : Query.Valid ({ label := "R1 / Input.InfoReply line 28 contract Route15", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R2 / Input.Day guard gap
theorem vc96 : Query.Valid ({ label := "R2 / Input.Day guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R2 / Input.Day contract gap
theorem vc97 : Query.Valid ({ label := "R2 / Input.Day contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R2 / Input.Day line 31 feasible branch
theorem vc98 : Query.Valid ({ label := "R2 / Input.Day line 31 feasible branch", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([("state_left", 1)] : Assignment) (by rfl)
-- R2 / Input.Day line 31 output range
theorem vc99 : Query.Valid ({ label := "R2 / Input.Day line 31 output range", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R2 / Input.Day line 31 contract Route16
theorem vc100 : Query.Valid ({ label := "R2 / Input.Day line 31 contract Route16", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.op "==" (Fox.Expr.var "state_left") (Fox.Expr.var "state_left"))) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R2 / Input.Determine guard gap
theorem vc101 : Query.Valid ({ label := "R2 / Input.Determine guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R2 / Input.Determine contract gap
theorem vc102 : Query.Valid ({ label := "R2 / Input.Determine contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R2 / Input.Determine line 7 contract fallback
theorem vc103 : Query.Valid ({ label := "R2 / Input.Determine line 7 contract fallback", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R2 / Input.Fee guard gap
theorem vc104 : Query.Valid ({ label := "R2 / Input.Fee guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R2 / Input.Fee contract gap
theorem vc105 : Query.Valid ({ label := "R2 / Input.Fee contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R2 / Input.Fee line 7 contract fallback
theorem vc106 : Query.Valid ({ label := "R2 / Input.Fee line 7 contract fallback", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R2 / Input.FeeReply guard gap
theorem vc107 : Query.Valid ({ label := "R2 / Input.FeeReply guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R2 / Input.FeeReply contract gap
theorem vc108 : Query.Valid ({ label := "R2 / Input.FeeReply contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R2 / Input.FeeReply line 32 feasible branch
theorem vc109 : Query.Valid ({ label := "R2 / Input.FeeReply line 32 feasible branch", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([("state_left", 1)] : Assignment) (by rfl)
-- R2 / Input.FeeReply line 32 output range
theorem vc110 : Query.Valid ({ label := "R2 / Input.FeeReply line 32 output range", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R2 / Input.FeeReply line 32 contract Route17
theorem vc111 : Query.Valid ({ label := "R2 / Input.FeeReply line 32 contract Route17", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.op "==" (Fox.Expr.var "state_left") (Fox.Expr.var "state_left"))) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R2 / Input.Info guard gap
theorem vc112 : Query.Valid ({ label := "R2 / Input.Info guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R2 / Input.Info contract gap
theorem vc113 : Query.Valid ({ label := "R2 / Input.Info contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R2 / Input.Info line 7 contract fallback
theorem vc114 : Query.Valid ({ label := "R2 / Input.Info line 7 contract fallback", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R2 / Input.InfoReply guard gap
theorem vc115 : Query.Valid ({ label := "R2 / Input.InfoReply guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R2 / Input.InfoReply contract gap
theorem vc116 : Query.Valid ({ label := "R2 / Input.InfoReply contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R2 / Input.InfoReply line 7 contract fallback
theorem vc117 : Query.Valid ({ label := "R2 / Input.InfoReply line 7 contract fallback", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R3 / Input.Day guard gap
theorem vc118 : Query.Valid ({ label := "R3 / Input.Day guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R3 / Input.Day contract gap
theorem vc119 : Query.Valid ({ label := "R3 / Input.Day contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R3 / Input.Day line 35 feasible branch
theorem vc120 : Query.Valid ({ label := "R3 / Input.Day line 35 feasible branch", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([("state_left", 1)] : Assignment) (by rfl)
-- R3 / Input.Day line 35 output range
theorem vc121 : Query.Valid ({ label := "R3 / Input.Day line 35 output range", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R3 / Input.Day line 35 contract Route18
theorem vc122 : Query.Valid ({ label := "R3 / Input.Day line 35 contract Route18", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.op "==" (Fox.Expr.var "state_left") (Fox.Expr.var "state_left"))) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R3 / Input.Determine guard gap
theorem vc123 : Query.Valid ({ label := "R3 / Input.Determine guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R3 / Input.Determine contract gap
theorem vc124 : Query.Valid ({ label := "R3 / Input.Determine contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R3 / Input.Determine line 7 contract fallback
theorem vc125 : Query.Valid ({ label := "R3 / Input.Determine line 7 contract fallback", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R3 / Input.Fee guard gap
theorem vc126 : Query.Valid ({ label := "R3 / Input.Fee guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R3 / Input.Fee contract gap
theorem vc127 : Query.Valid ({ label := "R3 / Input.Fee contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R3 / Input.Fee line 7 contract fallback
theorem vc128 : Query.Valid ({ label := "R3 / Input.Fee line 7 contract fallback", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R3 / Input.FeeReply guard gap
theorem vc129 : Query.Valid ({ label := "R3 / Input.FeeReply guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R3 / Input.FeeReply contract gap
theorem vc130 : Query.Valid ({ label := "R3 / Input.FeeReply contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R3 / Input.FeeReply line 7 contract fallback
theorem vc131 : Query.Valid ({ label := "R3 / Input.FeeReply line 7 contract fallback", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R3 / Input.Info guard gap
theorem vc132 : Query.Valid ({ label := "R3 / Input.Info guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R3 / Input.Info contract gap
theorem vc133 : Query.Valid ({ label := "R3 / Input.Info contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R3 / Input.Info line 7 contract fallback
theorem vc134 : Query.Valid ({ label := "R3 / Input.Info line 7 contract fallback", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R3 / Input.InfoReply guard gap
theorem vc135 : Query.Valid ({ label := "R3 / Input.InfoReply guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R3 / Input.InfoReply contract gap
theorem vc136 : Query.Valid ({ label := "R3 / Input.InfoReply contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R3 / Input.InfoReply line 36 feasible branch
theorem vc137 : Query.Valid ({ label := "R3 / Input.InfoReply line 36 feasible branch", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([("state_left", 1)] : Assignment) (by rfl)
-- R3 / Input.InfoReply line 36 output range
theorem vc138 : Query.Valid ({ label := "R3 / Input.InfoReply line 36 output range", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R3 / Input.InfoReply line 36 contract Route19
theorem vc139 : Query.Valid ({ label := "R3 / Input.InfoReply line 36 contract Route19", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.op "==" (Fox.Expr.var "state_left") (Fox.Expr.var "state_left"))) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R4 / Input.Day guard gap
theorem vc140 : Query.Valid ({ label := "R4 / Input.Day guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "==" (Fox.Expr.var "state_left") (Fox.Expr.num 1)) (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.var "state_left") (Fox.Expr.num 1)) (Fox.Expr.truth true))) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R4 / Input.Day contract gap
theorem vc141 : Query.Valid ({ label := "R4 / Input.Day contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "==" (Fox.Expr.var "state_left") (Fox.Expr.num 1)) (Fox.Expr.op ">" (Fox.Expr.var "state_left") (Fox.Expr.num 1))) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R4 / Input.Day line 40 feasible branch
theorem vc142 : Query.Valid ({ label := "R4 / Input.Day line 40 feasible branch", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "==" (Fox.Expr.var "state_left") (Fox.Expr.num 1)), witness := true } : Query) := by
  exact Exists.intro ([("state_left", 1)] : Assignment) (by rfl)
-- R4 / Input.Day line 40 guard overlap
theorem vc143 : Query.Valid ({ label := "R4 / Input.Day line 40 guard overlap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "and" (Fox.Expr.op "==" (Fox.Expr.var "state_left") (Fox.Expr.num 1)) (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.var "state_left") (Fox.Expr.num 1)) (Fox.Expr.truth true))), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R4 / Input.Day line 40 output range
theorem vc144 : Query.Valid ({ label := "R4 / Input.Day line 40 output range", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "and" (Fox.Expr.op "==" (Fox.Expr.var "state_left") (Fox.Expr.num 1)) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true))), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R4 / Input.Day line 40 contract Route20
theorem vc145 : Query.Valid ({ label := "R4 / Input.Day line 40 contract Route20", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "and" (Fox.Expr.op "==" (Fox.Expr.var "state_left") (Fox.Expr.num 1)) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.var "state_left") (Fox.Expr.num 1)) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true))), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R4 / Input.Day line 40 contract Route21
theorem vc146 : Query.Valid ({ label := "R4 / Input.Day line 40 contract Route21", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "and" (Fox.Expr.op "==" (Fox.Expr.var "state_left") (Fox.Expr.num 1)) (Fox.Expr.op "not" (Fox.Expr.op "not" (Fox.Expr.op ">" (Fox.Expr.var "state_left") (Fox.Expr.num 1)) (Fox.Expr.truth true)) (Fox.Expr.truth true))), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R4 / Input.Day line 41 feasible branch
theorem vc147 : Query.Valid ({ label := "R4 / Input.Day line 41 feasible branch", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.var "state_left") (Fox.Expr.num 1)) (Fox.Expr.truth true)), witness := true } : Query) := by
  exact Exists.intro ([("state_left", 2)] : Assignment) (by rfl)
-- R4 / Input.Day line 41 output range
theorem vc148 : Query.Valid ({ label := "R4 / Input.Day line 41 output range", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "and" (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.var "state_left") (Fox.Expr.num 1)) (Fox.Expr.truth true)) (Fox.Expr.op "not" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.op "-" (Fox.Expr.var "state_left") (Fox.Expr.num 1))) (Fox.Expr.op "<=" (Fox.Expr.op "-" (Fox.Expr.var "state_left") (Fox.Expr.num 1)) (Fox.Expr.num 20))) (Fox.Expr.truth true))), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R4 / Input.Day line 41 contract Route20
theorem vc149 : Query.Valid ({ label := "R4 / Input.Day line 41 contract Route20", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "and" (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.var "state_left") (Fox.Expr.num 1)) (Fox.Expr.truth true)) (Fox.Expr.op "not" (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.var "state_left") (Fox.Expr.num 1)) (Fox.Expr.truth true)) (Fox.Expr.truth true))), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R4 / Input.Day line 41 contract Route21
theorem vc150 : Query.Valid ({ label := "R4 / Input.Day line 41 contract Route21", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "and" (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.var "state_left") (Fox.Expr.num 1)) (Fox.Expr.truth true)) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.op ">" (Fox.Expr.var "state_left") (Fox.Expr.num 1)) (Fox.Expr.truth true)) (Fox.Expr.op "==" (Fox.Expr.op "-" (Fox.Expr.var "state_left") (Fox.Expr.num 1)) (Fox.Expr.op "-" (Fox.Expr.var "state_left") (Fox.Expr.num 1)))) (Fox.Expr.truth true))), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R4 / Input.Determine guard gap
theorem vc151 : Query.Valid ({ label := "R4 / Input.Determine guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R4 / Input.Determine contract gap
theorem vc152 : Query.Valid ({ label := "R4 / Input.Determine contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R4 / Input.Determine line 43 feasible branch
theorem vc153 : Query.Valid ({ label := "R4 / Input.Determine line 43 feasible branch", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([("state_left", 1)] : Assignment) (by rfl)
-- R4 / Input.Determine line 43 output range
theorem vc154 : Query.Valid ({ label := "R4 / Input.Determine line 43 output range", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R4 / Input.Determine line 43 contract Route22
theorem vc155 : Query.Valid ({ label := "R4 / Input.Determine line 43 contract Route22", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R4 / Input.Fee guard gap
theorem vc156 : Query.Valid ({ label := "R4 / Input.Fee guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R4 / Input.Fee contract gap
theorem vc157 : Query.Valid ({ label := "R4 / Input.Fee contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R4 / Input.Fee line 44 feasible branch
theorem vc158 : Query.Valid ({ label := "R4 / Input.Fee line 44 feasible branch", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([("state_left", 1)] : Assignment) (by rfl)
-- R4 / Input.Fee line 44 output range
theorem vc159 : Query.Valid ({ label := "R4 / Input.Fee line 44 output range", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R4 / Input.Fee line 44 contract Route23
theorem vc160 : Query.Valid ({ label := "R4 / Input.Fee line 44 contract Route23", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.op "==" (Fox.Expr.var "state_left") (Fox.Expr.var "state_left"))) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R4 / Input.FeeReply guard gap
theorem vc161 : Query.Valid ({ label := "R4 / Input.FeeReply guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R4 / Input.FeeReply contract gap
theorem vc162 : Query.Valid ({ label := "R4 / Input.FeeReply contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R4 / Input.FeeReply line 7 contract fallback
theorem vc163 : Query.Valid ({ label := "R4 / Input.FeeReply line 7 contract fallback", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R4 / Input.Info guard gap
theorem vc164 : Query.Valid ({ label := "R4 / Input.Info guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R4 / Input.Info contract gap
theorem vc165 : Query.Valid ({ label := "R4 / Input.Info contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R4 / Input.Info line 7 contract fallback
theorem vc166 : Query.Valid ({ label := "R4 / Input.Info line 7 contract fallback", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R4 / Input.InfoReply guard gap
theorem vc167 : Query.Valid ({ label := "R4 / Input.InfoReply guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R4 / Input.InfoReply contract gap
theorem vc168 : Query.Valid ({ label := "R4 / Input.InfoReply contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R4 / Input.InfoReply line 7 contract fallback
theorem vc169 : Query.Valid ({ label := "R4 / Input.InfoReply line 7 contract fallback", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R5 / Input.Day guard gap
theorem vc170 : Query.Valid ({ label := "R5 / Input.Day guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R5 / Input.Day contract gap
theorem vc171 : Query.Valid ({ label := "R5 / Input.Day contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R5 / Input.Day line 47 feasible branch
theorem vc172 : Query.Valid ({ label := "R5 / Input.Day line 47 feasible branch", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([("state_left", 1)] : Assignment) (by rfl)
-- R5 / Input.Day line 47 output range
theorem vc173 : Query.Valid ({ label := "R5 / Input.Day line 47 output range", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R5 / Input.Day line 47 contract Route24
theorem vc174 : Query.Valid ({ label := "R5 / Input.Day line 47 contract Route24", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.op "==" (Fox.Expr.var "state_left") (Fox.Expr.var "state_left"))) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R5 / Input.Determine guard gap
theorem vc175 : Query.Valid ({ label := "R5 / Input.Determine guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R5 / Input.Determine contract gap
theorem vc176 : Query.Valid ({ label := "R5 / Input.Determine contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R5 / Input.Determine line 7 contract fallback
theorem vc177 : Query.Valid ({ label := "R5 / Input.Determine line 7 contract fallback", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R5 / Input.Fee guard gap
theorem vc178 : Query.Valid ({ label := "R5 / Input.Fee guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R5 / Input.Fee contract gap
theorem vc179 : Query.Valid ({ label := "R5 / Input.Fee contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R5 / Input.Fee line 7 contract fallback
theorem vc180 : Query.Valid ({ label := "R5 / Input.Fee line 7 contract fallback", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R5 / Input.FeeReply guard gap
theorem vc181 : Query.Valid ({ label := "R5 / Input.FeeReply guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R5 / Input.FeeReply contract gap
theorem vc182 : Query.Valid ({ label := "R5 / Input.FeeReply contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R5 / Input.FeeReply line 48 feasible branch
theorem vc183 : Query.Valid ({ label := "R5 / Input.FeeReply line 48 feasible branch", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([("state_left", 1)] : Assignment) (by rfl)
-- R5 / Input.FeeReply line 48 output range
theorem vc184 : Query.Valid ({ label := "R5 / Input.FeeReply line 48 output range", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R5 / Input.FeeReply line 48 contract Route25
theorem vc185 : Query.Valid ({ label := "R5 / Input.FeeReply line 48 contract Route25", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.op "==" (Fox.Expr.var "state_left") (Fox.Expr.var "state_left"))) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R5 / Input.Info guard gap
theorem vc186 : Query.Valid ({ label := "R5 / Input.Info guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R5 / Input.Info contract gap
theorem vc187 : Query.Valid ({ label := "R5 / Input.Info contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R5 / Input.Info line 7 contract fallback
theorem vc188 : Query.Valid ({ label := "R5 / Input.Info line 7 contract fallback", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R5 / Input.InfoReply guard gap
theorem vc189 : Query.Valid ({ label := "R5 / Input.InfoReply guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R5 / Input.InfoReply contract gap
theorem vc190 : Query.Valid ({ label := "R5 / Input.InfoReply contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R5 / Input.InfoReply line 7 contract fallback
theorem vc191 : Query.Valid ({ label := "R5 / Input.InfoReply line 7 contract fallback", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R6 / Input.Day guard gap
theorem vc192 : Query.Valid ({ label := "R6 / Input.Day guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R6 / Input.Day contract gap
theorem vc193 : Query.Valid ({ label := "R6 / Input.Day contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R6 / Input.Day line 51 feasible branch
theorem vc194 : Query.Valid ({ label := "R6 / Input.Day line 51 feasible branch", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- R6 / Input.Day line 51 output range
theorem vc195 : Query.Valid ({ label := "R6 / Input.Day line 51 output range", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R6 / Input.Day line 51 contract Route26
theorem vc196 : Query.Valid ({ label := "R6 / Input.Day line 51 contract Route26", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R6 / Input.Determine guard gap
theorem vc197 : Query.Valid ({ label := "R6 / Input.Determine guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R6 / Input.Determine contract gap
theorem vc198 : Query.Valid ({ label := "R6 / Input.Determine contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R6 / Input.Determine line 52 feasible branch
theorem vc199 : Query.Valid ({ label := "R6 / Input.Determine line 52 feasible branch", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- R6 / Input.Determine line 52 output range
theorem vc200 : Query.Valid ({ label := "R6 / Input.Determine line 52 output range", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R6 / Input.Determine line 52 contract Route27
theorem vc201 : Query.Valid ({ label := "R6 / Input.Determine line 52 contract Route27", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R6 / Input.Fee guard gap
theorem vc202 : Query.Valid ({ label := "R6 / Input.Fee guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R6 / Input.Fee contract gap
theorem vc203 : Query.Valid ({ label := "R6 / Input.Fee contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R6 / Input.Fee line 53 feasible branch
theorem vc204 : Query.Valid ({ label := "R6 / Input.Fee line 53 feasible branch", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- R6 / Input.Fee line 53 output range
theorem vc205 : Query.Valid ({ label := "R6 / Input.Fee line 53 output range", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R6 / Input.Fee line 53 contract Route28
theorem vc206 : Query.Valid ({ label := "R6 / Input.Fee line 53 contract Route28", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R6 / Input.FeeReply guard gap
theorem vc207 : Query.Valid ({ label := "R6 / Input.FeeReply guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R6 / Input.FeeReply contract gap
theorem vc208 : Query.Valid ({ label := "R6 / Input.FeeReply contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R6 / Input.FeeReply line 54 feasible branch
theorem vc209 : Query.Valid ({ label := "R6 / Input.FeeReply line 54 feasible branch", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- R6 / Input.FeeReply line 54 output range
theorem vc210 : Query.Valid ({ label := "R6 / Input.FeeReply line 54 output range", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R6 / Input.FeeReply line 54 contract Route29
theorem vc211 : Query.Valid ({ label := "R6 / Input.FeeReply line 54 contract Route29", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R6 / Input.Info guard gap
theorem vc212 : Query.Valid ({ label := "R6 / Input.Info guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R6 / Input.Info contract gap
theorem vc213 : Query.Valid ({ label := "R6 / Input.Info contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R6 / Input.Info line 55 feasible branch
theorem vc214 : Query.Valid ({ label := "R6 / Input.Info line 55 feasible branch", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- R6 / Input.Info line 55 output range
theorem vc215 : Query.Valid ({ label := "R6 / Input.Info line 55 output range", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R6 / Input.Info line 55 contract Route30
theorem vc216 : Query.Valid ({ label := "R6 / Input.Info line 55 contract Route30", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R6 / Input.InfoReply guard gap
theorem vc217 : Query.Valid ({ label := "R6 / Input.InfoReply guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R6 / Input.InfoReply contract gap
theorem vc218 : Query.Valid ({ label := "R6 / Input.InfoReply contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R6 / Input.InfoReply line 56 feasible branch
theorem vc219 : Query.Valid ({ label := "R6 / Input.InfoReply line 56 feasible branch", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- R6 / Input.InfoReply line 56 output range
theorem vc220 : Query.Valid ({ label := "R6 / Input.InfoReply line 56 output range", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- R6 / Input.InfoReply line 56 contract Route31
theorem vc221 : Query.Valid ({ label := "R6 / Input.InfoReply line 56 contract Route31", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- opening commit
theorem vc222 : Query.Valid ({ label := "opening commit", formula := Fox.Expr.op "or" (Fox.Expr.truth true) (Fox.Expr.op "or" (Fox.Expr.truth true) (Fox.Expr.op "or" (Fox.Expr.truth true) (Fox.Expr.truth true))), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- applicable Route1
theorem vc223 : Query.Valid ({ label := "applicable Route1", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- applicable Route2
theorem vc224 : Query.Valid ({ label := "applicable Route2", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- applicable Route3
theorem vc225 : Query.Valid ({ label := "applicable Route3", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- applicable Route4
theorem vc226 : Query.Valid ({ label := "applicable Route4", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- applicable Route5
theorem vc227 : Query.Valid ({ label := "applicable Route5", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "==" (Fox.Expr.var "state_left") (Fox.Expr.num 1)), witness := true } : Query) := by
  exact Exists.intro ([("state_left", 1)] : Assignment) (by rfl)
-- applicable Route6
theorem vc228 : Query.Valid ({ label := "applicable Route6", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op ">" (Fox.Expr.var "state_left") (Fox.Expr.num 1)), witness := true } : Query) := by
  exact Exists.intro ([("state_left", 2)] : Assignment) (by rfl)
-- applicable Route7
theorem vc229 : Query.Valid ({ label := "applicable Route7", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([("state_left", 1)] : Assignment) (by rfl)
-- applicable Route8
theorem vc230 : Query.Valid ({ label := "applicable Route8", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([("state_left", 1)] : Assignment) (by rfl)
-- applicable Route9
theorem vc231 : Query.Valid ({ label := "applicable Route9", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([("state_left", 1)] : Assignment) (by rfl)
-- applicable Route10
theorem vc232 : Query.Valid ({ label := "applicable Route10", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- applicable Route11
theorem vc233 : Query.Valid ({ label := "applicable Route11", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- applicable Route12
theorem vc234 : Query.Valid ({ label := "applicable Route12", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- applicable Route13
theorem vc235 : Query.Valid ({ label := "applicable Route13", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- applicable Route14
theorem vc236 : Query.Valid ({ label := "applicable Route14", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- applicable Route15
theorem vc237 : Query.Valid ({ label := "applicable Route15", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- applicable Route16
theorem vc238 : Query.Valid ({ label := "applicable Route16", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([("state_left", 1)] : Assignment) (by rfl)
-- applicable Route17
theorem vc239 : Query.Valid ({ label := "applicable Route17", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([("state_left", 1)] : Assignment) (by rfl)
-- applicable Route18
theorem vc240 : Query.Valid ({ label := "applicable Route18", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([("state_left", 1)] : Assignment) (by rfl)
-- applicable Route19
theorem vc241 : Query.Valid ({ label := "applicable Route19", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([("state_left", 1)] : Assignment) (by rfl)
-- applicable Route20
theorem vc242 : Query.Valid ({ label := "applicable Route20", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op "==" (Fox.Expr.var "state_left") (Fox.Expr.num 1)), witness := true } : Query) := by
  exact Exists.intro ([("state_left", 1)] : Assignment) (by rfl)
-- applicable Route21
theorem vc243 : Query.Valid ({ label := "applicable Route21", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20))) (Fox.Expr.op ">" (Fox.Expr.var "state_left") (Fox.Expr.num 1)), witness := true } : Query) := by
  exact Exists.intro ([("state_left", 2)] : Assignment) (by rfl)
-- applicable Route22
theorem vc244 : Query.Valid ({ label := "applicable Route22", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([("state_left", 1)] : Assignment) (by rfl)
-- applicable Route23
theorem vc245 : Query.Valid ({ label := "applicable Route23", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([("state_left", 1)] : Assignment) (by rfl)
-- applicable Route24
theorem vc246 : Query.Valid ({ label := "applicable Route24", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([("state_left", 1)] : Assignment) (by rfl)
-- applicable Route25
theorem vc247 : Query.Valid ({ label := "applicable Route25", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.var "state_left")) (Fox.Expr.op "<=" (Fox.Expr.var "state_left") (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([("state_left", 1)] : Assignment) (by rfl)
-- applicable Route26
theorem vc248 : Query.Valid ({ label := "applicable Route26", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- applicable Route27
theorem vc249 : Query.Valid ({ label := "applicable Route27", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- applicable Route28
theorem vc250 : Query.Valid ({ label := "applicable Route28", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- applicable Route29
theorem vc251 : Query.Valid ({ label := "applicable Route29", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- applicable Route30
theorem vc252 : Query.Valid ({ label := "applicable Route30", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- applicable Route31
theorem vc253 : Query.Valid ({ label := "applicable Route31", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)

theorem sourceAccepted : Fox.Parser.acceptsFiles inputLines parsed = true := by
  rw [Fox.Parser.acceptsFiles, exactInput]
  decide +kernel
theorem sourceDerived : Fox.Parser.DerivedFiles inputLines parsed :=
  Fox.Parser.derives_files sourceAccepted

theorem bound : (Source.bindTrees parsed).toOption =
    some (Source.core typedProgram,historyPolicy,localExtra) := by decide +kernel

theorem listed : AllSatisfied expected :=
  AllSatisfied.cons vc0 (AllSatisfied.cons vc1 (AllSatisfied.cons vc2 (AllSatisfied.cons vc3 (AllSatisfied.cons vc4 (AllSatisfied.cons vc5 (AllSatisfied.cons vc6 (AllSatisfied.cons vc7 (AllSatisfied.cons vc8 (AllSatisfied.cons vc9 (AllSatisfied.cons vc10 (AllSatisfied.cons vc11 (AllSatisfied.cons vc12 (AllSatisfied.cons vc13 (AllSatisfied.cons vc14 (AllSatisfied.cons vc15 (AllSatisfied.cons vc16 (AllSatisfied.cons vc17 (AllSatisfied.cons vc18 (AllSatisfied.cons vc19 (AllSatisfied.cons vc20 (AllSatisfied.cons vc21 (AllSatisfied.cons vc22 (AllSatisfied.cons vc23 (AllSatisfied.cons vc24 (AllSatisfied.cons vc25 (AllSatisfied.cons vc26 (AllSatisfied.cons vc27 (AllSatisfied.cons vc28 (AllSatisfied.cons vc29 (AllSatisfied.cons vc30 (AllSatisfied.cons vc31 (AllSatisfied.cons vc32 (AllSatisfied.cons vc33 (AllSatisfied.cons vc34 (AllSatisfied.cons vc35 (AllSatisfied.cons vc36 (AllSatisfied.cons vc37 (AllSatisfied.cons vc38 (AllSatisfied.cons vc39 (AllSatisfied.cons vc40 (AllSatisfied.cons vc41 (AllSatisfied.cons vc42 (AllSatisfied.cons vc43 (AllSatisfied.cons vc44 (AllSatisfied.cons vc45 (AllSatisfied.cons vc46 (AllSatisfied.cons vc47 (AllSatisfied.cons vc48 (AllSatisfied.cons vc49 (AllSatisfied.cons vc50 (AllSatisfied.cons vc51 (AllSatisfied.cons vc52 (AllSatisfied.cons vc53 (AllSatisfied.cons vc54 (AllSatisfied.cons vc55 (AllSatisfied.cons vc56 (AllSatisfied.cons vc57 (AllSatisfied.cons vc58 (AllSatisfied.cons vc59 (AllSatisfied.cons vc60 (AllSatisfied.cons vc61 (AllSatisfied.cons vc62 (AllSatisfied.cons vc63 (AllSatisfied.cons vc64 (AllSatisfied.cons vc65 (AllSatisfied.cons vc66 (AllSatisfied.cons vc67 (AllSatisfied.cons vc68 (AllSatisfied.cons vc69 (AllSatisfied.cons vc70 (AllSatisfied.cons vc71 (AllSatisfied.cons vc72 (AllSatisfied.cons vc73 (AllSatisfied.cons vc74 (AllSatisfied.cons vc75 (AllSatisfied.cons vc76 (AllSatisfied.cons vc77 (AllSatisfied.cons vc78 (AllSatisfied.cons vc79 (AllSatisfied.cons vc80 (AllSatisfied.cons vc81 (AllSatisfied.cons vc82 (AllSatisfied.cons vc83 (AllSatisfied.cons vc84 (AllSatisfied.cons vc85 (AllSatisfied.cons vc86 (AllSatisfied.cons vc87 (AllSatisfied.cons vc88 (AllSatisfied.cons vc89 (AllSatisfied.cons vc90 (AllSatisfied.cons vc91 (AllSatisfied.cons vc92 (AllSatisfied.cons vc93 (AllSatisfied.cons vc94 (AllSatisfied.cons vc95 (AllSatisfied.cons vc96 (AllSatisfied.cons vc97 (AllSatisfied.cons vc98 (AllSatisfied.cons vc99 (AllSatisfied.cons vc100 (AllSatisfied.cons vc101 (AllSatisfied.cons vc102 (AllSatisfied.cons vc103 (AllSatisfied.cons vc104 (AllSatisfied.cons vc105 (AllSatisfied.cons vc106 (AllSatisfied.cons vc107 (AllSatisfied.cons vc108 (AllSatisfied.cons vc109 (AllSatisfied.cons vc110 (AllSatisfied.cons vc111 (AllSatisfied.cons vc112 (AllSatisfied.cons vc113 (AllSatisfied.cons vc114 (AllSatisfied.cons vc115 (AllSatisfied.cons vc116 (AllSatisfied.cons vc117 (AllSatisfied.cons vc118 (AllSatisfied.cons vc119 (AllSatisfied.cons vc120 (AllSatisfied.cons vc121 (AllSatisfied.cons vc122 (AllSatisfied.cons vc123 (AllSatisfied.cons vc124 (AllSatisfied.cons vc125 (AllSatisfied.cons vc126 (AllSatisfied.cons vc127 (AllSatisfied.cons vc128 (AllSatisfied.cons vc129 (AllSatisfied.cons vc130 (AllSatisfied.cons vc131 (AllSatisfied.cons vc132 (AllSatisfied.cons vc133 (AllSatisfied.cons vc134 (AllSatisfied.cons vc135 (AllSatisfied.cons vc136 (AllSatisfied.cons vc137 (AllSatisfied.cons vc138 (AllSatisfied.cons vc139 (AllSatisfied.cons vc140 (AllSatisfied.cons vc141 (AllSatisfied.cons vc142 (AllSatisfied.cons vc143 (AllSatisfied.cons vc144 (AllSatisfied.cons vc145 (AllSatisfied.cons vc146 (AllSatisfied.cons vc147 (AllSatisfied.cons vc148 (AllSatisfied.cons vc149 (AllSatisfied.cons vc150 (AllSatisfied.cons vc151 (AllSatisfied.cons vc152 (AllSatisfied.cons vc153 (AllSatisfied.cons vc154 (AllSatisfied.cons vc155 (AllSatisfied.cons vc156 (AllSatisfied.cons vc157 (AllSatisfied.cons vc158 (AllSatisfied.cons vc159 (AllSatisfied.cons vc160 (AllSatisfied.cons vc161 (AllSatisfied.cons vc162 (AllSatisfied.cons vc163 (AllSatisfied.cons vc164 (AllSatisfied.cons vc165 (AllSatisfied.cons vc166 (AllSatisfied.cons vc167 (AllSatisfied.cons vc168 (AllSatisfied.cons vc169 (AllSatisfied.cons vc170 (AllSatisfied.cons vc171 (AllSatisfied.cons vc172 (AllSatisfied.cons vc173 (AllSatisfied.cons vc174 (AllSatisfied.cons vc175 (AllSatisfied.cons vc176 (AllSatisfied.cons vc177 (AllSatisfied.cons vc178 (AllSatisfied.cons vc179 (AllSatisfied.cons vc180 (AllSatisfied.cons vc181 (AllSatisfied.cons vc182 (AllSatisfied.cons vc183 (AllSatisfied.cons vc184 (AllSatisfied.cons vc185 (AllSatisfied.cons vc186 (AllSatisfied.cons vc187 (AllSatisfied.cons vc188 (AllSatisfied.cons vc189 (AllSatisfied.cons vc190 (AllSatisfied.cons vc191 (AllSatisfied.cons vc192 (AllSatisfied.cons vc193 (AllSatisfied.cons vc194 (AllSatisfied.cons vc195 (AllSatisfied.cons vc196 (AllSatisfied.cons vc197 (AllSatisfied.cons vc198 (AllSatisfied.cons vc199 (AllSatisfied.cons vc200 (AllSatisfied.cons vc201 (AllSatisfied.cons vc202 (AllSatisfied.cons vc203 (AllSatisfied.cons vc204 (AllSatisfied.cons vc205 (AllSatisfied.cons vc206 (AllSatisfied.cons vc207 (AllSatisfied.cons vc208 (AllSatisfied.cons vc209 (AllSatisfied.cons vc210 (AllSatisfied.cons vc211 (AllSatisfied.cons vc212 (AllSatisfied.cons vc213 (AllSatisfied.cons vc214 (AllSatisfied.cons vc215 (AllSatisfied.cons vc216 (AllSatisfied.cons vc217 (AllSatisfied.cons vc218 (AllSatisfied.cons vc219 (AllSatisfied.cons vc220 (AllSatisfied.cons vc221 (AllSatisfied.cons vc222 (AllSatisfied.cons vc223 (AllSatisfied.cons vc224 (AllSatisfied.cons vc225 (AllSatisfied.cons vc226 (AllSatisfied.cons vc227 (AllSatisfied.cons vc228 (AllSatisfied.cons vc229 (AllSatisfied.cons vc230 (AllSatisfied.cons vc231 (AllSatisfied.cons vc232 (AllSatisfied.cons vc233 (AllSatisfied.cons vc234 (AllSatisfied.cons vc235 (AllSatisfied.cons vc236 (AllSatisfied.cons vc237 (AllSatisfied.cons vc238 (AllSatisfied.cons vc239 (AllSatisfied.cons vc240 (AllSatisfied.cons vc241 (AllSatisfied.cons vc242 (AllSatisfied.cons vc243 (AllSatisfied.cons vc244 (AllSatisfied.cons vc245 (AllSatisfied.cons vc246 (AllSatisfied.cons vc247 (AllSatisfied.cons vc248 (AllSatisfied.cons vc249 (AllSatisfied.cons vc250 (AllSatisfied.cons vc251 (AllSatisfied.cons vc252 (AllSatisfied.cons vc253 (AllSatisfied.nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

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
-- contract Route1
theorem vc254 : Query.Valid ({ label := "contract Route1", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- contract Route5
theorem vc255 : Query.Valid ({ label := "contract Route5", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 19)) (Fox.Expr.op "<=" (Fox.Expr.num 19) (Fox.Expr.num 20))) (Fox.Expr.op "==" (Fox.Expr.num 19) (Fox.Expr.num 1)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- contract Route6
theorem vc256 : Query.Valid ({ label := "contract Route6", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 19)) (Fox.Expr.op "<=" (Fox.Expr.num 19) (Fox.Expr.num 20))) (Fox.Expr.op ">" (Fox.Expr.num 19) (Fox.Expr.num 1)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- branch 2 of R0 / Input.Day (line 16)
theorem vc257 : Query.Valid ({ label := "branch 2 of R0 / Input.Day (line 16)", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 19)) (Fox.Expr.op "<=" (Fox.Expr.num 19) (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.num 19) (Fox.Expr.num 1)) (Fox.Expr.truth true)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- contract Route7
theorem vc258 : Query.Valid ({ label := "contract Route7", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 19)) (Fox.Expr.op "<=" (Fox.Expr.num 19) (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- contract Route16
theorem vc259 : Query.Valid ({ label := "contract Route16", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 20)) (Fox.Expr.op "<=" (Fox.Expr.num 20) (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- contract Route5
theorem vc260 : Query.Valid ({ label := "contract Route5", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 18)) (Fox.Expr.op "<=" (Fox.Expr.num 18) (Fox.Expr.num 20))) (Fox.Expr.op "==" (Fox.Expr.num 18) (Fox.Expr.num 1)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- branch 2 of R0 / Input.Day (line 16)
theorem vc261 : Query.Valid ({ label := "branch 2 of R0 / Input.Day (line 16)", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 18)) (Fox.Expr.op "<=" (Fox.Expr.num 18) (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.num 18) (Fox.Expr.num 1)) (Fox.Expr.truth true)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- branch 1 of R0 / Input.Determine (line 18)
theorem vc262 : Query.Valid ({ label := "branch 1 of R0 / Input.Determine (line 18)", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 18)) (Fox.Expr.op "<=" (Fox.Expr.num 18) (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- contract Route5
theorem vc263 : Query.Valid ({ label := "contract Route5", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 20)) (Fox.Expr.op "<=" (Fox.Expr.num 20) (Fox.Expr.num 20))) (Fox.Expr.op "==" (Fox.Expr.num 20) (Fox.Expr.num 1)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- branch 2 of R0 / Input.Day (line 16)
theorem vc264 : Query.Valid ({ label := "branch 2 of R0 / Input.Day (line 16)", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 20)) (Fox.Expr.op "<=" (Fox.Expr.num 20) (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.num 20) (Fox.Expr.num 1)) (Fox.Expr.truth true)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- contract Route21
theorem vc265 : Query.Valid ({ label := "contract Route21", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 20)) (Fox.Expr.op "<=" (Fox.Expr.num 20) (Fox.Expr.num 20))) (Fox.Expr.op ">" (Fox.Expr.num 20) (Fox.Expr.num 1)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- contract Route5
theorem vc266 : Query.Valid ({ label := "contract Route5", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 17)) (Fox.Expr.op "<=" (Fox.Expr.num 17) (Fox.Expr.num 20))) (Fox.Expr.op "==" (Fox.Expr.num 17) (Fox.Expr.num 1)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- branch 2 of R0 / Input.Day (line 16)
theorem vc267 : Query.Valid ({ label := "branch 2 of R0 / Input.Day (line 16)", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 17)) (Fox.Expr.op "<=" (Fox.Expr.num 17) (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.num 17) (Fox.Expr.num 1)) (Fox.Expr.truth true)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- branch 1 of R0 / Input.Determine (line 18)
theorem vc268 : Query.Valid ({ label := "branch 1 of R0 / Input.Determine (line 18)", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 17)) (Fox.Expr.op "<=" (Fox.Expr.num 17) (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- contract Route5
theorem vc269 : Query.Valid ({ label := "contract Route5", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 16)) (Fox.Expr.op "<=" (Fox.Expr.num 16) (Fox.Expr.num 20))) (Fox.Expr.op "==" (Fox.Expr.num 16) (Fox.Expr.num 1)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- branch 2 of R0 / Input.Day (line 16)
theorem vc270 : Query.Valid ({ label := "branch 2 of R0 / Input.Day (line 16)", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 16)) (Fox.Expr.op "<=" (Fox.Expr.num 16) (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.num 16) (Fox.Expr.num 1)) (Fox.Expr.truth true)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- branch 1 of R0 / Input.Determine (line 18)
theorem vc271 : Query.Valid ({ label := "branch 1 of R0 / Input.Determine (line 18)", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 16)) (Fox.Expr.op "<=" (Fox.Expr.num 16) (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- contract Route5
theorem vc272 : Query.Valid ({ label := "contract Route5", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 15)) (Fox.Expr.op "<=" (Fox.Expr.num 15) (Fox.Expr.num 20))) (Fox.Expr.op "==" (Fox.Expr.num 15) (Fox.Expr.num 1)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- branch 2 of R0 / Input.Day (line 16)
theorem vc273 : Query.Valid ({ label := "branch 2 of R0 / Input.Day (line 16)", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 15)) (Fox.Expr.op "<=" (Fox.Expr.num 15) (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.num 15) (Fox.Expr.num 1)) (Fox.Expr.truth true)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- branch 1 of R0 / Input.Determine (line 18)
theorem vc274 : Query.Valid ({ label := "branch 1 of R0 / Input.Determine (line 18)", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 15)) (Fox.Expr.op "<=" (Fox.Expr.num 15) (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- contract Route5
theorem vc275 : Query.Valid ({ label := "contract Route5", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 14)) (Fox.Expr.op "<=" (Fox.Expr.num 14) (Fox.Expr.num 20))) (Fox.Expr.op "==" (Fox.Expr.num 14) (Fox.Expr.num 1)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- branch 2 of R0 / Input.Day (line 16)
theorem vc276 : Query.Valid ({ label := "branch 2 of R0 / Input.Day (line 16)", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 14)) (Fox.Expr.op "<=" (Fox.Expr.num 14) (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.num 14) (Fox.Expr.num 1)) (Fox.Expr.truth true)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- branch 1 of R0 / Input.Determine (line 18)
theorem vc277 : Query.Valid ({ label := "branch 1 of R0 / Input.Determine (line 18)", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 14)) (Fox.Expr.op "<=" (Fox.Expr.num 14) (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- contract Route5
theorem vc278 : Query.Valid ({ label := "contract Route5", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 13)) (Fox.Expr.op "<=" (Fox.Expr.num 13) (Fox.Expr.num 20))) (Fox.Expr.op "==" (Fox.Expr.num 13) (Fox.Expr.num 1)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- branch 2 of R0 / Input.Day (line 16)
theorem vc279 : Query.Valid ({ label := "branch 2 of R0 / Input.Day (line 16)", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 13)) (Fox.Expr.op "<=" (Fox.Expr.num 13) (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.num 13) (Fox.Expr.num 1)) (Fox.Expr.truth true)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- branch 1 of R0 / Input.Determine (line 18)
theorem vc280 : Query.Valid ({ label := "branch 1 of R0 / Input.Determine (line 18)", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 13)) (Fox.Expr.op "<=" (Fox.Expr.num 13) (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- contract Route5
theorem vc281 : Query.Valid ({ label := "contract Route5", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 12)) (Fox.Expr.op "<=" (Fox.Expr.num 12) (Fox.Expr.num 20))) (Fox.Expr.op "==" (Fox.Expr.num 12) (Fox.Expr.num 1)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- branch 2 of R0 / Input.Day (line 16)
theorem vc282 : Query.Valid ({ label := "branch 2 of R0 / Input.Day (line 16)", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 12)) (Fox.Expr.op "<=" (Fox.Expr.num 12) (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.num 12) (Fox.Expr.num 1)) (Fox.Expr.truth true)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- branch 1 of R0 / Input.Determine (line 18)
theorem vc283 : Query.Valid ({ label := "branch 1 of R0 / Input.Determine (line 18)", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 12)) (Fox.Expr.op "<=" (Fox.Expr.num 12) (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- contract Route5
theorem vc284 : Query.Valid ({ label := "contract Route5", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 11)) (Fox.Expr.op "<=" (Fox.Expr.num 11) (Fox.Expr.num 20))) (Fox.Expr.op "==" (Fox.Expr.num 11) (Fox.Expr.num 1)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- branch 2 of R0 / Input.Day (line 16)
theorem vc285 : Query.Valid ({ label := "branch 2 of R0 / Input.Day (line 16)", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 11)) (Fox.Expr.op "<=" (Fox.Expr.num 11) (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.num 11) (Fox.Expr.num 1)) (Fox.Expr.truth true)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- branch 1 of R0 / Input.Determine (line 18)
theorem vc286 : Query.Valid ({ label := "branch 1 of R0 / Input.Determine (line 18)", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 11)) (Fox.Expr.op "<=" (Fox.Expr.num 11) (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- contract Route5
theorem vc287 : Query.Valid ({ label := "contract Route5", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 10)) (Fox.Expr.op "<=" (Fox.Expr.num 10) (Fox.Expr.num 20))) (Fox.Expr.op "==" (Fox.Expr.num 10) (Fox.Expr.num 1)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- branch 2 of R0 / Input.Day (line 16)
theorem vc288 : Query.Valid ({ label := "branch 2 of R0 / Input.Day (line 16)", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 10)) (Fox.Expr.op "<=" (Fox.Expr.num 10) (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.num 10) (Fox.Expr.num 1)) (Fox.Expr.truth true)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- branch 1 of R0 / Input.Determine (line 18)
theorem vc289 : Query.Valid ({ label := "branch 1 of R0 / Input.Determine (line 18)", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 10)) (Fox.Expr.op "<=" (Fox.Expr.num 10) (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- contract Route5
theorem vc290 : Query.Valid ({ label := "contract Route5", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 9)) (Fox.Expr.op "<=" (Fox.Expr.num 9) (Fox.Expr.num 20))) (Fox.Expr.op "==" (Fox.Expr.num 9) (Fox.Expr.num 1)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- branch 2 of R0 / Input.Day (line 16)
theorem vc291 : Query.Valid ({ label := "branch 2 of R0 / Input.Day (line 16)", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 9)) (Fox.Expr.op "<=" (Fox.Expr.num 9) (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.num 9) (Fox.Expr.num 1)) (Fox.Expr.truth true)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- branch 1 of R0 / Input.Determine (line 18)
theorem vc292 : Query.Valid ({ label := "branch 1 of R0 / Input.Determine (line 18)", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 9)) (Fox.Expr.op "<=" (Fox.Expr.num 9) (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- contract Route5
theorem vc293 : Query.Valid ({ label := "contract Route5", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 8)) (Fox.Expr.op "<=" (Fox.Expr.num 8) (Fox.Expr.num 20))) (Fox.Expr.op "==" (Fox.Expr.num 8) (Fox.Expr.num 1)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- branch 2 of R0 / Input.Day (line 16)
theorem vc294 : Query.Valid ({ label := "branch 2 of R0 / Input.Day (line 16)", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 8)) (Fox.Expr.op "<=" (Fox.Expr.num 8) (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.num 8) (Fox.Expr.num 1)) (Fox.Expr.truth true)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- branch 1 of R0 / Input.Determine (line 18)
theorem vc295 : Query.Valid ({ label := "branch 1 of R0 / Input.Determine (line 18)", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 8)) (Fox.Expr.op "<=" (Fox.Expr.num 8) (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- contract Route5
theorem vc296 : Query.Valid ({ label := "contract Route5", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 7)) (Fox.Expr.op "<=" (Fox.Expr.num 7) (Fox.Expr.num 20))) (Fox.Expr.op "==" (Fox.Expr.num 7) (Fox.Expr.num 1)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- branch 2 of R0 / Input.Day (line 16)
theorem vc297 : Query.Valid ({ label := "branch 2 of R0 / Input.Day (line 16)", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 7)) (Fox.Expr.op "<=" (Fox.Expr.num 7) (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.num 7) (Fox.Expr.num 1)) (Fox.Expr.truth true)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- branch 1 of R0 / Input.Determine (line 18)
theorem vc298 : Query.Valid ({ label := "branch 1 of R0 / Input.Determine (line 18)", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 7)) (Fox.Expr.op "<=" (Fox.Expr.num 7) (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- contract Route5
theorem vc299 : Query.Valid ({ label := "contract Route5", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 6)) (Fox.Expr.op "<=" (Fox.Expr.num 6) (Fox.Expr.num 20))) (Fox.Expr.op "==" (Fox.Expr.num 6) (Fox.Expr.num 1)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- branch 2 of R0 / Input.Day (line 16)
theorem vc300 : Query.Valid ({ label := "branch 2 of R0 / Input.Day (line 16)", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 6)) (Fox.Expr.op "<=" (Fox.Expr.num 6) (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.num 6) (Fox.Expr.num 1)) (Fox.Expr.truth true)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- branch 1 of R0 / Input.Determine (line 18)
theorem vc301 : Query.Valid ({ label := "branch 1 of R0 / Input.Determine (line 18)", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 6)) (Fox.Expr.op "<=" (Fox.Expr.num 6) (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- contract Route5
theorem vc302 : Query.Valid ({ label := "contract Route5", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 5)) (Fox.Expr.op "<=" (Fox.Expr.num 5) (Fox.Expr.num 20))) (Fox.Expr.op "==" (Fox.Expr.num 5) (Fox.Expr.num 1)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- branch 2 of R0 / Input.Day (line 16)
theorem vc303 : Query.Valid ({ label := "branch 2 of R0 / Input.Day (line 16)", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 5)) (Fox.Expr.op "<=" (Fox.Expr.num 5) (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.num 5) (Fox.Expr.num 1)) (Fox.Expr.truth true)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- branch 1 of R0 / Input.Determine (line 18)
theorem vc304 : Query.Valid ({ label := "branch 1 of R0 / Input.Determine (line 18)", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 5)) (Fox.Expr.op "<=" (Fox.Expr.num 5) (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- contract Route5
theorem vc305 : Query.Valid ({ label := "contract Route5", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 4)) (Fox.Expr.op "<=" (Fox.Expr.num 4) (Fox.Expr.num 20))) (Fox.Expr.op "==" (Fox.Expr.num 4) (Fox.Expr.num 1)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- branch 2 of R0 / Input.Day (line 16)
theorem vc306 : Query.Valid ({ label := "branch 2 of R0 / Input.Day (line 16)", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 4)) (Fox.Expr.op "<=" (Fox.Expr.num 4) (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.num 4) (Fox.Expr.num 1)) (Fox.Expr.truth true)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- branch 1 of R0 / Input.Determine (line 18)
theorem vc307 : Query.Valid ({ label := "branch 1 of R0 / Input.Determine (line 18)", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 4)) (Fox.Expr.op "<=" (Fox.Expr.num 4) (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- contract Route5
theorem vc308 : Query.Valid ({ label := "contract Route5", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 3)) (Fox.Expr.op "<=" (Fox.Expr.num 3) (Fox.Expr.num 20))) (Fox.Expr.op "==" (Fox.Expr.num 3) (Fox.Expr.num 1)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- branch 2 of R0 / Input.Day (line 16)
theorem vc309 : Query.Valid ({ label := "branch 2 of R0 / Input.Day (line 16)", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 3)) (Fox.Expr.op "<=" (Fox.Expr.num 3) (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.num 3) (Fox.Expr.num 1)) (Fox.Expr.truth true)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- branch 1 of R0 / Input.Determine (line 18)
theorem vc310 : Query.Valid ({ label := "branch 1 of R0 / Input.Determine (line 18)", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 3)) (Fox.Expr.op "<=" (Fox.Expr.num 3) (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- contract Route5
theorem vc311 : Query.Valid ({ label := "contract Route5", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 2)) (Fox.Expr.op "<=" (Fox.Expr.num 2) (Fox.Expr.num 20))) (Fox.Expr.op "==" (Fox.Expr.num 2) (Fox.Expr.num 1)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- branch 2 of R0 / Input.Day (line 16)
theorem vc312 : Query.Valid ({ label := "branch 2 of R0 / Input.Day (line 16)", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 2)) (Fox.Expr.op "<=" (Fox.Expr.num 2) (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.num 2) (Fox.Expr.num 1)) (Fox.Expr.truth true)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- branch 1 of R0 / Input.Determine (line 18)
theorem vc313 : Query.Valid ({ label := "branch 1 of R0 / Input.Determine (line 18)", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 2)) (Fox.Expr.op "<=" (Fox.Expr.num 2) (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- contract Route5
theorem vc314 : Query.Valid ({ label := "contract Route5", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 1)) (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 20))) (Fox.Expr.op "==" (Fox.Expr.num 1) (Fox.Expr.num 1)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- branch 2 of R0 / Input.Day (line 16)
theorem vc315 : Query.Valid ({ label := "branch 2 of R0 / Input.Day (line 16)", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 1)) (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 20))) (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.num 1) (Fox.Expr.num 1)) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- branch 1 of R0 / Input.Determine (line 18)
theorem vc316 : Query.Valid ({ label := "branch 1 of R0 / Input.Determine (line 18)", formula := Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 1)) (Fox.Expr.op "<=" (Fox.Expr.num 1) (Fox.Expr.num 20)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
end Generated
