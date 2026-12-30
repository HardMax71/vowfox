-- vowfox evidence [[],[],[],[],[],[],null,null,[],null,null,null,null,[],null,null,null,null,[],null,null,null,null,null,null,null,[],null,null,null,null,[],null,null,null,null,[],null,null,null,null,null,null,null,null,null,null,[],null,null,null,null,[],null,null,null,null,null,null,null,[],null,null,null,null,null,null,null,[],null,null,null,null,null,null,null,null,null,null,null,null,null,[],null,null,null,null,[],null,null,null,null,null,null,null,null,null,null,null,null,null,null,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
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
  | S_Ready : S
  | S_ManagerOnly : S
  | S_FinanceOnly : S
  | S_Both : S
  | S_Issued : S
inductive E where
  | E_Desk_Manager : E
  | E_Desk_Finance : E
  | E_Desk_Revise : E
  | E_Desk_Issue : E
inductive W where
  | W_Ledger_Invoice : W
def valid : S → Prop
  | (S.S_fresh) => True
  | (S.S_Ready) => True
  | (S.S_ManagerOnly) => True
  | (S.S_FinanceOnly) => True
  | (S.S_Both) => True
  | (S.S_Issued) => True
def port : W → String
  | (W.W_Ledger_Invoice) => "Ledger.Invoice"
def safe : W → Prop
  | (W.W_Ledger_Invoice) => True
def admitted : S → E → Prop
  | (S.S_fresh), (E.E_Desk_Manager) => True
  | (S.S_fresh), (E.E_Desk_Finance) => True
  | (S.S_fresh), (E.E_Desk_Revise) => True
  | (S.S_fresh), (E.E_Desk_Issue) => True
  | (S.S_Ready), (E.E_Desk_Manager) => True
  | (S.S_Ready), (E.E_Desk_Finance) => True
  | (S.S_Ready), (E.E_Desk_Revise) => True
  | (S.S_Ready), (E.E_Desk_Issue) => True
  | (S.S_ManagerOnly), (E.E_Desk_Manager) => True
  | (S.S_ManagerOnly), (E.E_Desk_Finance) => True
  | (S.S_ManagerOnly), (E.E_Desk_Revise) => True
  | (S.S_ManagerOnly), (E.E_Desk_Issue) => True
  | (S.S_FinanceOnly), (E.E_Desk_Manager) => True
  | (S.S_FinanceOnly), (E.E_Desk_Finance) => True
  | (S.S_FinanceOnly), (E.E_Desk_Revise) => True
  | (S.S_FinanceOnly), (E.E_Desk_Issue) => True
  | (S.S_Both), (E.E_Desk_Manager) => True
  | (S.S_Both), (E.E_Desk_Finance) => True
  | (S.S_Both), (E.E_Desk_Revise) => True
  | (S.S_Both), (E.E_Desk_Issue) => True
  | (S.S_Issued), (E.E_Desk_Manager) => True
  | (S.S_Issued), (E.E_Desk_Finance) => True
  | (S.S_Issued), (E.E_Desk_Revise) => True
  | (S.S_Issued), (E.E_Desk_Issue) => True
def rules : S → E → List (Arm (Result S W))
  | (S.S_fresh), (E.E_Desk_Manager) => [⟨True, (Result.commit (S.S_ManagerOnly) [])⟩]
  | (S.S_fresh), (E.E_Desk_Finance) => [⟨True, (Result.commit (S.S_FinanceOnly) [])⟩]
  | (S.S_fresh), (E.E_Desk_Revise) => [⟨True, (Result.commit (S.S_Ready) [])⟩]
  | (S.S_fresh), (E.E_Desk_Issue) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_Ready), (E.E_Desk_Manager) => [⟨True, (Result.commit (S.S_ManagerOnly) [])⟩]
  | (S.S_Ready), (E.E_Desk_Finance) => [⟨True, (Result.commit (S.S_FinanceOnly) [])⟩]
  | (S.S_Ready), (E.E_Desk_Revise) => [⟨True, (Result.commit (S.S_Ready) [])⟩]
  | (S.S_Ready), (E.E_Desk_Issue) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_ManagerOnly), (E.E_Desk_Manager) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_ManagerOnly), (E.E_Desk_Finance) => [⟨True, (Result.commit (S.S_Both) [])⟩]
  | (S.S_ManagerOnly), (E.E_Desk_Revise) => [⟨True, (Result.commit (S.S_Ready) [])⟩]
  | (S.S_ManagerOnly), (E.E_Desk_Issue) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_FinanceOnly), (E.E_Desk_Manager) => [⟨True, (Result.commit (S.S_Both) [])⟩]
  | (S.S_FinanceOnly), (E.E_Desk_Finance) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_FinanceOnly), (E.E_Desk_Revise) => [⟨True, (Result.commit (S.S_Ready) [])⟩]
  | (S.S_FinanceOnly), (E.E_Desk_Issue) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_Both), (E.E_Desk_Manager) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_Both), (E.E_Desk_Finance) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_Both), (E.E_Desk_Revise) => [⟨True, (Result.commit (S.S_Ready) [])⟩]
  | (S.S_Both), (E.E_Desk_Issue) => [⟨True, (Result.commit (S.S_Issued) [(W.W_Ledger_Invoice)])⟩]
  | (S.S_Issued), (E.E_Desk_Manager) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_Issued), (E.E_Desk_Finance) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_Issued), (E.E_Desk_Revise) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_Issued), (E.E_Desk_Issue) => [⟨True, (Result.reject "Unavailable")⟩]
def required : S → E → Result S W → Prop
  | (S.S_fresh), (E.E_Desk_Manager), d => True ∧ (True → (match d with | .commit (S.S_ManagerOnly) ws => ((S.S_ManagerOnly) = (S.S_ManagerOnly)) ∧ ws = [] | _ => False))
  | (S.S_fresh), (E.E_Desk_Finance), d => True ∧ (True → (match d with | .commit (S.S_FinanceOnly) ws => ((S.S_FinanceOnly) = (S.S_FinanceOnly)) ∧ ws = [] | _ => False))
  | (S.S_fresh), (E.E_Desk_Revise), d => True ∧ (True → (match d with | .commit (S.S_Ready) ws => ((S.S_Ready) = (S.S_Ready)) ∧ ws = [] | _ => False))
  | (S.S_fresh), (E.E_Desk_Issue), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_Ready), (E.E_Desk_Manager), d => True ∧ (True → (match d with | .commit (S.S_ManagerOnly) ws => ((S.S_ManagerOnly) = (S.S_ManagerOnly)) ∧ ws = [] | _ => False))
  | (S.S_Ready), (E.E_Desk_Finance), d => True ∧ (True → (match d with | .commit (S.S_FinanceOnly) ws => ((S.S_FinanceOnly) = (S.S_FinanceOnly)) ∧ ws = [] | _ => False))
  | (S.S_Ready), (E.E_Desk_Revise), d => True ∧ (True → (match d with | .commit (S.S_Ready) ws => ((S.S_Ready) = (S.S_Ready)) ∧ ws = [] | _ => False))
  | (S.S_Ready), (E.E_Desk_Issue), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_ManagerOnly), (E.E_Desk_Manager), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_ManagerOnly), (E.E_Desk_Finance), d => True ∧ (True → (match d with | .commit (S.S_Both) ws => ((S.S_Both) = (S.S_Both)) ∧ ws = [] | _ => False))
  | (S.S_ManagerOnly), (E.E_Desk_Revise), d => True ∧ (True → (match d with | .commit (S.S_Ready) ws => ((S.S_Ready) = (S.S_Ready)) ∧ ws = [] | _ => False))
  | (S.S_ManagerOnly), (E.E_Desk_Issue), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_FinanceOnly), (E.E_Desk_Manager), d => True ∧ (True → (match d with | .commit (S.S_Both) ws => ((S.S_Both) = (S.S_Both)) ∧ ws = [] | _ => False))
  | (S.S_FinanceOnly), (E.E_Desk_Finance), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_FinanceOnly), (E.E_Desk_Revise), d => True ∧ (True → (match d with | .commit (S.S_Ready) ws => ((S.S_Ready) = (S.S_Ready)) ∧ ws = [] | _ => False))
  | (S.S_FinanceOnly), (E.E_Desk_Issue), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_Both), (E.E_Desk_Manager), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_Both), (E.E_Desk_Finance), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_Both), (E.E_Desk_Revise), d => True ∧ (True → (match d with | .commit (S.S_Ready) ws => ((S.S_Ready) = (S.S_Ready)) ∧ ws = [] | _ => False))
  | (S.S_Both), (E.E_Desk_Issue), d => True ∧ (True → (match d with | .commit (S.S_Issued) ws => ((S.S_Issued) = (S.S_Issued)) ∧ ws = [(W.W_Ledger_Invoice)] | _ => False))
  | (S.S_Issued), (E.E_Desk_Manager), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_Issued), (E.E_Desk_Finance), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_Issued), (E.E_Desk_Revise), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_Issued), (E.E_Desk_Issue), d => True ∧ (True → (d = Result.reject "Unavailable"))
def reversible : S → E → Bool
  | (S.S_fresh), (E.E_Desk_Manager) => false
  | (S.S_fresh), (E.E_Desk_Finance) => false
  | (S.S_fresh), (E.E_Desk_Revise) => false
  | (S.S_fresh), (E.E_Desk_Issue) => false
  | (S.S_Ready), (E.E_Desk_Manager) => false
  | (S.S_Ready), (E.E_Desk_Finance) => false
  | (S.S_Ready), (E.E_Desk_Revise) => false
  | (S.S_Ready), (E.E_Desk_Issue) => false
  | (S.S_ManagerOnly), (E.E_Desk_Manager) => false
  | (S.S_ManagerOnly), (E.E_Desk_Finance) => false
  | (S.S_ManagerOnly), (E.E_Desk_Revise) => false
  | (S.S_ManagerOnly), (E.E_Desk_Issue) => false
  | (S.S_FinanceOnly), (E.E_Desk_Manager) => false
  | (S.S_FinanceOnly), (E.E_Desk_Finance) => false
  | (S.S_FinanceOnly), (E.E_Desk_Revise) => false
  | (S.S_FinanceOnly), (E.E_Desk_Issue) => false
  | (S.S_Both), (E.E_Desk_Manager) => false
  | (S.S_Both), (E.E_Desk_Finance) => false
  | (S.S_Both), (E.E_Desk_Revise) => false
  | (S.S_Both), (E.E_Desk_Issue) => false
  | (S.S_Issued), (E.E_Desk_Manager) => false
  | (S.S_Issued), (E.E_Desk_Finance) => false
  | (S.S_Issued), (E.E_Desk_Revise) => false
  | (S.S_Issued), (E.E_Desk_Issue) => false
def typed : S → Prop
  | (S.S_fresh) => True
  | (S.S_Ready) => True
  | (S.S_ManagerOnly) => True
  | (S.S_FinanceOnly) => True
  | (S.S_Both) => True
  | (S.S_Issued) => True
def timer : S → Option Nat
  | (S.S_fresh) => none
  | (S.S_Ready) => none
  | (S.S_ManagerOnly) => none
  | (S.S_FinanceOnly) => none
  | (S.S_Both) => none
  | (S.S_Issued) => none
fox_source "module Consulting.Invoice\nkey Engagement\nsource Desk = Manager | Finance | Revise | Issue\nsink Ledger = Invoice\n\nprocess Billing by Engagement {\n  state Ready | ManagerOnly | FinanceOnly | Both | Issued\n\n  start Desk.Manager -> ManagerOnly\n  start Desk.Finance -> FinanceOnly\n  start Desk.Revise -> Ready\n\n  in Ready {\n    on Desk.Manager -> ManagerOnly\n    on Desk.Finance -> FinanceOnly\n  }\n  in ManagerOnly { on Desk.Finance -> Both }\n  in FinanceOnly { on Desk.Manager -> Both }\n  in Ready | ManagerOnly | FinanceOnly | Both {\n    on Desk.Revise -> Ready\n  }\n  in Both { on Desk.Issue -> Issued emit Ledger.Invoice }\n  otherwise reject Unavailable\n}\n\ncontracts complete otherwise reject Unavailable\ncontract InitialManager {\n  in fresh on Desk.Manager must commit ManagerOnly requests exactly []\n}\ncontract InitialFinance {\n  in fresh on Desk.Finance must commit FinanceOnly requests exactly []\n}\ncontract InitialRevision {\n  in fresh on Desk.Revise must commit Ready requests exactly []\n}\ncontract ManagerFirst {\n  in Ready on Desk.Manager must commit ManagerOnly requests exactly []\n}\ncontract FinanceFirst {\n  in Ready on Desk.Finance must commit FinanceOnly requests exactly []\n}\ncontract FinanceSecond {\n  in ManagerOnly on Desk.Finance must commit Both requests exactly []\n}\ncontract ManagerSecond {\n  in FinanceOnly on Desk.Manager must commit Both requests exactly []\n}\ncontract Clear {\n  in Ready | ManagerOnly | FinanceOnly | Both on Desk.Revise\n  must commit Ready requests exactly []\n}\ncontract Send {\n  in Both on Desk.Issue must commit Issued requests exactly [Ledger.Invoice]\n}\n\nexample Revision {\n  Desk.Manager -> ManagerOnly\n  Desk.Finance -> Both\n  Desk.Revise -> Ready\n  Desk.Issue -> reject Unavailable\n  Desk.Finance -> FinanceOnly\n  Desk.Manager -> Both\n  Desk.Issue -> Issued emit Ledger.Invoice\n  Desk.Issue -> reject Unavailable\n}\n" using "1111110010000100001000000010000100001000000000010000100000001000000010000000000000100001000000000000001111111111"
def snapshotBytes : List (List (List Nat)) := [[[109, 111, 100, 117, 108, 101, 32, 67, 111, 110, 115, 117, 108, 116, 105, 110, 103, 46, 73, 110, 118, 111, 105, 99, 101], [107, 101, 121, 32, 69, 110, 103, 97, 103, 101, 109, 101, 110, 116], [115, 111, 117, 114, 99, 101, 32, 68, 101, 115, 107, 32, 61, 32, 77, 97, 110, 97, 103, 101, 114, 32, 124, 32, 70, 105, 110, 97, 110, 99, 101, 32, 124, 32, 82, 101, 118, 105, 115, 101, 32, 124, 32, 73, 115, 115, 117, 101], [115, 105, 110, 107, 32, 76, 101, 100, 103, 101, 114, 32, 61, 32, 73, 110, 118, 111, 105, 99, 101], [], [112, 114, 111, 99, 101, 115, 115, 32, 66, 105, 108, 108, 105, 110, 103, 32, 98, 121, 32, 69, 110, 103, 97, 103, 101, 109, 101, 110, 116, 32, 123], [32, 32, 115, 116, 97, 116, 101, 32, 82, 101, 97, 100, 121, 32, 124, 32, 77, 97, 110, 97, 103, 101, 114, 79, 110, 108, 121, 32, 124, 32, 70, 105, 110, 97, 110, 99, 101, 79, 110, 108, 121, 32, 124, 32, 66, 111, 116, 104, 32, 124, 32, 73, 115, 115, 117, 101, 100], [], [32, 32, 115, 116, 97, 114, 116, 32, 68, 101, 115, 107, 46, 77, 97, 110, 97, 103, 101, 114, 32, 45, 62, 32, 77, 97, 110, 97, 103, 101, 114, 79, 110, 108, 121], [32, 32, 115, 116, 97, 114, 116, 32, 68, 101, 115, 107, 46, 70, 105, 110, 97, 110, 99, 101, 32, 45, 62, 32, 70, 105, 110, 97, 110, 99, 101, 79, 110, 108, 121], [32, 32, 115, 116, 97, 114, 116, 32, 68, 101, 115, 107, 46, 82, 101, 118, 105, 115, 101, 32, 45, 62, 32, 82, 101, 97, 100, 121], [], [32, 32, 105, 110, 32, 82, 101, 97, 100, 121, 32, 123], [32, 32, 32, 32, 111, 110, 32, 68, 101, 115, 107, 46, 77, 97, 110, 97, 103, 101, 114, 32, 45, 62, 32, 77, 97, 110, 97, 103, 101, 114, 79, 110, 108, 121], [32, 32, 32, 32, 111, 110, 32, 68, 101, 115, 107, 46, 70, 105, 110, 97, 110, 99, 101, 32, 45, 62, 32, 70, 105, 110, 97, 110, 99, 101, 79, 110, 108, 121], [32, 32, 125], [32, 32, 105, 110, 32, 77, 97, 110, 97, 103, 101, 114, 79, 110, 108, 121, 32, 123, 32, 111, 110, 32, 68, 101, 115, 107, 46, 70, 105, 110, 97, 110, 99, 101, 32, 45, 62, 32, 66, 111, 116, 104, 32, 125], [32, 32, 105, 110, 32, 70, 105, 110, 97, 110, 99, 101, 79, 110, 108, 121, 32, 123, 32, 111, 110, 32, 68, 101, 115, 107, 46, 77, 97, 110, 97, 103, 101, 114, 32, 45, 62, 32, 66, 111, 116, 104, 32, 125], [32, 32, 105, 110, 32, 82, 101, 97, 100, 121, 32, 124, 32, 77, 97, 110, 97, 103, 101, 114, 79, 110, 108, 121, 32, 124, 32, 70, 105, 110, 97, 110, 99, 101, 79, 110, 108, 121, 32, 124, 32, 66, 111, 116, 104, 32, 123], [32, 32, 32, 32, 111, 110, 32, 68, 101, 115, 107, 46, 82, 101, 118, 105, 115, 101, 32, 45, 62, 32, 82, 101, 97, 100, 121], [32, 32, 125], [32, 32, 105, 110, 32, 66, 111, 116, 104, 32, 123, 32, 111, 110, 32, 68, 101, 115, 107, 46, 73, 115, 115, 117, 101, 32, 45, 62, 32, 73, 115, 115, 117, 101, 100, 32, 101, 109, 105, 116, 32, 76, 101, 100, 103, 101, 114, 46, 73, 110, 118, 111, 105, 99, 101, 32, 125], [32, 32, 111, 116, 104, 101, 114, 119, 105, 115, 101, 32, 114, 101, 106, 101, 99, 116, 32, 85, 110, 97, 118, 97, 105, 108, 97, 98, 108, 101], [125], [], [99, 111, 110, 116, 114, 97, 99, 116, 115, 32, 99, 111, 109, 112, 108, 101, 116, 101, 32, 111, 116, 104, 101, 114, 119, 105, 115, 101, 32, 114, 101, 106, 101, 99, 116, 32, 85, 110, 97, 118, 97, 105, 108, 97, 98, 108, 101], [99, 111, 110, 116, 114, 97, 99, 116, 32, 73, 110, 105, 116, 105, 97, 108, 77, 97, 110, 97, 103, 101, 114, 32, 123], [32, 32, 105, 110, 32, 102, 114, 101, 115, 104, 32, 111, 110, 32, 68, 101, 115, 107, 46, 77, 97, 110, 97, 103, 101, 114, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 77, 97, 110, 97, 103, 101, 114, 79, 110, 108, 121, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 93], [125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 73, 110, 105, 116, 105, 97, 108, 70, 105, 110, 97, 110, 99, 101, 32, 123], [32, 32, 105, 110, 32, 102, 114, 101, 115, 104, 32, 111, 110, 32, 68, 101, 115, 107, 46, 70, 105, 110, 97, 110, 99, 101, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 70, 105, 110, 97, 110, 99, 101, 79, 110, 108, 121, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 93], [125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 73, 110, 105, 116, 105, 97, 108, 82, 101, 118, 105, 115, 105, 111, 110, 32, 123], [32, 32, 105, 110, 32, 102, 114, 101, 115, 104, 32, 111, 110, 32, 68, 101, 115, 107, 46, 82, 101, 118, 105, 115, 101, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 82, 101, 97, 100, 121, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 93], [125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 77, 97, 110, 97, 103, 101, 114, 70, 105, 114, 115, 116, 32, 123], [32, 32, 105, 110, 32, 82, 101, 97, 100, 121, 32, 111, 110, 32, 68, 101, 115, 107, 46, 77, 97, 110, 97, 103, 101, 114, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 77, 97, 110, 97, 103, 101, 114, 79, 110, 108, 121, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 93], [125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 70, 105, 110, 97, 110, 99, 101, 70, 105, 114, 115, 116, 32, 123], [32, 32, 105, 110, 32, 82, 101, 97, 100, 121, 32, 111, 110, 32, 68, 101, 115, 107, 46, 70, 105, 110, 97, 110, 99, 101, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 70, 105, 110, 97, 110, 99, 101, 79, 110, 108, 121, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 93], [125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 70, 105, 110, 97, 110, 99, 101, 83, 101, 99, 111, 110, 100, 32, 123], [32, 32, 105, 110, 32, 77, 97, 110, 97, 103, 101, 114, 79, 110, 108, 121, 32, 111, 110, 32, 68, 101, 115, 107, 46, 70, 105, 110, 97, 110, 99, 101, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 66, 111, 116, 104, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 93], [125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 77, 97, 110, 97, 103, 101, 114, 83, 101, 99, 111, 110, 100, 32, 123], [32, 32, 105, 110, 32, 70, 105, 110, 97, 110, 99, 101, 79, 110, 108, 121, 32, 111, 110, 32, 68, 101, 115, 107, 46, 77, 97, 110, 97, 103, 101, 114, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 66, 111, 116, 104, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 93], [125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 67, 108, 101, 97, 114, 32, 123], [32, 32, 105, 110, 32, 82, 101, 97, 100, 121, 32, 124, 32, 77, 97, 110, 97, 103, 101, 114, 79, 110, 108, 121, 32, 124, 32, 70, 105, 110, 97, 110, 99, 101, 79, 110, 108, 121, 32, 124, 32, 66, 111, 116, 104, 32, 111, 110, 32, 68, 101, 115, 107, 46, 82, 101, 118, 105, 115, 101], [32, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 82, 101, 97, 100, 121, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 93], [125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 83, 101, 110, 100, 32, 123], [32, 32, 105, 110, 32, 66, 111, 116, 104, 32, 111, 110, 32, 68, 101, 115, 107, 46, 73, 115, 115, 117, 101, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 73, 115, 115, 117, 101, 100, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 76, 101, 100, 103, 101, 114, 46, 73, 110, 118, 111, 105, 99, 101, 93], [125], [], [101, 120, 97, 109, 112, 108, 101, 32, 82, 101, 118, 105, 115, 105, 111, 110, 32, 123], [32, 32, 68, 101, 115, 107, 46, 77, 97, 110, 97, 103, 101, 114, 32, 45, 62, 32, 77, 97, 110, 97, 103, 101, 114, 79, 110, 108, 121], [32, 32, 68, 101, 115, 107, 46, 70, 105, 110, 97, 110, 99, 101, 32, 45, 62, 32, 66, 111, 116, 104], [32, 32, 68, 101, 115, 107, 46, 82, 101, 118, 105, 115, 101, 32, 45, 62, 32, 82, 101, 97, 100, 121], [32, 32, 68, 101, 115, 107, 46, 73, 115, 115, 117, 101, 32, 45, 62, 32, 114, 101, 106, 101, 99, 116, 32, 85, 110, 97, 118, 97, 105, 108, 97, 98, 108, 101], [32, 32, 68, 101, 115, 107, 46, 70, 105, 110, 97, 110, 99, 101, 32, 45, 62, 32, 70, 105, 110, 97, 110, 99, 101, 79, 110, 108, 121], [32, 32, 68, 101, 115, 107, 46, 77, 97, 110, 97, 103, 101, 114, 32, 45, 62, 32, 66, 111, 116, 104], [32, 32, 68, 101, 115, 107, 46, 73, 115, 115, 117, 101, 32, 45, 62, 32, 73, 115, 115, 117, 101, 100, 32, 101, 109, 105, 116, 32, 76, 101, 100, 103, 101, 114, 46, 73, 110, 118, 111, 105, 99, 101], [32, 32, 68, 101, 115, 107, 46, 73, 115, 115, 117, 101, 32, 45, 62, 32, 114, 101, 106, 101, 99, 116, 32, 85, 110, 97, 118, 97, 105, 108, 97, 98, 108, 101], [125], []]]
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
-- inhabited Ready
theorem vc1 : Query.Valid ({ label := "inhabited Ready", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- inhabited ManagerOnly
theorem vc2 : Query.Valid ({ label := "inhabited ManagerOnly", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- inhabited FinanceOnly
theorem vc3 : Query.Valid ({ label := "inhabited FinanceOnly", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- inhabited Both
theorem vc4 : Query.Valid ({ label := "inhabited Both", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- inhabited Issued
theorem vc5 : Query.Valid ({ label := "inhabited Issued", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- fresh / Desk.Manager guard gap
theorem vc6 : Query.Valid ({ label := "fresh / Desk.Manager guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Manager contract gap
theorem vc7 : Query.Valid ({ label := "fresh / Desk.Manager contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Manager line 9 feasible branch
theorem vc8 : Query.Valid ({ label := "fresh / Desk.Manager line 9 feasible branch", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- fresh / Desk.Manager line 9 output range
theorem vc9 : Query.Valid ({ label := "fresh / Desk.Manager line 9 output range", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Manager line 9 contract InitialManager
theorem vc10 : Query.Valid ({ label := "fresh / Desk.Manager line 9 contract InitialManager", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Finance guard gap
theorem vc11 : Query.Valid ({ label := "fresh / Desk.Finance guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Finance contract gap
theorem vc12 : Query.Valid ({ label := "fresh / Desk.Finance contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Finance line 10 feasible branch
theorem vc13 : Query.Valid ({ label := "fresh / Desk.Finance line 10 feasible branch", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- fresh / Desk.Finance line 10 output range
theorem vc14 : Query.Valid ({ label := "fresh / Desk.Finance line 10 output range", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Finance line 10 contract InitialFinance
theorem vc15 : Query.Valid ({ label := "fresh / Desk.Finance line 10 contract InitialFinance", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Revise guard gap
theorem vc16 : Query.Valid ({ label := "fresh / Desk.Revise guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Revise contract gap
theorem vc17 : Query.Valid ({ label := "fresh / Desk.Revise contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Revise line 11 feasible branch
theorem vc18 : Query.Valid ({ label := "fresh / Desk.Revise line 11 feasible branch", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- fresh / Desk.Revise line 11 output range
theorem vc19 : Query.Valid ({ label := "fresh / Desk.Revise line 11 output range", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Revise line 11 contract InitialRevision
theorem vc20 : Query.Valid ({ label := "fresh / Desk.Revise line 11 contract InitialRevision", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Issue guard gap
theorem vc21 : Query.Valid ({ label := "fresh / Desk.Issue guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Issue contract gap
theorem vc22 : Query.Valid ({ label := "fresh / Desk.Issue contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Issue line 6 contract fallback
theorem vc23 : Query.Valid ({ label := "fresh / Desk.Issue line 6 contract fallback", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Ready / Desk.Manager guard gap
theorem vc24 : Query.Valid ({ label := "Ready / Desk.Manager guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Ready / Desk.Manager contract gap
theorem vc25 : Query.Valid ({ label := "Ready / Desk.Manager contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Ready / Desk.Manager line 14 feasible branch
theorem vc26 : Query.Valid ({ label := "Ready / Desk.Manager line 14 feasible branch", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- Ready / Desk.Manager line 14 output range
theorem vc27 : Query.Valid ({ label := "Ready / Desk.Manager line 14 output range", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Ready / Desk.Manager line 14 contract ManagerFirst
theorem vc28 : Query.Valid ({ label := "Ready / Desk.Manager line 14 contract ManagerFirst", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Ready / Desk.Finance guard gap
theorem vc29 : Query.Valid ({ label := "Ready / Desk.Finance guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Ready / Desk.Finance contract gap
theorem vc30 : Query.Valid ({ label := "Ready / Desk.Finance contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Ready / Desk.Finance line 15 feasible branch
theorem vc31 : Query.Valid ({ label := "Ready / Desk.Finance line 15 feasible branch", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- Ready / Desk.Finance line 15 output range
theorem vc32 : Query.Valid ({ label := "Ready / Desk.Finance line 15 output range", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Ready / Desk.Finance line 15 contract FinanceFirst
theorem vc33 : Query.Valid ({ label := "Ready / Desk.Finance line 15 contract FinanceFirst", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Ready / Desk.Revise guard gap
theorem vc34 : Query.Valid ({ label := "Ready / Desk.Revise guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Ready / Desk.Revise contract gap
theorem vc35 : Query.Valid ({ label := "Ready / Desk.Revise contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Ready / Desk.Revise line 20 feasible branch
theorem vc36 : Query.Valid ({ label := "Ready / Desk.Revise line 20 feasible branch", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- Ready / Desk.Revise line 20 output range
theorem vc37 : Query.Valid ({ label := "Ready / Desk.Revise line 20 output range", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Ready / Desk.Revise line 20 contract Clear
theorem vc38 : Query.Valid ({ label := "Ready / Desk.Revise line 20 contract Clear", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Ready / Desk.Issue guard gap
theorem vc39 : Query.Valid ({ label := "Ready / Desk.Issue guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Ready / Desk.Issue contract gap
theorem vc40 : Query.Valid ({ label := "Ready / Desk.Issue contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Ready / Desk.Issue line 6 contract fallback
theorem vc41 : Query.Valid ({ label := "Ready / Desk.Issue line 6 contract fallback", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- ManagerOnly / Desk.Manager guard gap
theorem vc42 : Query.Valid ({ label := "ManagerOnly / Desk.Manager guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- ManagerOnly / Desk.Manager contract gap
theorem vc43 : Query.Valid ({ label := "ManagerOnly / Desk.Manager contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- ManagerOnly / Desk.Manager line 6 contract fallback
theorem vc44 : Query.Valid ({ label := "ManagerOnly / Desk.Manager line 6 contract fallback", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- ManagerOnly / Desk.Finance guard gap
theorem vc45 : Query.Valid ({ label := "ManagerOnly / Desk.Finance guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- ManagerOnly / Desk.Finance contract gap
theorem vc46 : Query.Valid ({ label := "ManagerOnly / Desk.Finance contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- ManagerOnly / Desk.Finance line 17 feasible branch
theorem vc47 : Query.Valid ({ label := "ManagerOnly / Desk.Finance line 17 feasible branch", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- ManagerOnly / Desk.Finance line 17 output range
theorem vc48 : Query.Valid ({ label := "ManagerOnly / Desk.Finance line 17 output range", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- ManagerOnly / Desk.Finance line 17 contract FinanceSecond
theorem vc49 : Query.Valid ({ label := "ManagerOnly / Desk.Finance line 17 contract FinanceSecond", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- ManagerOnly / Desk.Revise guard gap
theorem vc50 : Query.Valid ({ label := "ManagerOnly / Desk.Revise guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- ManagerOnly / Desk.Revise contract gap
theorem vc51 : Query.Valid ({ label := "ManagerOnly / Desk.Revise contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- ManagerOnly / Desk.Revise line 20 feasible branch
theorem vc52 : Query.Valid ({ label := "ManagerOnly / Desk.Revise line 20 feasible branch", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- ManagerOnly / Desk.Revise line 20 output range
theorem vc53 : Query.Valid ({ label := "ManagerOnly / Desk.Revise line 20 output range", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- ManagerOnly / Desk.Revise line 20 contract Clear
theorem vc54 : Query.Valid ({ label := "ManagerOnly / Desk.Revise line 20 contract Clear", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- ManagerOnly / Desk.Issue guard gap
theorem vc55 : Query.Valid ({ label := "ManagerOnly / Desk.Issue guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- ManagerOnly / Desk.Issue contract gap
theorem vc56 : Query.Valid ({ label := "ManagerOnly / Desk.Issue contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- ManagerOnly / Desk.Issue line 6 contract fallback
theorem vc57 : Query.Valid ({ label := "ManagerOnly / Desk.Issue line 6 contract fallback", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- FinanceOnly / Desk.Manager guard gap
theorem vc58 : Query.Valid ({ label := "FinanceOnly / Desk.Manager guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- FinanceOnly / Desk.Manager contract gap
theorem vc59 : Query.Valid ({ label := "FinanceOnly / Desk.Manager contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- FinanceOnly / Desk.Manager line 18 feasible branch
theorem vc60 : Query.Valid ({ label := "FinanceOnly / Desk.Manager line 18 feasible branch", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- FinanceOnly / Desk.Manager line 18 output range
theorem vc61 : Query.Valid ({ label := "FinanceOnly / Desk.Manager line 18 output range", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- FinanceOnly / Desk.Manager line 18 contract ManagerSecond
theorem vc62 : Query.Valid ({ label := "FinanceOnly / Desk.Manager line 18 contract ManagerSecond", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- FinanceOnly / Desk.Finance guard gap
theorem vc63 : Query.Valid ({ label := "FinanceOnly / Desk.Finance guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- FinanceOnly / Desk.Finance contract gap
theorem vc64 : Query.Valid ({ label := "FinanceOnly / Desk.Finance contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- FinanceOnly / Desk.Finance line 6 contract fallback
theorem vc65 : Query.Valid ({ label := "FinanceOnly / Desk.Finance line 6 contract fallback", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- FinanceOnly / Desk.Revise guard gap
theorem vc66 : Query.Valid ({ label := "FinanceOnly / Desk.Revise guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- FinanceOnly / Desk.Revise contract gap
theorem vc67 : Query.Valid ({ label := "FinanceOnly / Desk.Revise contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- FinanceOnly / Desk.Revise line 20 feasible branch
theorem vc68 : Query.Valid ({ label := "FinanceOnly / Desk.Revise line 20 feasible branch", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- FinanceOnly / Desk.Revise line 20 output range
theorem vc69 : Query.Valid ({ label := "FinanceOnly / Desk.Revise line 20 output range", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- FinanceOnly / Desk.Revise line 20 contract Clear
theorem vc70 : Query.Valid ({ label := "FinanceOnly / Desk.Revise line 20 contract Clear", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- FinanceOnly / Desk.Issue guard gap
theorem vc71 : Query.Valid ({ label := "FinanceOnly / Desk.Issue guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- FinanceOnly / Desk.Issue contract gap
theorem vc72 : Query.Valid ({ label := "FinanceOnly / Desk.Issue contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- FinanceOnly / Desk.Issue line 6 contract fallback
theorem vc73 : Query.Valid ({ label := "FinanceOnly / Desk.Issue line 6 contract fallback", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Both / Desk.Manager guard gap
theorem vc74 : Query.Valid ({ label := "Both / Desk.Manager guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Both / Desk.Manager contract gap
theorem vc75 : Query.Valid ({ label := "Both / Desk.Manager contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Both / Desk.Manager line 6 contract fallback
theorem vc76 : Query.Valid ({ label := "Both / Desk.Manager line 6 contract fallback", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Both / Desk.Finance guard gap
theorem vc77 : Query.Valid ({ label := "Both / Desk.Finance guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Both / Desk.Finance contract gap
theorem vc78 : Query.Valid ({ label := "Both / Desk.Finance contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Both / Desk.Finance line 6 contract fallback
theorem vc79 : Query.Valid ({ label := "Both / Desk.Finance line 6 contract fallback", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Both / Desk.Revise guard gap
theorem vc80 : Query.Valid ({ label := "Both / Desk.Revise guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Both / Desk.Revise contract gap
theorem vc81 : Query.Valid ({ label := "Both / Desk.Revise contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Both / Desk.Revise line 20 feasible branch
theorem vc82 : Query.Valid ({ label := "Both / Desk.Revise line 20 feasible branch", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- Both / Desk.Revise line 20 output range
theorem vc83 : Query.Valid ({ label := "Both / Desk.Revise line 20 output range", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Both / Desk.Revise line 20 contract Clear
theorem vc84 : Query.Valid ({ label := "Both / Desk.Revise line 20 contract Clear", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Both / Desk.Issue guard gap
theorem vc85 : Query.Valid ({ label := "Both / Desk.Issue guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Both / Desk.Issue contract gap
theorem vc86 : Query.Valid ({ label := "Both / Desk.Issue contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Both / Desk.Issue line 22 feasible branch
theorem vc87 : Query.Valid ({ label := "Both / Desk.Issue line 22 feasible branch", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- Both / Desk.Issue line 22 output range
theorem vc88 : Query.Valid ({ label := "Both / Desk.Issue line 22 output range", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Both / Desk.Issue line 22 contract Send
theorem vc89 : Query.Valid ({ label := "Both / Desk.Issue line 22 contract Send", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Issued / Desk.Manager guard gap
theorem vc90 : Query.Valid ({ label := "Issued / Desk.Manager guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Issued / Desk.Manager contract gap
theorem vc91 : Query.Valid ({ label := "Issued / Desk.Manager contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Issued / Desk.Manager line 6 contract fallback
theorem vc92 : Query.Valid ({ label := "Issued / Desk.Manager line 6 contract fallback", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Issued / Desk.Finance guard gap
theorem vc93 : Query.Valid ({ label := "Issued / Desk.Finance guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Issued / Desk.Finance contract gap
theorem vc94 : Query.Valid ({ label := "Issued / Desk.Finance contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Issued / Desk.Finance line 6 contract fallback
theorem vc95 : Query.Valid ({ label := "Issued / Desk.Finance line 6 contract fallback", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Issued / Desk.Revise guard gap
theorem vc96 : Query.Valid ({ label := "Issued / Desk.Revise guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Issued / Desk.Revise contract gap
theorem vc97 : Query.Valid ({ label := "Issued / Desk.Revise contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Issued / Desk.Revise line 6 contract fallback
theorem vc98 : Query.Valid ({ label := "Issued / Desk.Revise line 6 contract fallback", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Issued / Desk.Issue guard gap
theorem vc99 : Query.Valid ({ label := "Issued / Desk.Issue guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Issued / Desk.Issue contract gap
theorem vc100 : Query.Valid ({ label := "Issued / Desk.Issue contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Issued / Desk.Issue line 6 contract fallback
theorem vc101 : Query.Valid ({ label := "Issued / Desk.Issue line 6 contract fallback", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- opening commit
theorem vc102 : Query.Valid ({ label := "opening commit", formula := Fox.Expr.op "or" (Fox.Expr.truth true) (Fox.Expr.op "or" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- applicable InitialManager
theorem vc103 : Query.Valid ({ label := "applicable InitialManager", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- applicable InitialFinance
theorem vc104 : Query.Valid ({ label := "applicable InitialFinance", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- applicable InitialRevision
theorem vc105 : Query.Valid ({ label := "applicable InitialRevision", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- applicable ManagerFirst
theorem vc106 : Query.Valid ({ label := "applicable ManagerFirst", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- applicable FinanceFirst
theorem vc107 : Query.Valid ({ label := "applicable FinanceFirst", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- applicable Clear
theorem vc108 : Query.Valid ({ label := "applicable Clear", formula := Fox.Expr.op "or" (Fox.Expr.truth true) (Fox.Expr.op "or" (Fox.Expr.truth true) (Fox.Expr.op "or" (Fox.Expr.truth true) (Fox.Expr.truth true))), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- applicable FinanceSecond
theorem vc109 : Query.Valid ({ label := "applicable FinanceSecond", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- applicable ManagerSecond
theorem vc110 : Query.Valid ({ label := "applicable ManagerSecond", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- applicable Send
theorem vc111 : Query.Valid ({ label := "applicable Send", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)

theorem sourceAccepted : Fox.Parser.acceptsFiles inputLines parsed = true := by
  rw [Fox.Parser.acceptsFiles, exactInput]
  decide +kernel
theorem sourceDerived : Fox.Parser.DerivedFiles inputLines parsed :=
  Fox.Parser.derives_files sourceAccepted

theorem bound : (Source.bindTrees parsed).toOption =
    some (Source.core typedProgram,historyPolicy,localExtra) := by decide +kernel

theorem listed : AllSatisfied expected :=
  AllSatisfied.cons vc0 (AllSatisfied.cons vc1 (AllSatisfied.cons vc2 (AllSatisfied.cons vc3 (AllSatisfied.cons vc4 (AllSatisfied.cons vc5 (AllSatisfied.cons vc6 (AllSatisfied.cons vc7 (AllSatisfied.cons vc8 (AllSatisfied.cons vc9 (AllSatisfied.cons vc10 (AllSatisfied.cons vc11 (AllSatisfied.cons vc12 (AllSatisfied.cons vc13 (AllSatisfied.cons vc14 (AllSatisfied.cons vc15 (AllSatisfied.cons vc16 (AllSatisfied.cons vc17 (AllSatisfied.cons vc18 (AllSatisfied.cons vc19 (AllSatisfied.cons vc20 (AllSatisfied.cons vc21 (AllSatisfied.cons vc22 (AllSatisfied.cons vc23 (AllSatisfied.cons vc24 (AllSatisfied.cons vc25 (AllSatisfied.cons vc26 (AllSatisfied.cons vc27 (AllSatisfied.cons vc28 (AllSatisfied.cons vc29 (AllSatisfied.cons vc30 (AllSatisfied.cons vc31 (AllSatisfied.cons vc32 (AllSatisfied.cons vc33 (AllSatisfied.cons vc34 (AllSatisfied.cons vc35 (AllSatisfied.cons vc36 (AllSatisfied.cons vc37 (AllSatisfied.cons vc38 (AllSatisfied.cons vc39 (AllSatisfied.cons vc40 (AllSatisfied.cons vc41 (AllSatisfied.cons vc42 (AllSatisfied.cons vc43 (AllSatisfied.cons vc44 (AllSatisfied.cons vc45 (AllSatisfied.cons vc46 (AllSatisfied.cons vc47 (AllSatisfied.cons vc48 (AllSatisfied.cons vc49 (AllSatisfied.cons vc50 (AllSatisfied.cons vc51 (AllSatisfied.cons vc52 (AllSatisfied.cons vc53 (AllSatisfied.cons vc54 (AllSatisfied.cons vc55 (AllSatisfied.cons vc56 (AllSatisfied.cons vc57 (AllSatisfied.cons vc58 (AllSatisfied.cons vc59 (AllSatisfied.cons vc60 (AllSatisfied.cons vc61 (AllSatisfied.cons vc62 (AllSatisfied.cons vc63 (AllSatisfied.cons vc64 (AllSatisfied.cons vc65 (AllSatisfied.cons vc66 (AllSatisfied.cons vc67 (AllSatisfied.cons vc68 (AllSatisfied.cons vc69 (AllSatisfied.cons vc70 (AllSatisfied.cons vc71 (AllSatisfied.cons vc72 (AllSatisfied.cons vc73 (AllSatisfied.cons vc74 (AllSatisfied.cons vc75 (AllSatisfied.cons vc76 (AllSatisfied.cons vc77 (AllSatisfied.cons vc78 (AllSatisfied.cons vc79 (AllSatisfied.cons vc80 (AllSatisfied.cons vc81 (AllSatisfied.cons vc82 (AllSatisfied.cons vc83 (AllSatisfied.cons vc84 (AllSatisfied.cons vc85 (AllSatisfied.cons vc86 (AllSatisfied.cons vc87 (AllSatisfied.cons vc88 (AllSatisfied.cons vc89 (AllSatisfied.cons vc90 (AllSatisfied.cons vc91 (AllSatisfied.cons vc92 (AllSatisfied.cons vc93 (AllSatisfied.cons vc94 (AllSatisfied.cons vc95 (AllSatisfied.cons vc96 (AllSatisfied.cons vc97 (AllSatisfied.cons vc98 (AllSatisfied.cons vc99 (AllSatisfied.cons vc100 (AllSatisfied.cons vc101 (AllSatisfied.cons vc102 (AllSatisfied.cons vc103 (AllSatisfied.cons vc104 (AllSatisfied.cons vc105 (AllSatisfied.cons vc106 (AllSatisfied.cons vc107 (AllSatisfied.cons vc108 (AllSatisfied.cons vc109 (AllSatisfied.cons vc110 (AllSatisfied.cons vc111 (AllSatisfied.nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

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
-- contract InitialManager
theorem vc112 : Query.Valid ({ label := "contract InitialManager", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)

theorem examplesChecked : Source.exampleCheck parsed = true := by decide +kernel
theorem examplesVerified : Source.ExamplesVerified parsed := Source.example_sound examplesChecked
end Generated
