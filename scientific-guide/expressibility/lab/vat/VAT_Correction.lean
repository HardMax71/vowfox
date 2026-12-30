-- vowfox evidence [[],[],[],[],null,null,[0,0,0],null,null,null,null,[50001,0,0],null,null,null,null,null,[1,0,0],null,null,null,null,null,null,null,null,null,null,null,null,null,null,null,[],null,null,null,null,[],null,null,null,null,null,null,null,[],null,null,null,[],null,null,null,null,null,null,null,null,null,null,null,[50001,0,0],[0,0,0],[1,0,0],[10001,1000100,1],[],[],[],[0,0,0],[1,0,0],[10001,1000100,1],[0,0,0],[50001,0,0],[1,0,0],[],[],[],[],[],[],[],[]]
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
  | S_Choice : S
  | S_NoticeOnly : S
  | S_Selected : S
inductive E where
  | E_Desk_Open : Int → Int → Int → E
  | E_Desk_M1 : E
  | E_Desk_M2 : E
inductive W where
  | W_Action_AdjustReturn : W
  | W_Action_NotifySeparately : W
def valid : S → Prop
  | (S.S_fresh) => True
  | (S.S_Choice) => True
  | (S.S_NoticeOnly) => True
  | (S.S_Selected) => True
def port : W → String
  | (W.W_Action_AdjustReturn) => "Action.AdjustReturn"
  | (W.W_Action_NotifySeparately) => "Action.NotifySeparately"
def safe : W → Prop
  | (W.W_Action_AdjustReturn) => True
  | (W.W_Action_NotifySeparately) => True
def admitted : S → E → Prop
  | (S.S_fresh), (E.E_Desk_Open event_net event_box event_deliberate) => ((((0 : Int) ≤ event_net) ∧ (event_net ≤ (6000000 : Int))) ∧ ((((0 : Int) ≤ event_box) ∧ (event_box ≤ (6000000 : Int))) ∧ (((0 : Int) ≤ event_deliberate) ∧ (event_deliberate ≤ (1 : Int)))))
  | (S.S_fresh), (E.E_Desk_M1) => True
  | (S.S_fresh), (E.E_Desk_M2) => True
  | (S.S_Choice), (E.E_Desk_Open event_net event_box event_deliberate) => ((((0 : Int) ≤ event_net) ∧ (event_net ≤ (6000000 : Int))) ∧ ((((0 : Int) ≤ event_box) ∧ (event_box ≤ (6000000 : Int))) ∧ (((0 : Int) ≤ event_deliberate) ∧ (event_deliberate ≤ (1 : Int)))))
  | (S.S_Choice), (E.E_Desk_M1) => True
  | (S.S_Choice), (E.E_Desk_M2) => True
  | (S.S_NoticeOnly), (E.E_Desk_Open event_net event_box event_deliberate) => ((((0 : Int) ≤ event_net) ∧ (event_net ≤ (6000000 : Int))) ∧ ((((0 : Int) ≤ event_box) ∧ (event_box ≤ (6000000 : Int))) ∧ (((0 : Int) ≤ event_deliberate) ∧ (event_deliberate ≤ (1 : Int)))))
  | (S.S_NoticeOnly), (E.E_Desk_M1) => True
  | (S.S_NoticeOnly), (E.E_Desk_M2) => True
  | (S.S_Selected), (E.E_Desk_Open event_net event_box event_deliberate) => ((((0 : Int) ≤ event_net) ∧ (event_net ≤ (6000000 : Int))) ∧ ((((0 : Int) ≤ event_box) ∧ (event_box ≤ (6000000 : Int))) ∧ (((0 : Int) ≤ event_deliberate) ∧ (event_deliberate ≤ (1 : Int)))))
  | (S.S_Selected), (E.E_Desk_M1) => True
  | (S.S_Selected), (E.E_Desk_M2) => True
def rules : S → E → List (Arm (Result S W))
  | (S.S_fresh), (E.E_Desk_Open event_net event_box event_deliberate) => [⟨(¬ (event_net > (0 : Int))), (Result.reject "Empty")⟩, ⟨((event_net > (0 : Int)) ∧ (((event_deliberate = (1 : Int)) ∨ (event_net > (50000 : Int))) ∨ ((event_net > (10000 : Int)) ∧ ((event_net * (100 : Int)) > event_box)))), (Result.commit (S.S_NoticeOnly) [])⟩, ⟨((event_net > (0 : Int)) ∧ (¬ (((event_deliberate = (1 : Int)) ∨ (event_net > (50000 : Int))) ∨ ((event_net > (10000 : Int)) ∧ ((event_net * (100 : Int)) > event_box))))), (Result.commit (S.S_Choice) [])⟩]
  | (S.S_fresh), (E.E_Desk_M1) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_fresh), (E.E_Desk_M2) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_Choice), (E.E_Desk_Open event_net event_box event_deliberate) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_Choice), (E.E_Desk_M1) => [⟨True, (Result.commit (S.S_Selected) [(W.W_Action_AdjustReturn)])⟩]
  | (S.S_Choice), (E.E_Desk_M2) => [⟨True, (Result.commit (S.S_Selected) [(W.W_Action_NotifySeparately)])⟩]
  | (S.S_NoticeOnly), (E.E_Desk_Open event_net event_box event_deliberate) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_NoticeOnly), (E.E_Desk_M1) => [⟨True, (Result.reject "SeparateRequired")⟩]
  | (S.S_NoticeOnly), (E.E_Desk_M2) => [⟨True, (Result.commit (S.S_Selected) [(W.W_Action_NotifySeparately)])⟩]
  | (S.S_Selected), (E.E_Desk_Open event_net event_box event_deliberate) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_Selected), (E.E_Desk_M1) => [⟨True, (Result.reject "Unavailable")⟩]
  | (S.S_Selected), (E.E_Desk_M2) => [⟨True, (Result.reject "Unavailable")⟩]
def required : S → E → Result S W → Prop
  | (S.S_fresh), (E.E_Desk_Open event_net event_box event_deliberate), d => ((event_net = (0 : Int)) ∨ ((((event_net > (0 : Int)) ∧ (¬ (event_deliberate = (1 : Int)))) ∧ ((event_net ≤ (10000 : Int)) ∨ ((event_net ≤ (50000 : Int)) ∧ ((event_net * (100 : Int)) ≤ event_box)))) ∨ ((event_net > (0 : Int)) ∧ (¬ ((¬ (event_deliberate = (1 : Int))) ∧ ((event_net ≤ (10000 : Int)) ∨ ((event_net ≤ (50000 : Int)) ∧ ((event_net * (100 : Int)) ≤ event_box)))))))) ∧ ((event_net = (0 : Int)) → (d = Result.reject "Empty")) ∧ ((((event_net > (0 : Int)) ∧ (¬ (event_deliberate = (1 : Int)))) ∧ ((event_net ≤ (10000 : Int)) ∨ ((event_net ≤ (50000 : Int)) ∧ ((event_net * (100 : Int)) ≤ event_box)))) → (match d with | .commit (S.S_Choice) ws => ((S.S_Choice) = (S.S_Choice)) ∧ ws = [] | _ => False)) ∧ (((event_net > (0 : Int)) ∧ (¬ ((¬ (event_deliberate = (1 : Int))) ∧ ((event_net ≤ (10000 : Int)) ∨ ((event_net ≤ (50000 : Int)) ∧ ((event_net * (100 : Int)) ≤ event_box)))))) → (match d with | .commit (S.S_NoticeOnly) ws => ((S.S_NoticeOnly) = (S.S_NoticeOnly)) ∧ ws = [] | _ => False))
  | (S.S_fresh), (E.E_Desk_M1), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_fresh), (E.E_Desk_M2), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_Choice), (E.E_Desk_Open event_net event_box event_deliberate), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_Choice), (E.E_Desk_M1), d => True ∧ (True → (match d with | .commit (S.S_Selected) ws => ((S.S_Selected) = (S.S_Selected)) ∧ ws = [(W.W_Action_AdjustReturn)] | _ => False))
  | (S.S_Choice), (E.E_Desk_M2), d => True ∧ (True → (match d with | .commit (S.S_Selected) ws => ((S.S_Selected) = (S.S_Selected)) ∧ ws = [(W.W_Action_NotifySeparately)] | _ => False))
  | (S.S_NoticeOnly), (E.E_Desk_Open event_net event_box event_deliberate), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_NoticeOnly), (E.E_Desk_M1), d => True ∧ (True → (d = Result.reject "SeparateRequired"))
  | (S.S_NoticeOnly), (E.E_Desk_M2), d => True ∧ (True → (match d with | .commit (S.S_Selected) ws => ((S.S_Selected) = (S.S_Selected)) ∧ ws = [(W.W_Action_NotifySeparately)] | _ => False))
  | (S.S_Selected), (E.E_Desk_Open event_net event_box event_deliberate), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_Selected), (E.E_Desk_M1), d => True ∧ (True → (d = Result.reject "Unavailable"))
  | (S.S_Selected), (E.E_Desk_M2), d => True ∧ (True → (d = Result.reject "Unavailable"))
def reversible : S → E → Bool
  | (S.S_fresh), (E.E_Desk_Open event_net event_box event_deliberate) => false
  | (S.S_fresh), (E.E_Desk_M1) => false
  | (S.S_fresh), (E.E_Desk_M2) => false
  | (S.S_Choice), (E.E_Desk_Open event_net event_box event_deliberate) => false
  | (S.S_Choice), (E.E_Desk_M1) => false
  | (S.S_Choice), (E.E_Desk_M2) => false
  | (S.S_NoticeOnly), (E.E_Desk_Open event_net event_box event_deliberate) => false
  | (S.S_NoticeOnly), (E.E_Desk_M1) => false
  | (S.S_NoticeOnly), (E.E_Desk_M2) => false
  | (S.S_Selected), (E.E_Desk_Open event_net event_box event_deliberate) => false
  | (S.S_Selected), (E.E_Desk_M1) => false
  | (S.S_Selected), (E.E_Desk_M2) => false
def typed : S → Prop
  | (S.S_fresh) => True
  | (S.S_Choice) => True
  | (S.S_NoticeOnly) => True
  | (S.S_Selected) => True
def timer : S → Option Nat
  | (S.S_fresh) => none
  | (S.S_Choice) => none
  | (S.S_NoticeOnly) => none
  | (S.S_Selected) => none
fox_source "module VAT.Correction\n// One timely prior-period error, whole pounds. An officer supplies the facts.\nkey Filing\ntype Pounds = Int[0..6000000]\nsource Desk = Open(net: Pounds, box: Pounds, deliberate: Bool) | M1 | M2\nsink Action = AdjustReturn | NotifySeparately\n\nprocess Correction by Filing {\n  state Choice | NoticeOnly | Selected\n  start Desk.Open(net, box, deliberate) {\n    require net > 0 else -> reject Empty\n    when deliberate or net > 50000 or (net > 10000 and net * 100 > box) -> NoticeOnly\n    else -> Choice\n  }\n  in Choice { on Desk.M1 -> Selected emit Action.AdjustReturn }\n  in NoticeOnly { on Desk.M1 -> reject SeparateRequired }\n  in Choice | NoticeOnly { on Desk.M2 -> Selected emit Action.NotifySeparately }\n  otherwise reject Unavailable\n}\n\ncontracts complete otherwise reject Unavailable\ncontract EmptyCase {\n  in fresh on Desk.Open when event.net == 0 must reject Empty\n}\ncontract WithinLimit {\n  in fresh on Desk.Open when event.net > 0 and not event.deliberate and\n    (event.net <= 10000 or (event.net <= 50000 and event.net * 100 <= event.box))\n  must commit Choice requests exactly []\n}\ncontract OutsideLimit {\n  in fresh on Desk.Open when event.net > 0 and not\n    (not event.deliberate and\n      (event.net <= 10000 or (event.net <= 50000 and event.net * 100 <= event.box)))\n  must commit NoticeOnly requests exactly []\n}\ncontract ReturnAllowed {\n  in Choice on Desk.M1 must commit Selected requests exactly [Action.AdjustReturn]\n}\ncontract ReturnExcluded {\n  in NoticeOnly on Desk.M1 must reject SeparateRequired\n}\ncontract SeparateAllowed {\n  in Choice | NoticeOnly on Desk.M2 must commit Selected requests exactly [Action.NotifySeparately]\n}\n\nexample ExactlyOnePercent {\n  Desk.Open(net = 12000, box = 1200000, deliberate = false) -> Choice\n  Desk.M1 -> Selected emit Action.AdjustReturn\n  Desk.M2 -> reject Unavailable\n}\nexample VoluntaryNotice {\n  Desk.Open(net = 12000, box = 1200000, deliberate = false) -> Choice\n  Desk.M2 -> Selected emit Action.NotifySeparately\n}\nexample JustOver {\n  Desk.Open(net = 12000, box = 1199999, deliberate = false) -> NoticeOnly\n  Desk.M1 -> reject SeparateRequired\n  Desk.M2 -> Selected emit Action.NotifySeparately\n}\nexample Deliberate {\n  Desk.Open(net = 12000, box = 1200000, deliberate = true) -> NoticeOnly\n  Desk.M1 -> reject SeparateRequired\n  Desk.M2 -> Selected emit Action.NotifySeparately\n}\n" using "111100100001000001000000000000000100001000000010001000000000001111111"
def snapshotBytes : List (List (List Nat)) := [[[109, 111, 100, 117, 108, 101, 32, 86, 65, 84, 46, 67, 111, 114, 114, 101, 99, 116, 105, 111, 110], [47, 47, 32, 79, 110, 101, 32, 116, 105, 109, 101, 108, 121, 32, 112, 114, 105, 111, 114, 45, 112, 101, 114, 105, 111, 100, 32, 101, 114, 114, 111, 114, 44, 32, 119, 104, 111, 108, 101, 32, 112, 111, 117, 110, 100, 115, 46, 32, 65, 110, 32, 111, 102, 102, 105, 99, 101, 114, 32, 115, 117, 112, 112, 108, 105, 101, 115, 32, 116, 104, 101, 32, 102, 97, 99, 116, 115, 46], [107, 101, 121, 32, 70, 105, 108, 105, 110, 103], [116, 121, 112, 101, 32, 80, 111, 117, 110, 100, 115, 32, 61, 32, 73, 110, 116, 91, 48, 46, 46, 54, 48, 48, 48, 48, 48, 48, 93], [115, 111, 117, 114, 99, 101, 32, 68, 101, 115, 107, 32, 61, 32, 79, 112, 101, 110, 40, 110, 101, 116, 58, 32, 80, 111, 117, 110, 100, 115, 44, 32, 98, 111, 120, 58, 32, 80, 111, 117, 110, 100, 115, 44, 32, 100, 101, 108, 105, 98, 101, 114, 97, 116, 101, 58, 32, 66, 111, 111, 108, 41, 32, 124, 32, 77, 49, 32, 124, 32, 77, 50], [115, 105, 110, 107, 32, 65, 99, 116, 105, 111, 110, 32, 61, 32, 65, 100, 106, 117, 115, 116, 82, 101, 116, 117, 114, 110, 32, 124, 32, 78, 111, 116, 105, 102, 121, 83, 101, 112, 97, 114, 97, 116, 101, 108, 121], [], [112, 114, 111, 99, 101, 115, 115, 32, 67, 111, 114, 114, 101, 99, 116, 105, 111, 110, 32, 98, 121, 32, 70, 105, 108, 105, 110, 103, 32, 123], [32, 32, 115, 116, 97, 116, 101, 32, 67, 104, 111, 105, 99, 101, 32, 124, 32, 78, 111, 116, 105, 99, 101, 79, 110, 108, 121, 32, 124, 32, 83, 101, 108, 101, 99, 116, 101, 100], [32, 32, 115, 116, 97, 114, 116, 32, 68, 101, 115, 107, 46, 79, 112, 101, 110, 40, 110, 101, 116, 44, 32, 98, 111, 120, 44, 32, 100, 101, 108, 105, 98, 101, 114, 97, 116, 101, 41, 32, 123], [32, 32, 32, 32, 114, 101, 113, 117, 105, 114, 101, 32, 110, 101, 116, 32, 62, 32, 48, 32, 101, 108, 115, 101, 32, 45, 62, 32, 114, 101, 106, 101, 99, 116, 32, 69, 109, 112, 116, 121], [32, 32, 32, 32, 119, 104, 101, 110, 32, 100, 101, 108, 105, 98, 101, 114, 97, 116, 101, 32, 111, 114, 32, 110, 101, 116, 32, 62, 32, 53, 48, 48, 48, 48, 32, 111, 114, 32, 40, 110, 101, 116, 32, 62, 32, 49, 48, 48, 48, 48, 32, 97, 110, 100, 32, 110, 101, 116, 32, 42, 32, 49, 48, 48, 32, 62, 32, 98, 111, 120, 41, 32, 45, 62, 32, 78, 111, 116, 105, 99, 101, 79, 110, 108, 121], [32, 32, 32, 32, 101, 108, 115, 101, 32, 45, 62, 32, 67, 104, 111, 105, 99, 101], [32, 32, 125], [32, 32, 105, 110, 32, 67, 104, 111, 105, 99, 101, 32, 123, 32, 111, 110, 32, 68, 101, 115, 107, 46, 77, 49, 32, 45, 62, 32, 83, 101, 108, 101, 99, 116, 101, 100, 32, 101, 109, 105, 116, 32, 65, 99, 116, 105, 111, 110, 46, 65, 100, 106, 117, 115, 116, 82, 101, 116, 117, 114, 110, 32, 125], [32, 32, 105, 110, 32, 78, 111, 116, 105, 99, 101, 79, 110, 108, 121, 32, 123, 32, 111, 110, 32, 68, 101, 115, 107, 46, 77, 49, 32, 45, 62, 32, 114, 101, 106, 101, 99, 116, 32, 83, 101, 112, 97, 114, 97, 116, 101, 82, 101, 113, 117, 105, 114, 101, 100, 32, 125], [32, 32, 105, 110, 32, 67, 104, 111, 105, 99, 101, 32, 124, 32, 78, 111, 116, 105, 99, 101, 79, 110, 108, 121, 32, 123, 32, 111, 110, 32, 68, 101, 115, 107, 46, 77, 50, 32, 45, 62, 32, 83, 101, 108, 101, 99, 116, 101, 100, 32, 101, 109, 105, 116, 32, 65, 99, 116, 105, 111, 110, 46, 78, 111, 116, 105, 102, 121, 83, 101, 112, 97, 114, 97, 116, 101, 108, 121, 32, 125], [32, 32, 111, 116, 104, 101, 114, 119, 105, 115, 101, 32, 114, 101, 106, 101, 99, 116, 32, 85, 110, 97, 118, 97, 105, 108, 97, 98, 108, 101], [125], [], [99, 111, 110, 116, 114, 97, 99, 116, 115, 32, 99, 111, 109, 112, 108, 101, 116, 101, 32, 111, 116, 104, 101, 114, 119, 105, 115, 101, 32, 114, 101, 106, 101, 99, 116, 32, 85, 110, 97, 118, 97, 105, 108, 97, 98, 108, 101], [99, 111, 110, 116, 114, 97, 99, 116, 32, 69, 109, 112, 116, 121, 67, 97, 115, 101, 32, 123], [32, 32, 105, 110, 32, 102, 114, 101, 115, 104, 32, 111, 110, 32, 68, 101, 115, 107, 46, 79, 112, 101, 110, 32, 119, 104, 101, 110, 32, 101, 118, 101, 110, 116, 46, 110, 101, 116, 32, 61, 61, 32, 48, 32, 109, 117, 115, 116, 32, 114, 101, 106, 101, 99, 116, 32, 69, 109, 112, 116, 121], [125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 87, 105, 116, 104, 105, 110, 76, 105, 109, 105, 116, 32, 123], [32, 32, 105, 110, 32, 102, 114, 101, 115, 104, 32, 111, 110, 32, 68, 101, 115, 107, 46, 79, 112, 101, 110, 32, 119, 104, 101, 110, 32, 101, 118, 101, 110, 116, 46, 110, 101, 116, 32, 62, 32, 48, 32, 97, 110, 100, 32, 110, 111, 116, 32, 101, 118, 101, 110, 116, 46, 100, 101, 108, 105, 98, 101, 114, 97, 116, 101, 32, 97, 110, 100], [32, 32, 32, 32, 40, 101, 118, 101, 110, 116, 46, 110, 101, 116, 32, 60, 61, 32, 49, 48, 48, 48, 48, 32, 111, 114, 32, 40, 101, 118, 101, 110, 116, 46, 110, 101, 116, 32, 60, 61, 32, 53, 48, 48, 48, 48, 32, 97, 110, 100, 32, 101, 118, 101, 110, 116, 46, 110, 101, 116, 32, 42, 32, 49, 48, 48, 32, 60, 61, 32, 101, 118, 101, 110, 116, 46, 98, 111, 120, 41, 41], [32, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 67, 104, 111, 105, 99, 101, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 93], [125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 79, 117, 116, 115, 105, 100, 101, 76, 105, 109, 105, 116, 32, 123], [32, 32, 105, 110, 32, 102, 114, 101, 115, 104, 32, 111, 110, 32, 68, 101, 115, 107, 46, 79, 112, 101, 110, 32, 119, 104, 101, 110, 32, 101, 118, 101, 110, 116, 46, 110, 101, 116, 32, 62, 32, 48, 32, 97, 110, 100, 32, 110, 111, 116], [32, 32, 32, 32, 40, 110, 111, 116, 32, 101, 118, 101, 110, 116, 46, 100, 101, 108, 105, 98, 101, 114, 97, 116, 101, 32, 97, 110, 100], [32, 32, 32, 32, 32, 32, 40, 101, 118, 101, 110, 116, 46, 110, 101, 116, 32, 60, 61, 32, 49, 48, 48, 48, 48, 32, 111, 114, 32, 40, 101, 118, 101, 110, 116, 46, 110, 101, 116, 32, 60, 61, 32, 53, 48, 48, 48, 48, 32, 97, 110, 100, 32, 101, 118, 101, 110, 116, 46, 110, 101, 116, 32, 42, 32, 49, 48, 48, 32, 60, 61, 32, 101, 118, 101, 110, 116, 46, 98, 111, 120, 41, 41, 41], [32, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 78, 111, 116, 105, 99, 101, 79, 110, 108, 121, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 93], [125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 82, 101, 116, 117, 114, 110, 65, 108, 108, 111, 119, 101, 100, 32, 123], [32, 32, 105, 110, 32, 67, 104, 111, 105, 99, 101, 32, 111, 110, 32, 68, 101, 115, 107, 46, 77, 49, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 83, 101, 108, 101, 99, 116, 101, 100, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 65, 99, 116, 105, 111, 110, 46, 65, 100, 106, 117, 115, 116, 82, 101, 116, 117, 114, 110, 93], [125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 82, 101, 116, 117, 114, 110, 69, 120, 99, 108, 117, 100, 101, 100, 32, 123], [32, 32, 105, 110, 32, 78, 111, 116, 105, 99, 101, 79, 110, 108, 121, 32, 111, 110, 32, 68, 101, 115, 107, 46, 77, 49, 32, 109, 117, 115, 116, 32, 114, 101, 106, 101, 99, 116, 32, 83, 101, 112, 97, 114, 97, 116, 101, 82, 101, 113, 117, 105, 114, 101, 100], [125], [99, 111, 110, 116, 114, 97, 99, 116, 32, 83, 101, 112, 97, 114, 97, 116, 101, 65, 108, 108, 111, 119, 101, 100, 32, 123], [32, 32, 105, 110, 32, 67, 104, 111, 105, 99, 101, 32, 124, 32, 78, 111, 116, 105, 99, 101, 79, 110, 108, 121, 32, 111, 110, 32, 68, 101, 115, 107, 46, 77, 50, 32, 109, 117, 115, 116, 32, 99, 111, 109, 109, 105, 116, 32, 83, 101, 108, 101, 99, 116, 101, 100, 32, 114, 101, 113, 117, 101, 115, 116, 115, 32, 101, 120, 97, 99, 116, 108, 121, 32, 91, 65, 99, 116, 105, 111, 110, 46, 78, 111, 116, 105, 102, 121, 83, 101, 112, 97, 114, 97, 116, 101, 108, 121, 93], [125], [], [101, 120, 97, 109, 112, 108, 101, 32, 69, 120, 97, 99, 116, 108, 121, 79, 110, 101, 80, 101, 114, 99, 101, 110, 116, 32, 123], [32, 32, 68, 101, 115, 107, 46, 79, 112, 101, 110, 40, 110, 101, 116, 32, 61, 32, 49, 50, 48, 48, 48, 44, 32, 98, 111, 120, 32, 61, 32, 49, 50, 48, 48, 48, 48, 48, 44, 32, 100, 101, 108, 105, 98, 101, 114, 97, 116, 101, 32, 61, 32, 102, 97, 108, 115, 101, 41, 32, 45, 62, 32, 67, 104, 111, 105, 99, 101], [32, 32, 68, 101, 115, 107, 46, 77, 49, 32, 45, 62, 32, 83, 101, 108, 101, 99, 116, 101, 100, 32, 101, 109, 105, 116, 32, 65, 99, 116, 105, 111, 110, 46, 65, 100, 106, 117, 115, 116, 82, 101, 116, 117, 114, 110], [32, 32, 68, 101, 115, 107, 46, 77, 50, 32, 45, 62, 32, 114, 101, 106, 101, 99, 116, 32, 85, 110, 97, 118, 97, 105, 108, 97, 98, 108, 101], [125], [101, 120, 97, 109, 112, 108, 101, 32, 86, 111, 108, 117, 110, 116, 97, 114, 121, 78, 111, 116, 105, 99, 101, 32, 123], [32, 32, 68, 101, 115, 107, 46, 79, 112, 101, 110, 40, 110, 101, 116, 32, 61, 32, 49, 50, 48, 48, 48, 44, 32, 98, 111, 120, 32, 61, 32, 49, 50, 48, 48, 48, 48, 48, 44, 32, 100, 101, 108, 105, 98, 101, 114, 97, 116, 101, 32, 61, 32, 102, 97, 108, 115, 101, 41, 32, 45, 62, 32, 67, 104, 111, 105, 99, 101], [32, 32, 68, 101, 115, 107, 46, 77, 50, 32, 45, 62, 32, 83, 101, 108, 101, 99, 116, 101, 100, 32, 101, 109, 105, 116, 32, 65, 99, 116, 105, 111, 110, 46, 78, 111, 116, 105, 102, 121, 83, 101, 112, 97, 114, 97, 116, 101, 108, 121], [125], [101, 120, 97, 109, 112, 108, 101, 32, 74, 117, 115, 116, 79, 118, 101, 114, 32, 123], [32, 32, 68, 101, 115, 107, 46, 79, 112, 101, 110, 40, 110, 101, 116, 32, 61, 32, 49, 50, 48, 48, 48, 44, 32, 98, 111, 120, 32, 61, 32, 49, 49, 57, 57, 57, 57, 57, 44, 32, 100, 101, 108, 105, 98, 101, 114, 97, 116, 101, 32, 61, 32, 102, 97, 108, 115, 101, 41, 32, 45, 62, 32, 78, 111, 116, 105, 99, 101, 79, 110, 108, 121], [32, 32, 68, 101, 115, 107, 46, 77, 49, 32, 45, 62, 32, 114, 101, 106, 101, 99, 116, 32, 83, 101, 112, 97, 114, 97, 116, 101, 82, 101, 113, 117, 105, 114, 101, 100], [32, 32, 68, 101, 115, 107, 46, 77, 50, 32, 45, 62, 32, 83, 101, 108, 101, 99, 116, 101, 100, 32, 101, 109, 105, 116, 32, 65, 99, 116, 105, 111, 110, 46, 78, 111, 116, 105, 102, 121, 83, 101, 112, 97, 114, 97, 116, 101, 108, 121], [125], [101, 120, 97, 109, 112, 108, 101, 32, 68, 101, 108, 105, 98, 101, 114, 97, 116, 101, 32, 123], [32, 32, 68, 101, 115, 107, 46, 79, 112, 101, 110, 40, 110, 101, 116, 32, 61, 32, 49, 50, 48, 48, 48, 44, 32, 98, 111, 120, 32, 61, 32, 49, 50, 48, 48, 48, 48, 48, 44, 32, 100, 101, 108, 105, 98, 101, 114, 97, 116, 101, 32, 61, 32, 116, 114, 117, 101, 41, 32, 45, 62, 32, 78, 111, 116, 105, 99, 101, 79, 110, 108, 121], [32, 32, 68, 101, 115, 107, 46, 77, 49, 32, 45, 62, 32, 114, 101, 106, 101, 99, 116, 32, 83, 101, 112, 97, 114, 97, 116, 101, 82, 101, 113, 117, 105, 114, 101, 100], [32, 32, 68, 101, 115, 107, 46, 77, 50, 32, 45, 62, 32, 83, 101, 108, 101, 99, 116, 101, 100, 32, 101, 109, 105, 116, 32, 65, 99, 116, 105, 111, 110, 46, 78, 111, 116, 105, 102, 121, 83, 101, 112, 97, 114, 97, 116, 101, 108, 121], [125], []]]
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
-- inhabited Choice
theorem vc1 : Query.Valid ({ label := "inhabited Choice", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- inhabited NoticeOnly
theorem vc2 : Query.Valid ({ label := "inhabited NoticeOnly", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- inhabited Selected
theorem vc3 : Query.Valid ({ label := "inhabited Selected", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- fresh / Desk.Open guard gap
theorem vc4 : Query.Valid ({ label := "fresh / Desk.Open guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_net")) (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_box")) (Fox.Expr.op "<=" (Fox.Expr.var "event_box") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_deliberate")) (Fox.Expr.op "<=" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1))))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 0)) (Fox.Expr.truth true)) (Fox.Expr.op "or" (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 0)) (Fox.Expr.op "or" (Fox.Expr.op "or" (Fox.Expr.op "==" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1)) (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 50000))) (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 10000)) (Fox.Expr.op ">" (Fox.Expr.op "*" (Fox.Expr.var "event_net") (Fox.Expr.num 100)) (Fox.Expr.var "event_box"))))) (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 0)) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "or" (Fox.Expr.op "==" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1)) (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 50000))) (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 10000)) (Fox.Expr.op ">" (Fox.Expr.op "*" (Fox.Expr.var "event_net") (Fox.Expr.num 100)) (Fox.Expr.var "event_box")))) (Fox.Expr.truth true))))) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Open contract gap
theorem vc5 : Query.Valid ({ label := "fresh / Desk.Open contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_net")) (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_box")) (Fox.Expr.op "<=" (Fox.Expr.var "event_box") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_deliberate")) (Fox.Expr.op "<=" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1))))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "==" (Fox.Expr.var "event_net") (Fox.Expr.num 0)) (Fox.Expr.op "or" (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 0)) (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1)) (Fox.Expr.truth true))) (Fox.Expr.op "or" (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 10000)) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 50000)) (Fox.Expr.op "<=" (Fox.Expr.op "*" (Fox.Expr.var "event_net") (Fox.Expr.num 100)) (Fox.Expr.var "event_box"))))) (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 0)) (Fox.Expr.op "not" (Fox.Expr.op "and" (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1)) (Fox.Expr.truth true)) (Fox.Expr.op "or" (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 10000)) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 50000)) (Fox.Expr.op "<=" (Fox.Expr.op "*" (Fox.Expr.var "event_net") (Fox.Expr.num 100)) (Fox.Expr.var "event_box"))))) (Fox.Expr.truth true))))) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Open line 11 feasible branch
theorem vc6 : Query.Valid ({ label := "fresh / Desk.Open line 11 feasible branch", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_net")) (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_box")) (Fox.Expr.op "<=" (Fox.Expr.var "event_box") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_deliberate")) (Fox.Expr.op "<=" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1))))) (Fox.Expr.op "not" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 0)) (Fox.Expr.truth true)), witness := true } : Query) := by
  exact Exists.intro ([("event_net", 0), ("event_box", 0), ("event_deliberate", 0)] : Assignment) (by rfl)
-- fresh / Desk.Open line 11 guard overlap
theorem vc7 : Query.Valid ({ label := "fresh / Desk.Open line 11 guard overlap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_net")) (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_box")) (Fox.Expr.op "<=" (Fox.Expr.var "event_box") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_deliberate")) (Fox.Expr.op "<=" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1))))) (Fox.Expr.op "and" (Fox.Expr.op "not" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 0)) (Fox.Expr.truth true)) (Fox.Expr.op "or" (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 0)) (Fox.Expr.op "or" (Fox.Expr.op "or" (Fox.Expr.op "==" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1)) (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 50000))) (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 10000)) (Fox.Expr.op ">" (Fox.Expr.op "*" (Fox.Expr.var "event_net") (Fox.Expr.num 100)) (Fox.Expr.var "event_box"))))) (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 0)) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "or" (Fox.Expr.op "==" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1)) (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 50000))) (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 10000)) (Fox.Expr.op ">" (Fox.Expr.op "*" (Fox.Expr.var "event_net") (Fox.Expr.num 100)) (Fox.Expr.var "event_box")))) (Fox.Expr.truth true))))), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Open line 11 contract EmptyCase
theorem vc8 : Query.Valid ({ label := "fresh / Desk.Open line 11 contract EmptyCase", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_net")) (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_box")) (Fox.Expr.op "<=" (Fox.Expr.var "event_box") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_deliberate")) (Fox.Expr.op "<=" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1))))) (Fox.Expr.op "and" (Fox.Expr.op "not" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 0)) (Fox.Expr.truth true)) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.var "event_net") (Fox.Expr.num 0)) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true))), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Open line 11 contract WithinLimit
theorem vc9 : Query.Valid ({ label := "fresh / Desk.Open line 11 contract WithinLimit", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_net")) (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_box")) (Fox.Expr.op "<=" (Fox.Expr.var "event_box") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_deliberate")) (Fox.Expr.op "<=" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1))))) (Fox.Expr.op "and" (Fox.Expr.op "not" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 0)) (Fox.Expr.truth true)) (Fox.Expr.op "not" (Fox.Expr.op "not" (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 0)) (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1)) (Fox.Expr.truth true))) (Fox.Expr.op "or" (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 10000)) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 50000)) (Fox.Expr.op "<=" (Fox.Expr.op "*" (Fox.Expr.var "event_net") (Fox.Expr.num 100)) (Fox.Expr.var "event_box"))))) (Fox.Expr.truth true)) (Fox.Expr.truth true))), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Open line 11 contract OutsideLimit
theorem vc10 : Query.Valid ({ label := "fresh / Desk.Open line 11 contract OutsideLimit", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_net")) (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_box")) (Fox.Expr.op "<=" (Fox.Expr.var "event_box") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_deliberate")) (Fox.Expr.op "<=" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1))))) (Fox.Expr.op "and" (Fox.Expr.op "not" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 0)) (Fox.Expr.truth true)) (Fox.Expr.op "not" (Fox.Expr.op "not" (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 0)) (Fox.Expr.op "not" (Fox.Expr.op "and" (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1)) (Fox.Expr.truth true)) (Fox.Expr.op "or" (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 10000)) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 50000)) (Fox.Expr.op "<=" (Fox.Expr.op "*" (Fox.Expr.var "event_net") (Fox.Expr.num 100)) (Fox.Expr.var "event_box"))))) (Fox.Expr.truth true))) (Fox.Expr.truth true)) (Fox.Expr.truth true))), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Open line 12 feasible branch
theorem vc11 : Query.Valid ({ label := "fresh / Desk.Open line 12 feasible branch", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_net")) (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_box")) (Fox.Expr.op "<=" (Fox.Expr.var "event_box") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_deliberate")) (Fox.Expr.op "<=" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1))))) (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 0)) (Fox.Expr.op "or" (Fox.Expr.op "or" (Fox.Expr.op "==" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1)) (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 50000))) (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 10000)) (Fox.Expr.op ">" (Fox.Expr.op "*" (Fox.Expr.var "event_net") (Fox.Expr.num 100)) (Fox.Expr.var "event_box"))))), witness := true } : Query) := by
  exact Exists.intro ([("event_net", 50001), ("event_box", 0), ("event_deliberate", 0)] : Assignment) (by rfl)
-- fresh / Desk.Open line 12 guard overlap
theorem vc12 : Query.Valid ({ label := "fresh / Desk.Open line 12 guard overlap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_net")) (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_box")) (Fox.Expr.op "<=" (Fox.Expr.var "event_box") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_deliberate")) (Fox.Expr.op "<=" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1))))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 0)) (Fox.Expr.op "or" (Fox.Expr.op "or" (Fox.Expr.op "==" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1)) (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 50000))) (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 10000)) (Fox.Expr.op ">" (Fox.Expr.op "*" (Fox.Expr.var "event_net") (Fox.Expr.num 100)) (Fox.Expr.var "event_box"))))) (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 0)) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "or" (Fox.Expr.op "==" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1)) (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 50000))) (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 10000)) (Fox.Expr.op ">" (Fox.Expr.op "*" (Fox.Expr.var "event_net") (Fox.Expr.num 100)) (Fox.Expr.var "event_box")))) (Fox.Expr.truth true)))), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Open line 12 output range
theorem vc13 : Query.Valid ({ label := "fresh / Desk.Open line 12 output range", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_net")) (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_box")) (Fox.Expr.op "<=" (Fox.Expr.var "event_box") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_deliberate")) (Fox.Expr.op "<=" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1))))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 0)) (Fox.Expr.op "or" (Fox.Expr.op "or" (Fox.Expr.op "==" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1)) (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 50000))) (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 10000)) (Fox.Expr.op ">" (Fox.Expr.op "*" (Fox.Expr.var "event_net") (Fox.Expr.num 100)) (Fox.Expr.var "event_box"))))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true))), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Open line 12 contract EmptyCase
theorem vc14 : Query.Valid ({ label := "fresh / Desk.Open line 12 contract EmptyCase", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_net")) (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_box")) (Fox.Expr.op "<=" (Fox.Expr.var "event_box") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_deliberate")) (Fox.Expr.op "<=" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1))))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 0)) (Fox.Expr.op "or" (Fox.Expr.op "or" (Fox.Expr.op "==" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1)) (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 50000))) (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 10000)) (Fox.Expr.op ">" (Fox.Expr.op "*" (Fox.Expr.var "event_net") (Fox.Expr.num 100)) (Fox.Expr.var "event_box"))))) (Fox.Expr.op "not" (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.var "event_net") (Fox.Expr.num 0)) (Fox.Expr.truth true)) (Fox.Expr.truth true))), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Open line 12 contract WithinLimit
theorem vc15 : Query.Valid ({ label := "fresh / Desk.Open line 12 contract WithinLimit", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_net")) (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_box")) (Fox.Expr.op "<=" (Fox.Expr.var "event_box") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_deliberate")) (Fox.Expr.op "<=" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1))))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 0)) (Fox.Expr.op "or" (Fox.Expr.op "or" (Fox.Expr.op "==" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1)) (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 50000))) (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 10000)) (Fox.Expr.op ">" (Fox.Expr.op "*" (Fox.Expr.var "event_net") (Fox.Expr.num 100)) (Fox.Expr.var "event_box"))))) (Fox.Expr.op "not" (Fox.Expr.op "not" (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 0)) (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1)) (Fox.Expr.truth true))) (Fox.Expr.op "or" (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 10000)) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 50000)) (Fox.Expr.op "<=" (Fox.Expr.op "*" (Fox.Expr.var "event_net") (Fox.Expr.num 100)) (Fox.Expr.var "event_box"))))) (Fox.Expr.truth true)) (Fox.Expr.truth true))), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Open line 12 contract OutsideLimit
theorem vc16 : Query.Valid ({ label := "fresh / Desk.Open line 12 contract OutsideLimit", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_net")) (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_box")) (Fox.Expr.op "<=" (Fox.Expr.var "event_box") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_deliberate")) (Fox.Expr.op "<=" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1))))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 0)) (Fox.Expr.op "or" (Fox.Expr.op "or" (Fox.Expr.op "==" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1)) (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 50000))) (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 10000)) (Fox.Expr.op ">" (Fox.Expr.op "*" (Fox.Expr.var "event_net") (Fox.Expr.num 100)) (Fox.Expr.var "event_box"))))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 0)) (Fox.Expr.op "not" (Fox.Expr.op "and" (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1)) (Fox.Expr.truth true)) (Fox.Expr.op "or" (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 10000)) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 50000)) (Fox.Expr.op "<=" (Fox.Expr.op "*" (Fox.Expr.var "event_net") (Fox.Expr.num 100)) (Fox.Expr.var "event_box"))))) (Fox.Expr.truth true))) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true))), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Open line 13 feasible branch
theorem vc17 : Query.Valid ({ label := "fresh / Desk.Open line 13 feasible branch", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_net")) (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_box")) (Fox.Expr.op "<=" (Fox.Expr.var "event_box") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_deliberate")) (Fox.Expr.op "<=" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1))))) (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 0)) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "or" (Fox.Expr.op "==" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1)) (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 50000))) (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 10000)) (Fox.Expr.op ">" (Fox.Expr.op "*" (Fox.Expr.var "event_net") (Fox.Expr.num 100)) (Fox.Expr.var "event_box")))) (Fox.Expr.truth true))), witness := true } : Query) := by
  exact Exists.intro ([("event_net", 1), ("event_box", 0), ("event_deliberate", 0)] : Assignment) (by rfl)
-- fresh / Desk.Open line 13 output range
theorem vc18 : Query.Valid ({ label := "fresh / Desk.Open line 13 output range", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_net")) (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_box")) (Fox.Expr.op "<=" (Fox.Expr.var "event_box") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_deliberate")) (Fox.Expr.op "<=" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1))))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 0)) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "or" (Fox.Expr.op "==" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1)) (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 50000))) (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 10000)) (Fox.Expr.op ">" (Fox.Expr.op "*" (Fox.Expr.var "event_net") (Fox.Expr.num 100)) (Fox.Expr.var "event_box")))) (Fox.Expr.truth true))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true))), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Open line 13 contract EmptyCase
theorem vc19 : Query.Valid ({ label := "fresh / Desk.Open line 13 contract EmptyCase", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_net")) (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_box")) (Fox.Expr.op "<=" (Fox.Expr.var "event_box") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_deliberate")) (Fox.Expr.op "<=" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1))))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 0)) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "or" (Fox.Expr.op "==" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1)) (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 50000))) (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 10000)) (Fox.Expr.op ">" (Fox.Expr.op "*" (Fox.Expr.var "event_net") (Fox.Expr.num 100)) (Fox.Expr.var "event_box")))) (Fox.Expr.truth true))) (Fox.Expr.op "not" (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.var "event_net") (Fox.Expr.num 0)) (Fox.Expr.truth true)) (Fox.Expr.truth true))), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Open line 13 contract WithinLimit
theorem vc20 : Query.Valid ({ label := "fresh / Desk.Open line 13 contract WithinLimit", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_net")) (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_box")) (Fox.Expr.op "<=" (Fox.Expr.var "event_box") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_deliberate")) (Fox.Expr.op "<=" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1))))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 0)) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "or" (Fox.Expr.op "==" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1)) (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 50000))) (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 10000)) (Fox.Expr.op ">" (Fox.Expr.op "*" (Fox.Expr.var "event_net") (Fox.Expr.num 100)) (Fox.Expr.var "event_box")))) (Fox.Expr.truth true))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 0)) (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1)) (Fox.Expr.truth true))) (Fox.Expr.op "or" (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 10000)) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 50000)) (Fox.Expr.op "<=" (Fox.Expr.op "*" (Fox.Expr.var "event_net") (Fox.Expr.num 100)) (Fox.Expr.var "event_box"))))) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true))), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.Open line 13 contract OutsideLimit
theorem vc21 : Query.Valid ({ label := "fresh / Desk.Open line 13 contract OutsideLimit", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_net")) (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_box")) (Fox.Expr.op "<=" (Fox.Expr.var "event_box") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_deliberate")) (Fox.Expr.op "<=" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1))))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 0)) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "or" (Fox.Expr.op "==" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1)) (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 50000))) (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 10000)) (Fox.Expr.op ">" (Fox.Expr.op "*" (Fox.Expr.var "event_net") (Fox.Expr.num 100)) (Fox.Expr.var "event_box")))) (Fox.Expr.truth true))) (Fox.Expr.op "not" (Fox.Expr.op "not" (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 0)) (Fox.Expr.op "not" (Fox.Expr.op "and" (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1)) (Fox.Expr.truth true)) (Fox.Expr.op "or" (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 10000)) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 50000)) (Fox.Expr.op "<=" (Fox.Expr.op "*" (Fox.Expr.var "event_net") (Fox.Expr.num 100)) (Fox.Expr.var "event_box"))))) (Fox.Expr.truth true))) (Fox.Expr.truth true)) (Fox.Expr.truth true))), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.M1 guard gap
theorem vc22 : Query.Valid ({ label := "fresh / Desk.M1 guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.M1 contract gap
theorem vc23 : Query.Valid ({ label := "fresh / Desk.M1 contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.M1 line 8 contract fallback
theorem vc24 : Query.Valid ({ label := "fresh / Desk.M1 line 8 contract fallback", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.M2 guard gap
theorem vc25 : Query.Valid ({ label := "fresh / Desk.M2 guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.M2 contract gap
theorem vc26 : Query.Valid ({ label := "fresh / Desk.M2 contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- fresh / Desk.M2 line 8 contract fallback
theorem vc27 : Query.Valid ({ label := "fresh / Desk.M2 line 8 contract fallback", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Choice / Desk.Open guard gap
theorem vc28 : Query.Valid ({ label := "Choice / Desk.Open guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_net")) (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_box")) (Fox.Expr.op "<=" (Fox.Expr.var "event_box") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_deliberate")) (Fox.Expr.op "<=" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1))))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Choice / Desk.Open contract gap
theorem vc29 : Query.Valid ({ label := "Choice / Desk.Open contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_net")) (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_box")) (Fox.Expr.op "<=" (Fox.Expr.var "event_box") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_deliberate")) (Fox.Expr.op "<=" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1))))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Choice / Desk.Open line 8 contract fallback
theorem vc30 : Query.Valid ({ label := "Choice / Desk.Open line 8 contract fallback", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_net")) (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_box")) (Fox.Expr.op "<=" (Fox.Expr.var "event_box") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_deliberate")) (Fox.Expr.op "<=" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1))))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Choice / Desk.M1 guard gap
theorem vc31 : Query.Valid ({ label := "Choice / Desk.M1 guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Choice / Desk.M1 contract gap
theorem vc32 : Query.Valid ({ label := "Choice / Desk.M1 contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Choice / Desk.M1 line 15 feasible branch
theorem vc33 : Query.Valid ({ label := "Choice / Desk.M1 line 15 feasible branch", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- Choice / Desk.M1 line 15 output range
theorem vc34 : Query.Valid ({ label := "Choice / Desk.M1 line 15 output range", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Choice / Desk.M1 line 15 contract ReturnAllowed
theorem vc35 : Query.Valid ({ label := "Choice / Desk.M1 line 15 contract ReturnAllowed", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Choice / Desk.M2 guard gap
theorem vc36 : Query.Valid ({ label := "Choice / Desk.M2 guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Choice / Desk.M2 contract gap
theorem vc37 : Query.Valid ({ label := "Choice / Desk.M2 contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Choice / Desk.M2 line 17 feasible branch
theorem vc38 : Query.Valid ({ label := "Choice / Desk.M2 line 17 feasible branch", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- Choice / Desk.M2 line 17 output range
theorem vc39 : Query.Valid ({ label := "Choice / Desk.M2 line 17 output range", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Choice / Desk.M2 line 17 contract SeparateAllowed
theorem vc40 : Query.Valid ({ label := "Choice / Desk.M2 line 17 contract SeparateAllowed", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- NoticeOnly / Desk.Open guard gap
theorem vc41 : Query.Valid ({ label := "NoticeOnly / Desk.Open guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_net")) (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_box")) (Fox.Expr.op "<=" (Fox.Expr.var "event_box") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_deliberate")) (Fox.Expr.op "<=" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1))))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- NoticeOnly / Desk.Open contract gap
theorem vc42 : Query.Valid ({ label := "NoticeOnly / Desk.Open contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_net")) (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_box")) (Fox.Expr.op "<=" (Fox.Expr.var "event_box") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_deliberate")) (Fox.Expr.op "<=" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1))))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- NoticeOnly / Desk.Open line 8 contract fallback
theorem vc43 : Query.Valid ({ label := "NoticeOnly / Desk.Open line 8 contract fallback", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_net")) (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_box")) (Fox.Expr.op "<=" (Fox.Expr.var "event_box") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_deliberate")) (Fox.Expr.op "<=" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1))))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- NoticeOnly / Desk.M1 guard gap
theorem vc44 : Query.Valid ({ label := "NoticeOnly / Desk.M1 guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- NoticeOnly / Desk.M1 contract gap
theorem vc45 : Query.Valid ({ label := "NoticeOnly / Desk.M1 contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- NoticeOnly / Desk.M1 line 16 feasible branch
theorem vc46 : Query.Valid ({ label := "NoticeOnly / Desk.M1 line 16 feasible branch", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- NoticeOnly / Desk.M1 line 16 contract ReturnExcluded
theorem vc47 : Query.Valid ({ label := "NoticeOnly / Desk.M1 line 16 contract ReturnExcluded", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- NoticeOnly / Desk.M2 guard gap
theorem vc48 : Query.Valid ({ label := "NoticeOnly / Desk.M2 guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- NoticeOnly / Desk.M2 contract gap
theorem vc49 : Query.Valid ({ label := "NoticeOnly / Desk.M2 contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- NoticeOnly / Desk.M2 line 17 feasible branch
theorem vc50 : Query.Valid ({ label := "NoticeOnly / Desk.M2 line 17 feasible branch", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- NoticeOnly / Desk.M2 line 17 output range
theorem vc51 : Query.Valid ({ label := "NoticeOnly / Desk.M2 line 17 output range", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- NoticeOnly / Desk.M2 line 17 contract SeparateAllowed
theorem vc52 : Query.Valid ({ label := "NoticeOnly / Desk.M2 line 17 contract SeparateAllowed", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Selected / Desk.Open guard gap
theorem vc53 : Query.Valid ({ label := "Selected / Desk.Open guard gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_net")) (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_box")) (Fox.Expr.op "<=" (Fox.Expr.var "event_box") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_deliberate")) (Fox.Expr.op "<=" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1))))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Selected / Desk.Open contract gap
theorem vc54 : Query.Valid ({ label := "Selected / Desk.Open contract gap", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_net")) (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_box")) (Fox.Expr.op "<=" (Fox.Expr.var "event_box") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_deliberate")) (Fox.Expr.op "<=" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1))))) (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Selected / Desk.Open line 8 contract fallback
theorem vc55 : Query.Valid ({ label := "Selected / Desk.Open line 8 contract fallback", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_net")) (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_box")) (Fox.Expr.op "<=" (Fox.Expr.var "event_box") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_deliberate")) (Fox.Expr.op "<=" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1))))) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true)), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Selected / Desk.M1 guard gap
theorem vc56 : Query.Valid ({ label := "Selected / Desk.M1 guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Selected / Desk.M1 contract gap
theorem vc57 : Query.Valid ({ label := "Selected / Desk.M1 contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Selected / Desk.M1 line 8 contract fallback
theorem vc58 : Query.Valid ({ label := "Selected / Desk.M1 line 8 contract fallback", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Selected / Desk.M2 guard gap
theorem vc59 : Query.Valid ({ label := "Selected / Desk.M2 guard gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Selected / Desk.M2 contract gap
theorem vc60 : Query.Valid ({ label := "Selected / Desk.M2 contract gap", formula := Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- Selected / Desk.M2 line 8 contract fallback
theorem vc61 : Query.Valid ({ label := "Selected / Desk.M2 line 8 contract fallback", formula := Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "not" (Fox.Expr.truth true) (Fox.Expr.truth true)) (Fox.Expr.truth true)) (Fox.Expr.truth true), witness := false } : Query) := by
  intro ρ
  simp [Expr.Holds, Expr.val, round_down, round_up, round_half_up] <;> omega
-- opening commit
theorem vc62 : Query.Valid ({ label := "opening commit", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_net")) (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_box")) (Fox.Expr.op "<=" (Fox.Expr.var "event_box") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_deliberate")) (Fox.Expr.op "<=" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1))))) (Fox.Expr.op "or" (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 0)) (Fox.Expr.op "or" (Fox.Expr.op "or" (Fox.Expr.op "==" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1)) (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 50000))) (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 10000)) (Fox.Expr.op ">" (Fox.Expr.op "*" (Fox.Expr.var "event_net") (Fox.Expr.num 100)) (Fox.Expr.var "event_box"))))) (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 0)) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "or" (Fox.Expr.op "==" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1)) (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 50000))) (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 10000)) (Fox.Expr.op ">" (Fox.Expr.op "*" (Fox.Expr.var "event_net") (Fox.Expr.num 100)) (Fox.Expr.var "event_box")))) (Fox.Expr.truth true)))), witness := true } : Query) := by
  exact Exists.intro ([("event_net", 50001), ("event_box", 0), ("event_deliberate", 0)] : Assignment) (by rfl)
-- applicable EmptyCase
theorem vc63 : Query.Valid ({ label := "applicable EmptyCase", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_net")) (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_box")) (Fox.Expr.op "<=" (Fox.Expr.var "event_box") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_deliberate")) (Fox.Expr.op "<=" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1))))) (Fox.Expr.op "==" (Fox.Expr.var "event_net") (Fox.Expr.num 0)), witness := true } : Query) := by
  exact Exists.intro ([("event_net", 0), ("event_box", 0), ("event_deliberate", 0)] : Assignment) (by rfl)
-- applicable WithinLimit
theorem vc64 : Query.Valid ({ label := "applicable WithinLimit", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_net")) (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_box")) (Fox.Expr.op "<=" (Fox.Expr.var "event_box") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_deliberate")) (Fox.Expr.op "<=" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1))))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 0)) (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1)) (Fox.Expr.truth true))) (Fox.Expr.op "or" (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 10000)) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 50000)) (Fox.Expr.op "<=" (Fox.Expr.op "*" (Fox.Expr.var "event_net") (Fox.Expr.num 100)) (Fox.Expr.var "event_box"))))), witness := true } : Query) := by
  exact Exists.intro ([("event_net", 1), ("event_box", 0), ("event_deliberate", 0)] : Assignment) (by rfl)
-- applicable OutsideLimit
theorem vc65 : Query.Valid ({ label := "applicable OutsideLimit", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_net")) (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_box")) (Fox.Expr.op "<=" (Fox.Expr.var "event_box") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "event_deliberate")) (Fox.Expr.op "<=" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1))))) (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "event_net") (Fox.Expr.num 0)) (Fox.Expr.op "not" (Fox.Expr.op "and" (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.var "event_deliberate") (Fox.Expr.num 1)) (Fox.Expr.truth true)) (Fox.Expr.op "or" (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 10000)) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.var "event_net") (Fox.Expr.num 50000)) (Fox.Expr.op "<=" (Fox.Expr.op "*" (Fox.Expr.var "event_net") (Fox.Expr.num 100)) (Fox.Expr.var "event_box"))))) (Fox.Expr.truth true))), witness := true } : Query) := by
  exact Exists.intro ([("event_net", 10001), ("event_box", 1000100), ("event_deliberate", 1)] : Assignment) (by rfl)
-- applicable ReturnAllowed
theorem vc66 : Query.Valid ({ label := "applicable ReturnAllowed", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- applicable SeparateAllowed
theorem vc67 : Query.Valid ({ label := "applicable SeparateAllowed", formula := Fox.Expr.op "or" (Fox.Expr.truth true) (Fox.Expr.truth true), witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)
-- applicable ReturnExcluded
theorem vc68 : Query.Valid ({ label := "applicable ReturnExcluded", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)

theorem sourceAccepted : Fox.Parser.acceptsFiles inputLines parsed = true := by
  rw [Fox.Parser.acceptsFiles, exactInput]
  decide +kernel
theorem sourceDerived : Fox.Parser.DerivedFiles inputLines parsed :=
  Fox.Parser.derives_files sourceAccepted

theorem bound : (Source.bindTrees parsed).toOption =
    some (Source.core typedProgram,historyPolicy,localExtra) := by decide +kernel

theorem listed : AllSatisfied expected :=
  AllSatisfied.cons vc0 (AllSatisfied.cons vc1 (AllSatisfied.cons vc2 (AllSatisfied.cons vc3 (AllSatisfied.cons vc4 (AllSatisfied.cons vc5 (AllSatisfied.cons vc6 (AllSatisfied.cons vc7 (AllSatisfied.cons vc8 (AllSatisfied.cons vc9 (AllSatisfied.cons vc10 (AllSatisfied.cons vc11 (AllSatisfied.cons vc12 (AllSatisfied.cons vc13 (AllSatisfied.cons vc14 (AllSatisfied.cons vc15 (AllSatisfied.cons vc16 (AllSatisfied.cons vc17 (AllSatisfied.cons vc18 (AllSatisfied.cons vc19 (AllSatisfied.cons vc20 (AllSatisfied.cons vc21 (AllSatisfied.cons vc22 (AllSatisfied.cons vc23 (AllSatisfied.cons vc24 (AllSatisfied.cons vc25 (AllSatisfied.cons vc26 (AllSatisfied.cons vc27 (AllSatisfied.cons vc28 (AllSatisfied.cons vc29 (AllSatisfied.cons vc30 (AllSatisfied.cons vc31 (AllSatisfied.cons vc32 (AllSatisfied.cons vc33 (AllSatisfied.cons vc34 (AllSatisfied.cons vc35 (AllSatisfied.cons vc36 (AllSatisfied.cons vc37 (AllSatisfied.cons vc38 (AllSatisfied.cons vc39 (AllSatisfied.cons vc40 (AllSatisfied.cons vc41 (AllSatisfied.cons vc42 (AllSatisfied.cons vc43 (AllSatisfied.cons vc44 (AllSatisfied.cons vc45 (AllSatisfied.cons vc46 (AllSatisfied.cons vc47 (AllSatisfied.cons vc48 (AllSatisfied.cons vc49 (AllSatisfied.cons vc50 (AllSatisfied.cons vc51 (AllSatisfied.cons vc52 (AllSatisfied.cons vc53 (AllSatisfied.cons vc54 (AllSatisfied.cons vc55 (AllSatisfied.cons vc56 (AllSatisfied.cons vc57 (AllSatisfied.cons vc58 (AllSatisfied.cons vc59 (AllSatisfied.cons vc60 (AllSatisfied.cons vc61 (AllSatisfied.cons vc62 (AllSatisfied.cons vc63 (AllSatisfied.cons vc64 (AllSatisfied.cons vc65 (AllSatisfied.cons vc66 (AllSatisfied.cons vc67 (AllSatisfied.cons vc68 (AllSatisfied.nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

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
-- contract EmptyCase
theorem vc69 : Query.Valid ({ label := "contract EmptyCase", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "v_net")) (Fox.Expr.op "<=" (Fox.Expr.var "v_net") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "v_box")) (Fox.Expr.op "<=" (Fox.Expr.var "v_box") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "v_deliberate")) (Fox.Expr.op "<=" (Fox.Expr.var "v_deliberate") (Fox.Expr.num 1))))) (Fox.Expr.op "==" (Fox.Expr.var "v_net") (Fox.Expr.num 0)), witness := true } : Query) := by
  exact Exists.intro ([("v_net", 0), ("v_box", 0), ("v_deliberate", 0)] : Assignment) (by rfl)
-- contract WithinLimit
theorem vc70 : Query.Valid ({ label := "contract WithinLimit", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "v_net")) (Fox.Expr.op "<=" (Fox.Expr.var "v_net") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "v_box")) (Fox.Expr.op "<=" (Fox.Expr.var "v_box") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "v_deliberate")) (Fox.Expr.op "<=" (Fox.Expr.var "v_deliberate") (Fox.Expr.num 1))))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "v_net") (Fox.Expr.num 0)) (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.var "v_deliberate") (Fox.Expr.num 1)) (Fox.Expr.truth true))) (Fox.Expr.op "or" (Fox.Expr.op "<=" (Fox.Expr.var "v_net") (Fox.Expr.num 10000)) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.var "v_net") (Fox.Expr.num 50000)) (Fox.Expr.op "<=" (Fox.Expr.op "*" (Fox.Expr.var "v_net") (Fox.Expr.num 100)) (Fox.Expr.var "v_box"))))), witness := true } : Query) := by
  exact Exists.intro ([("v_net", 1), ("v_box", 0), ("v_deliberate", 0)] : Assignment) (by rfl)
-- contract OutsideLimit
theorem vc71 : Query.Valid ({ label := "contract OutsideLimit", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "v_net")) (Fox.Expr.op "<=" (Fox.Expr.var "v_net") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "v_box")) (Fox.Expr.op "<=" (Fox.Expr.var "v_box") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "v_deliberate")) (Fox.Expr.op "<=" (Fox.Expr.var "v_deliberate") (Fox.Expr.num 1))))) (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "v_net") (Fox.Expr.num 0)) (Fox.Expr.op "not" (Fox.Expr.op "and" (Fox.Expr.op "not" (Fox.Expr.op "==" (Fox.Expr.var "v_deliberate") (Fox.Expr.num 1)) (Fox.Expr.truth true)) (Fox.Expr.op "or" (Fox.Expr.op "<=" (Fox.Expr.var "v_net") (Fox.Expr.num 10000)) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.var "v_net") (Fox.Expr.num 50000)) (Fox.Expr.op "<=" (Fox.Expr.op "*" (Fox.Expr.var "v_net") (Fox.Expr.num 100)) (Fox.Expr.var "v_box"))))) (Fox.Expr.truth true))), witness := true } : Query) := by
  exact Exists.intro ([("v_net", 10001), ("v_box", 1000100), ("v_deliberate", 1)] : Assignment) (by rfl)
-- branch 1 of fresh / Desk.Open (line 11)
theorem vc72 : Query.Valid ({ label := "branch 1 of fresh / Desk.Open (line 11)", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "v_net")) (Fox.Expr.op "<=" (Fox.Expr.var "v_net") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "v_box")) (Fox.Expr.op "<=" (Fox.Expr.var "v_box") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "v_deliberate")) (Fox.Expr.op "<=" (Fox.Expr.var "v_deliberate") (Fox.Expr.num 1))))) (Fox.Expr.op "not" (Fox.Expr.op ">" (Fox.Expr.var "v_net") (Fox.Expr.num 0)) (Fox.Expr.truth true)), witness := true } : Query) := by
  exact Exists.intro ([("v_net", 0), ("v_box", 0), ("v_deliberate", 0)] : Assignment) (by rfl)
-- branch 2 of fresh / Desk.Open (line 12)
theorem vc73 : Query.Valid ({ label := "branch 2 of fresh / Desk.Open (line 12)", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "v_net")) (Fox.Expr.op "<=" (Fox.Expr.var "v_net") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "v_box")) (Fox.Expr.op "<=" (Fox.Expr.var "v_box") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "v_deliberate")) (Fox.Expr.op "<=" (Fox.Expr.var "v_deliberate") (Fox.Expr.num 1))))) (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "v_net") (Fox.Expr.num 0)) (Fox.Expr.op "or" (Fox.Expr.op "or" (Fox.Expr.op "==" (Fox.Expr.var "v_deliberate") (Fox.Expr.num 1)) (Fox.Expr.op ">" (Fox.Expr.var "v_net") (Fox.Expr.num 50000))) (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "v_net") (Fox.Expr.num 10000)) (Fox.Expr.op ">" (Fox.Expr.op "*" (Fox.Expr.var "v_net") (Fox.Expr.num 100)) (Fox.Expr.var "v_box"))))), witness := true } : Query) := by
  exact Exists.intro ([("v_net", 50001), ("v_box", 0), ("v_deliberate", 0)] : Assignment) (by rfl)
-- branch 3 of fresh / Desk.Open (line 13)
theorem vc74 : Query.Valid ({ label := "branch 3 of fresh / Desk.Open (line 13)", formula := Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "v_net")) (Fox.Expr.op "<=" (Fox.Expr.var "v_net") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "v_box")) (Fox.Expr.op "<=" (Fox.Expr.var "v_box") (Fox.Expr.num 6000000))) (Fox.Expr.op "and" (Fox.Expr.op "<=" (Fox.Expr.num 0) (Fox.Expr.var "v_deliberate")) (Fox.Expr.op "<=" (Fox.Expr.var "v_deliberate") (Fox.Expr.num 1))))) (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "v_net") (Fox.Expr.num 0)) (Fox.Expr.op "not" (Fox.Expr.op "or" (Fox.Expr.op "or" (Fox.Expr.op "==" (Fox.Expr.var "v_deliberate") (Fox.Expr.num 1)) (Fox.Expr.op ">" (Fox.Expr.var "v_net") (Fox.Expr.num 50000))) (Fox.Expr.op "and" (Fox.Expr.op ">" (Fox.Expr.var "v_net") (Fox.Expr.num 10000)) (Fox.Expr.op ">" (Fox.Expr.op "*" (Fox.Expr.var "v_net") (Fox.Expr.num 100)) (Fox.Expr.var "v_box")))) (Fox.Expr.truth true))), witness := true } : Query) := by
  exact Exists.intro ([("v_net", 1), ("v_box", 0), ("v_deliberate", 0)] : Assignment) (by rfl)
-- contract ReturnExcluded
theorem vc75 : Query.Valid ({ label := "contract ReturnExcluded", formula := Fox.Expr.truth true, witness := true } : Query) := by
  exact Exists.intro ([] : Assignment) (by rfl)

theorem examplesChecked : Source.exampleCheck parsed = true := by decide +kernel
theorem examplesVerified : Source.ExamplesVerified parsed := Source.example_sound examplesChecked
end Generated
