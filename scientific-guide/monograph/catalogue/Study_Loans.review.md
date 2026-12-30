# Study.Loans decision review

Lean checked the [generated certificate](Study_Loans.lean). The run covered [47 formulas](Study_Loans.smt2), 0 symbolic prefixes, 0 examples and 0 journal histories.

Step coverage — 9/9 routes fully exact, 0 with partial inputs, 0 with missing protection.

## Scope

Rows cover typed inputs. A row can describe a state that cannot be reached from fresh. Key numbers stand for identities. Equal numbers within a key type denote the same identity.

Types — CopyId (key), Count (integer 0 through 2)

States — fresh, Available(n Count), Out(n Count)

Events — Desk.Register, Desk.Borrow, Desk.Return

Requests — Work.Listed, Work.Lent, Work.Received

No timers declared.

## Decisions

Requests appear in emission order. Contracts on the same row all apply. L numbers refer to the module below. Lean rechecks the coverage probes in a proof. Row splits are for display only.

| Prior | Input | Effective condition | Answer | Ordered requests | Protection | Contracts | Origin |
| --- | --- | --- | --- | --- | --- | --- | --- |
| fresh | Desk.Register | true | commit Available(n = 0) | Work.Listed | exact | ListCopy L23 | handler L9 |
| fresh | Desk.Borrow | true | reject Unavailable | none | exact | contract fallback L22 | process default L19 |
| fresh | Desk.Return | true | reject Unavailable | none | exact | contract fallback L22 | process default L19 |
| Available | Desk.Register | true | reject Unavailable | none | exact | contract fallback L22 | process default L19 |
| Available | Desk.Borrow | true | commit Out(n = state.n) | Work.Lent | exact | LendCopy L24 | handler L11 |
| Available | Desk.Return | true | reject Unavailable | none | exact | contract fallback L22 | process default L19 |
| Out | Desk.Register | true | reject Unavailable | none | exact | contract fallback L22 | process default L19 |
| Out | Desk.Borrow | true | reject Unavailable | none | exact | contract fallback L22 | process default L19 |
| Out | Desk.Return | (state.n < 2) | commit Available(n = (state.n + 1)) | Work.Received | exact | CountReturn L25 | when L15 |
| Out | Desk.Return | not (state.n < 2) | commit Available(n = state.n) | Work.Received | exact | FurtherReturn L26 | else L16 |

## Module snapshot

    module Study.Loans
    key CopyId
    type Count = Int[0..2]
    source Desk = Register | Borrow | Return
    sink Work = Listed | Lent | Received
    
    process Circulation by CopyId {
      state Available(n: Count) | Out(n: Count)
      start Desk.Register -> Available(n = 0) emit Work.Listed
      in Available(n) {
        on Desk.Borrow -> Out(n) emit Work.Lent
      }
      in Out(n) {
        on Desk.Return {
          when n < 2 -> Available(n = n + 1) emit Work.Received
          else -> Available(n) emit Work.Received
        }
      }
      otherwise reject Unavailable
    }
    
    contracts complete otherwise reject Unavailable
    contract ListCopy { in fresh on Desk.Register must commit Available(n = 0) requests exactly [Work.Listed] }
    contract LendCopy { in Available on Desk.Borrow must commit Out(n = state.n) requests exactly [Work.Lent] }
    contract CountReturn { in Out on Desk.Return when state.n < 2 must commit Available(n = state.n + 1) requests exactly [Work.Received] }
    contract FurtherReturn { in Out on Desk.Return when state.n == 2 must commit Available(n = state.n) requests exactly [Work.Received] }
    
