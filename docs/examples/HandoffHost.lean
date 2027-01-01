import App_Help_Handoff
import Std.Data.HashMap

open Fox App_Help_Handoff

-- A single-threaded demo. Replace these two callbacks with a read and
-- one conditional transaction in the service that owns the tickets.
abbrev Tickets := Std.HashMap String (Runtime.Store S W × Option Nat)

def adapter (db : IO.Ref Tickets) : Runtime.Adapter IO String S W where
  load key := do
    return ((← db.get).getD key (initial, none)).1
  commit key prior next wake :=
    db.modifyGet fun rows =>
      let saved := (rows.getD key (initial, none)).1
      -- Every successful call prepends its ID, even a call without work.
      if saved.processed != prior.processed then (false, rows)
      else (true, rows.insert key (next, wake))

def main : IO Unit := do
  let db ← IO.mkRef (∅ : Tickets)
  let send := (adapter db).submit machine "ticket-7"
  let .ok _ ← send ⟨"open", 0, .event .E_Desk_Ask⟩
    | throw <| IO.userError "could not open ticket"
  let some (_, some due) := (← db.get)["ticket-7"]?
    | throw <| IO.userError "no wake scheduled"
  IO.println s!"Wake at {due} ms"
  let late : Runtime.Command E := ⟨"answer", due, .event .E_AI_Answer⟩
  let .ok [.commit .S_Queued [.W_Human_Assign], .reject "Closed"] ← send late
    | throw <| IO.userError "expected escalation before the late reply"
  let .error "Duplicate" ← send late
    | throw <| IO.userError "accepted the same delivery twice"
  let some (ticket, none) := (← db.get)["ticket-7"]?
    | throw <| IO.userError "expected the timer to be cleared"
  let [.W_Human_Assign] := ticket.outbox
    | throw <| IO.userError "expected one assignment"
  IO.println "One human assignment saved. Late answer refused. Retry ignored."
