import Std.WP
import Fox.Decision.Replay

namespace Reuse
open Std.WP Fox

-- Check the production do-block, including failure messages. Keep the
-- experimental tactic local to this research file.
set_option experimental.vcgen true

theorem found (m : Program) (s e : Record) (r : Route) (arm : Rule)
    (route : m.routes.find? (fun p => p.state == s.tag && p.event == e.tag) = some r)
    (valid : r.domain.holds (s.assignment "state" ++ e.assignment "event"))
    (one : r.rules.filter (·.enabled.holds (s.assignment "state" ++ e.assignment "event")) = [arm]) :
    ⦃ True ⦄ decideStep m s e
    ⦃ fun a => a = evaluateAnswer (s.assignment "state" ++ e.assignment "event") arm.result ⦄ := by
  vcgen [decideStep, Program.route] <;> grind

theorem missing (m : Program) (s e : Record)
    (noneFound : m.routes.find? (fun p => p.state == s.tag && p.event == e.tag) = none) :
    ⦃ True ⦄ decideStep m s e
    ⦃ fun _ => False; fun why => why = s!"no route {s.tag} / {e.tag}" ⦄ := by
  vcgen [decideStep, Program.route] <;> grind

theorem invalid (m : Program) (s e : Record) (r : Route)
    (route : m.routes.find? (fun p => p.state == s.tag && p.event == e.tag) = some r)
    (bad : ¬r.domain.holds (s.assignment "state" ++ e.assignment "event")) :
    ⦃ True ⦄ decideStep m s e
    ⦃ fun _ => False; fun why => why = s!"out of domain {r.title}" ⦄ := by
  vcgen [decideStep, Program.route] <;> grind

theorem nonunique (m : Program) (s e : Record) (r : Route)
    (route : m.routes.find? (fun p => p.state == s.tag && p.event == e.tag) = some r)
    (valid : r.domain.holds (s.assignment "state" ++ e.assignment "event"))
    (bad : ∀ arm, r.rules.filter (·.enabled.holds (s.assignment "state" ++ e.assignment "event")) ≠ [arm]) :
    ⦃ True ⦄ decideStep m s e
    ⦃ fun _ => False; fun why => why = s!"no unique answer {r.title}" ⦄ := by
  vcgen [decideStep, Program.route] <;> grind

end Reuse
