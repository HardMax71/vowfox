import Fox.Application.Runtime
import Fox.Decision.Replay

namespace Fox

/-- The CLI and generated test suites share the same interpreter for a turn. -/
def Program.runtime (m : Program) : Runtime.Machine Record Record Record where
  run s e := (decideStep m s e).toOption
  reversible s e := ((m.route s.tag e.tag).toOption.map Route.reversible).getD false
  sameStage s t := s.tag == t.tag
  canUndo := m.annotations.any (·.kind == "undo")
  delay s := m.timers.lookup s.tag
  internal e := e.tag == "after"
  expiry := some {tag := "after"}

end Fox
