import Fox.Decision.Replay
import Fox.Decision.Traversal

namespace Fox.Core.Guard

private theorem read_yes {p : Expr} (h : read p = .ok (.truth true)) : p = .yes := by
  fun_cases read p <;> simp only [read] at h
  all_goals
    repeat obtain ⟨_,_,h⟩ := Check.bind_ok h
    cases h <;> rfl

private theorem matchField_read (p x y : Expr) :
    matchField (read p) x y = read (p.conj (.op (.cmp .eq) x y)) := by
  by_cases init : p = .yes
  · subst p
    rfl
  rw [Expr.conj,ite_eq_right init,ite_eq_right (by simp [Expr.yes]),read]
  cases h : read p with
  | error => rfl
  | ok g =>
    cases g <;> try rfl
    rename_i b
    cases b
    · rfl
    · exact (init (read_yes h)).elim

end Fox.Core.Guard

namespace Fox
open Expr Core

-- The former handler built an untyped conjunction and then read it back.
private def previous (b : Node) (env : Env) (fields : List String) : Check Guard := do
  let mut eligible := yes
  for f in fields do
    let (x,tx) ← lookup b env ("state." ++ f)
    let (y,ty) ← lookup b env ("event." ++ f)
    ensure b (tx == ty) s!"matching incompatible {f}"
    eligible := conj eligible (.op (.cmp .eq) x y)
  Guard.read eligible

-- Equality of the complete result includes failures, even on arbitrary environments.
private theorem matchingGuard_eq (b env fields) :
    matchingGuard b env fields = previous b env fields := by
  unfold matchingGuard previous
  rw [← show Guard.read yes = pure (.truth true) from rfl]
  generalize yes = start
  induction fields generalizing start with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.forIn_cons,bind_assoc,pure_bind,Guard.matchField_read,ih]

#print axioms matchingGuard_eq
end Fox

open Fox

-- A bad first term must not mask a later nominal error.
private def malformed : Env := [("state.job",.truth true,"Job"),("event.job",.num 0,"Job")]
#guard match matchingGuard (.mk "body" 7 #[]) malformed ["job","site"] with
  | .error "line 7: unknown state.site" => true
  | _ => false
#guard match matchingGuard (.mk "body" 7 #[]) malformed ["job"] with
  | .error "expected a linear expression" => true
  | _ => false

private def source := "module Desk
key Job
key Site
type Count = Int[0..4]
source S = Open(job: Job, seq: Count, site: Site) | Confirm(job: Job, seq: Count, site: Site)
process Ticket by Job {
  state Pending(job: Job, seq: Count, site: Site) | Done
  start S.Open(job, seq, site) -> Pending(job, seq, site)
  in Pending {
    on S.Confirm {
      matching job, seq, site else -> reject Wrong
      require event.seq < 4 else -> reject Full
      -> Done
    }
  }
  otherwise reject Bad
}"
private def bindTicket (src : String) := Parser.parse src >>= compile

def main : IO Unit := do
  let p ← IO.ofExcept (bindTicket source)
  let r ← IO.ofExcept (p.route "Pending" "S.Confirm")
  let eq := fun f => Core.Guard.compare .eq (.field ("state_" ++ f)) (.field ("event_" ++ f))
  let .gate 11 guard "Wrong" (.gate 12 _ "Full" _) := r.handler
    | throw <| IO.userError "matching changed gate order or line numbers"
  unless guard = .both (.both (eq "job") (eq "seq")) (eq "site") do
    throw <| IO.userError "matching changed the order or grouping of comparisons"
  let record := fun tag job seq site => Record.mk tag [("job",.num job),("seq",.num seq),("site",.num site)]
  let decide := fun i j k l => (decideStep p (record "Pending" 1 i 2) (record "S.Confirm" j k l)).toOption
  unless decide 3 1 3 2 == some (.commit {tag := "Done"} []) &&
      decide 4 1 4 2 == some (.reject "Full") &&
      decide 4 0 4 2 == some (.reject "Wrong") &&
      decide 3 1 4 2 == some (.reject "Wrong") &&
      decide 4 1 4 0 == some (.reject "Wrong") do
    throw <| IO.userError "matching lost a field or gave require priority"
  for (old,new,msg) in
      [("job, seq, site else","job, job else","line 11: repeated matching field"),
       ("job, seq, site else","job, other else","line 11: unknown state.other"),
       ("Confirm(job: Job","Confirm(job: Site","line 11: matching incompatible job"),
       ("event.seq < 4","event.job < state.job","line 12: ordered key")] do
    let .error why := bindTicket (source.replace old new)
      | throw <| IO.userError s!"accepted {new}"
    unless why == msg do throw <| IO.userError why
  IO.println "Matching retains field order, source diagnostics and priority over require."
