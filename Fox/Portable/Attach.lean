import Fox.Portable.Call

namespace Fox.Portable
open Lean (Json)

-- Extract the successful intermediate values of a wire call.
theorem bind_ok {x : Check α} {k : α → Check β} {y : β}
    (ok : (x >>= k) = .ok y) : ∃ t, x = .ok t ∧ k t = .ok y := by
  cases x with
  | error => contradiction
  | ok t => exact ⟨t,rfl,ok⟩

namespace Prior
variable {α β : Type}

/-- An unscoped caller receives exactly the updated history. Every scoped
    reply carries a checkpoint that reloads to the complete typed state.
    Refusing an input on a checkpoint keeps the original JSON value. -/
def Delivered (prior : Prior α) (row base : Json) (commit : Bool)
    (load : α → Json → Check β) (state : β) (reply : Json) : Prop :=
  match prior with
  | .history rows none =>
    reply = base.setObjVal! "history" (.arr (if commit then rows.push row else rows))
  | .history _ (some s) =>
    ∃ out, reply = base.setObjVal! "checkpoint" out ∧ load s out = .ok state
  | .checkpoint s old =>
    ∃ out, reply = base.setObjVal! "checkpoint" out ∧ load s out = .ok state ∧
      (commit = false → out = old)

theorem delivered {prior : Prior α} {row base reply : Json} {commit : Bool}
    {save : α → Check Json} {load : α → Json → Check β} {state : β}
    (attached : prior.attach row base commit save = .ok reply)
    (made : ∀ s out, save s = .ok out → load s out = .ok state)
    (kept : ∀ s out, prior = .checkpoint s out → commit = false → load s out = .ok state) :
    prior.Delivered row base commit load state reply := by
  cases prior with
  | history rows owner =>
    cases owner with
    | none => exact (Except.ok.inj attached).symm
    | some s =>
      obtain ⟨out,h,eq⟩ := bind_ok attached
      exact ⟨out,(Except.ok.inj eq).symm,made s out h⟩
  | checkpoint s old =>
    cases commit with
    | false => exact ⟨old,(Except.ok.inj attached).symm,kept s old rfl rfl,fun _ => rfl⟩
    | true =>
      obtain ⟨out,h,eq⟩ := bind_ok attached
      exact ⟨out,(Except.ok.inj eq).symm,made s out h,by simp⟩

end Prior
end Fox.Portable
