import Adequacy

/- A workflow's enabled steps, updates and ordered requests may depend on all
   completion bits. Repeating a step can be allowed. A revision can clear bits. -/
namespace Workflow
open Adequacy Minimum Realize

structure Spec (n : Nat) where
  initial : BitVec n
  enabled : BitVec n → String → Bool
  update : BitVec n → String → BitVec n
  work : BitVec n → String → Word
  refusal : BitVec n → String → {r : String // r ≠ ""} :=
    fun _ _ => ⟨"Unavailable",by decide⟩

namespace Spec
variable {n : Nat} (p : Spec n)

/-- An unavailable step both refuses and preserves all bits. -/
def step (x : BitVec n) (e : String) : BitVec n :=
  if p.enabled x e then p.update x e else x

def reply (x : BitVec n) (e : String) : View :=
  if p.enabled x e then .issued (p.work x e)
  else .denied (p.refusal x e).1 (p.refusal x e).2

def process : Process (BitVec n) := ⟨p.initial,p.step,p.reply⟩
def demand : Demand := p.process.demand

private def label (x : BitVec n) := x.toNat.repr

/-- A closed list of possible bit patterns can sharpen the power-of-two bound. -/
theorem within (es : Word) (distinct : es.Nodup)
    (opens : ∃ e ∈ es, p.enabled p.initial e = true)
    (patterns : List (BitVec n)) (start : p.initial ∈ patterns)
    (closed : ∀ x ∈ patterns, ∀ e ∈ es, p.step x e ∈ patterns) :
    ∃ m, m ≤ patterns.length + 1 ∧ Uses es p.demand m := by
  have cert : Summary p.process es (patterns.map label) label (· ∈ patterns) := by
    refine ⟨distinct,start,closed,?_,?_,?_,?_⟩
    · exact fun _ hx => List.mem_map.mpr ⟨_,hx,rfl⟩
    · obtain ⟨e,he,yes⟩ := opens
      exact ⟨e,he,p.work p.initial e,by simp [process,reply,yes]⟩
    · intro x y _ _ same e _
      have eq : x = y := BitVec.eq_of_toNat_eq (Nat.repr_injective same)
      subst y
      exact ⟨rfl,rfl⟩
    · intro x _ e _ reason written denied
      cases active : p.enabled x e with
      | false => simp [process,step,active]
      | true => simp [process,reply,active] at denied
  simpa only [List.length_map,demand] using adequacy cert

/-- Every such n-bit workflow has an implementation using at most 2^n live
    names in addition to the reserved initial name. -/
theorem bound (es : Word) (distinct : es.Nodup)
    (opens : ∃ e ∈ es, p.enabled p.initial e = true) :
    ∃ m, m ≤ 2^n + 1 ∧ Uses es p.demand m := by
  let patterns := (List.finRange (2^n)).map (@BitVec.ofFin n)
  have covers (x : BitVec n) : x ∈ patterns :=
    List.mem_map.mpr ⟨x.toFin,List.mem_finRange _,BitVec.ofFin_toFin x⟩
  simpa [patterns] using p.within es distinct opens patterns (covers _) (fun _ _ _ _ => covers _)

end Spec

namespace Approval

def events := ["Desk.Manager","Desk.Finance","Desk.Revise","Desk.Issue"]

/-- Bits 0 and 1 mark the two independent approvals. Bit 2 marks issuance.
    Revision clears both approvals, even if neither was yet present. -/
def policy : Spec 3 where
  initial := 0
  enabled x e := !x[2] && match e with
    | "Desk.Manager" => !x[0]
    | "Desk.Finance" => !x[1]
    | "Desk.Revise" => true
    | "Desk.Issue" => x[0] && x[1]
    | _ => false
  update x e := match e with
    | "Desk.Manager" => x ||| 1
    | "Desk.Finance" => x ||| 2
    | "Desk.Revise" => 0
    | "Desk.Issue" => x ||| 4
    | _ => x
  work _ e := if e == "Desk.Issue" then ["Ledger.Invoice"] else []

def demand : Demand := policy.demand
def masks : List (BitVec 3) := [0,1,2,3,7]

theorem closed (x : BitVec 3) (hx : x ∈ masks) (e : String) (he : e ∈ events) :
    policy.step x e ∈ masks := by
  simp only [masks,events,List.mem_cons,List.not_mem_nil,or_false] at hx he
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    rcases he with rfl | rfl | rfl | rfl <;> decide +kernel

theorem six : ∃ m, m ≤ 6 ∧ Uses events demand m :=
  policy.within events (by decide) ⟨"Desk.Manager",by decide,rfl⟩ masks (by decide) closed

theorem revision :
    expected demand [] ["Desk.Manager","Desk.Finance","Desk.Revise","Desk.Issue",
      "Desk.Finance","Desk.Manager","Desk.Issue","Desk.Revise"] =
      [.ok [],.ok [],.ok [],.error "Unavailable",.ok [],.ok [],
       .ok ["Ledger.Invoice"],.error "Unavailable"] := by rfl

end Approval

namespace Cycle
open Boundary

def events := ["Tick"]

/-- A single enabled step advances a counter modulo 2^n. One visible work
    tag at zero distinguishes every phase, including the return to zero. -/
def policy (n : Nat) : Spec n where
  initial := 0
  enabled _ _ := true
  update x _ := x + 1
  work x _ := if x.toNat = 0 then ["Pulse"] else []

private def ticks (k : Nat) : Word := List.replicate k "Tick"

private theorem legal (k : Nat) : Good events (ticks k) := by
  intro e mem
  rw [(List.mem_replicate.mp mem).2]
  decide

private theorem count (n k : Nat) :
    (policy n).process.state (ticks k) = BitVec.ofNat n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show ticks (k+1) = ticks k ++ ["Tick"] from List.replicate_succ',
        Process.next, ih, BitVec.ofNat_add]
    rfl

private theorem pulse (n k : Nat) :
    ((policy n).demand (ticks k) "Tick").observe =
      .ok (if k % 2^n = 0 then ["Pulse"] else []) := by
  unfold Spec.demand Process.demand
  rw [count]
  simp [policy,Spec.process,Spec.reply,View.observe,BitVec.toNat_ofNat]

private theorem apart {n i j : Nat} (lt : i < j) (le : j < 2^n) :
    ¬ EqualFuture events (policy n).demand (ticks (i+1)) (ticks (j+1)) := by
  intro same
  let k := 2^n - (j+1)
  have diff := same (ticks k ++ ["Tick"]) (join (legal _) (by simp [events,Good]))
  rw [expected_cat,expected_cat,same _ (legal k)] at diff
  have last := List.append_cancel_left diff
  have together (a : Nat) : ticks a ++ ticks k = ticks (a+k) := List.replicate_append_replicate
  have shorter : i+1+k < 2^n := by unfold k; omega
  have longer : j+1+k = 2^n := by unfold k; omega
  have nonzero : i+1+k ≠ 0 := by omega
  simp only [together,expected,pulse,longer,Nat.mod_self,Nat.mod_eq_of_lt shorter,
    nonzero,↓reduceIte] at last
  cases last

private theorem all_phases (n : Nat) :
    Separate events (policy n).demand ((List.range (2^n)).map fun i => ticks (i+1)) := by
  constructor
  · intro h mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    refine ⟨legal _,["Pulse"],?_⟩
    rw [show ticks (i+1) = "Tick" :: ticks i from List.replicate_succ]
    exact List.mem_cons_self
  · apply List.pairwise_map.mpr
    refine List.pairwise_lt_range.imp_of_mem ?_
    intro i j _ mj lt
    exact apart lt (List.mem_range.mp mj)

/-- Thus the general bound is sharp for every n, with only one legal event
    and two possible work lists. -/
theorem sharp (n : Nat) :
    Uses events (policy n).demand (2^n + 1) ∧
    ∀ m, Uses events (policy n).demand m → 2^n + 1 ≤ m := by
  have lo (m : Nat) (impl : Uses events (policy n).demand m) : 2^n + 1 ≤ m := by
    simpa using lower (all_phases n) impl
  obtain ⟨m,le,impl⟩ := (policy n).bound events (by decide) ⟨"Tick",by decide,rfl⟩
  exact ⟨(Nat.le_antisymm le (lo m impl)) ▸ impl,lo⟩

end Cycle

#print axioms Cycle.sharp

#print axioms Spec.within
#print axioms Spec.bound
#print axioms Approval.six
#print axioms Approval.revision
end Workflow
