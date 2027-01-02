import Fox.CLI.Pack
import Fox.ExtensionProof
import Fox.Portable.OrdinaryProof
import Fox.Portable.JournalProof
import Fox.Portable.LinkedProof
import Fox.CLI.Decision.Reusable

/- One contract for the policy behind the worker. Source certificates
   supply the program or flow evidence. The two sides share the JSON
   codecs. No premise asserts that a host installed a particular release. -/
namespace Fox.Portable
open Lean (Json)
open CLI

def Conforms (ts : List Node) : Policy → Prop
  | .ordinary p =>
    Source.exampleProgram ts = .ok p.program ∧ Fox.Correct p.program ∧
    ∀ raw reply, (Policy.ordinary p).decide raw = .ok reply ↔
      OrdinaryProof.Agrees p false raw reply
  | .journal p j id =>
    Source.journalPlan ts = .ok (p.program,j) ∧ Fox.Correct p.program ∧
    ∀ raw reply, (Policy.journal p j id).decide raw = .ok reply →
      JournalProof.Result p j id raw reply
  | .flow p =>
    (∃ claims, Flow.bindTrees ts = .ok (p.model,claims) ∧
      p.sizes = Flow.sizes claims ∧ Flow.HostVerified p.model claims) ∧
    ∀ raw reply, (Policy.flow p).decide raw = .ok reply → LinkedProof.Result p raw reply

/-- Use the checked syntax directly, independently of the text parser. -/
def OnTrees (ts : List Node) : Prop :=
  ∀ doc deps id p, doc :: deps = ts →
    prepareTrees doc deps id = .ok p → Conforms ts p

/-- At the parsed source boundary, an exact match binds every subsequent
    decision to this certificate. A rejected bundle supplies no policy. -/
def Implements (ts : List Node) : Prop :=
  OnTrees ts ∧
  ∀ (s : Snapshot) (bytes : ByteArray) (doc : Node) (deps : List Node) (p : Policy),
    s.trees = .ok (doc,deps) → doc :: deps = ts → Pack.against s bytes = .ok p →
    bytes = Pack.bytes s ∧ Conforms ts p

-- A separate witness makes the implication above usable even without
-- reducing the text parser. The source identifier only scopes saved data.
def canPrepare : List Node → Bool
  | [] => false
  | doc :: deps => (prepareTrees doc deps "").isOk

def Executable (ts : List Node) : Prop :=
  ∃ doc deps p, doc :: deps = ts ∧ prepareTrees doc deps "" = .ok p ∧ Conforms ts p

theorem Implements.executable {ts} (proof : Implements ts)
    (ready : canPrepare ts) : Executable ts := by
  cases ts with
  | nil => contradiction
  | cons doc deps =>
    change (prepareTrees doc deps "").isOk = true at ready
    cases h : prepareTrees doc deps "" with
    | error => rw [h] at ready; contradiction
    | ok p => exact ⟨doc,deps,p,rfl,h,proof.1 doc deps "" p rfl h⟩

private theorem fromTrees {ts} (checked : OnTrees ts) : Implements ts := by
  refine ⟨checked,?_⟩
  intro s bytes doc deps p trees inputs ok
  obtain ⟨same,made⟩ := Pack.against_iff.mp ok
  obtain ⟨⟨root,libs⟩,parsed,loaded⟩ := bind_ok made
  change s.trees = _ at parsed
  rw [trees] at parsed
  cases parsed
  exact ⟨same,checked _ _ _ p inputs loaded⟩

-- The original contract characterises successful calls. Recover the
-- stronger guarantee from that contract and the actual preparation.
theorem Conforms.checked {doc deps id p} (proof : Conforms (doc :: deps) (.ordinary p))
    (made : prepareTrees doc deps id = .ok (.ordinary p)) : Reply.Checked p := by
  obtain ⟨compiled,correct,_⟩ := proof
  obtain ⟨_,_,built⟩ := bind_ok compiled
  unfold prepareTrees at made
  split at made
  · obtain ⟨_,_,bad⟩ := bind_ok made
    cases Except.ok.inj bad
  obtain ⟨m,_,made⟩ := bind_ok made
  obtain ⟨_,_,made⟩ := bind_ok made
  obtain ⟨_,_,made⟩ := bind_ok made
  obtain ⟨journal,_,made⟩ := bind_ok made
  cases journal
  · obtain ⟨_,checked,made⟩ := bind_ok made
    obtain ⟨rfl,layout⟩ := Reply.ordinary_ok checked
    cases made
    exact ⟨Prepared.correct m,correct,Nominal.compiled built,layout⟩
  · cases Except.ok.inj made

theorem Implements.ordinary {s : Snapshot} {doc deps bytes p}
    (proof : Implements (doc :: deps)) (trees : s.trees = .ok (doc,deps))
    (loaded : Pack.against s bytes = .ok (.ordinary p)) : Reply.Checked p := by
  obtain ⟨_,made⟩ := Pack.against_iff.mp loaded
  obtain ⟨⟨root,libs⟩,parsed,ready⟩ := bind_ok made
  change s.trees = _ at parsed
  rw [trees] at parsed
  cases parsed
  exact Conforms.checked (proof.1 _ _ _ _ rfl ready) ready

theorem implementsProcess {ts m h qs}
    (kind : ts.head?.map Node.kind = some "unit")
    (bound : (Source.bindTrees ts).toOption = some (Source.executionImage m,h,qs))
    (verified : Fox.Correct m) : Implements ts := by
  obtain ⟨src,compiled,_,correct⟩ := Plan.compiled_correct bound verified
  apply fromTrees
  intro doc deps id p inputs made
  subst ts
  simp only [List.head?_cons,Option.map_some,Option.some.injEq] at kind
  simp only [prepareTrees,kind,show ("unit" == "flow") = false by decide, Bool.false_eq_true,
    ite_false] at made
  obtain ⟨model,source,h⟩ := bind_ok made
  rw [compiled] at source
  cases source
  obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨duties,collected,h⟩ := bind_ok h
  obtain ⟨journal,resolved,h⟩ := bind_ok h
  cases journal with
  | none =>
    obtain ⟨_,checked,h⟩ := bind_ok h
    cases (Reply.ordinary_ok checked).1
    cases Except.ok.inj h
    exact ⟨compiled,correct,OrdinaryProof.decide_iff correct (Prepared.correct src) false⟩
  | some j =>
    cases Except.ok.inj h
    refine ⟨?_,correct,fun _ _ ok => JournalProof.decide_sound ok⟩
    change Source.journalPlan _ = .ok (src,j)
    obtain ⟨declarations,ready,built⟩ := bind_ok compiled
    simp only [Source.journalPlan,Bind.bind,Except.bind,ready,built,collected,resolved]
    rfl

theorem implementsFlow {ts m claims}
    (kind : ts.head?.map Node.kind = some "flow")
    (bound : (Flow.bindTrees ts).toOption = some (m,claims))
    (verified : Flow.HostVerified m claims) : Implements ts := by
  apply fromTrees
  intro doc deps id p inputs made
  subst ts
  simp only [List.head?_cons,Option.map_some,Option.some.injEq] at kind
  simp only [prepareTrees,kind,beq_self_eq_true,ite_true] at made
  obtain ⟨policy,ready,h⟩ := bind_ok made
  cases Except.ok.inj h
  obtain ⟨⟨model,checks⟩,built,h⟩ := bind_ok ready
  rw [built] at bound
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj bound)
  dsimp only at h
  split at h <;> try contradiction
  obtain ⟨_,_,done⟩ := bind_ok h
  cases Except.ok.inj done
  exact ⟨⟨_,built,rfl,verified⟩,fun _ _ ok => LinkedProof.decide_sound ok⟩

end Fox.Portable
