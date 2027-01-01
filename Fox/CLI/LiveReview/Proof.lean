import Fox.CLI.ReviewCertificate

namespace Fox.CLI.LiveReview
open Lean (toJson Json)
open Fox.Migration Fox.Migration.Cohort Fox.Migration.Review

-- This is the object passed to Json.compress by the command.
def Printed (j : Json) (o : Offer) : Prop :=
  j.getObjVal? "status" = .ok (toJson "eligible") ∧
  j.getObjVal? "exitCode" = .ok (toJson 0) ∧
  j.getObjVal? "roster" = .ok (toJson o.ids) ∧
  j.getObjVal? "expectedEdition" = .ok (toJson o.expected) ∧
  j.getObjVal? "checks" = .ok (.arr o.counts) ∧
  j.getObjVal? "replacement" = .ok o.replacement ∧
  j.getObjVal? "installed" = .ok (toJson false)

variable {P : Offer → Prop}

-- Model the outer object by its lookups. A proof about payloads should
-- not have to reduce the balancing operations of the JSON tree.
private abbrev Lookup := String → Option Json

private def Reads (j : Json) (f : Lookup) : Prop :=
  ∃ t, j = .obj t ∧ t.WF ∧ ∀ k, t[k]? = f k

private def put (f : Lookup) (name : String) (value : Json) : Lookup :=
  fun k => if compare name k = .eq then some value else f k

private theorem Reads.set {j f} (h : Reads j f) (name value) :
    Reads (j.setObjVal! name value) (put f name value) := by
  obtain ⟨t,rfl,wf,read⟩ := h
  refine ⟨_,rfl,wf.insert,fun k => ?_⟩
  rw [Std.TreeMap.Raw.getElem?_insert wf,read]
  rfl

private theorem Reads.found {j f} (h : Reads j f) {k x} (ok : f k = some x) :
    j.getObjVal? k = .ok x := by
  obtain ⟨t,rfl,_,read⟩ := h
  rw [Json.getObjVal?,Std.TreeMap.Raw.get?_eq_getElem?,read,ok]
  rfl

private theorem Reads.missing {j f} (h : Reads j f) {k} (absent : f k = none) :
    (j.getObjVal? k).toOption = none := by
  obtain ⟨t,rfl,_,read⟩ := h
  rw [Json.getObjVal?,Std.TreeMap.Raw.get?_eq_getElem?,read,absent]
  rfl

private def flags (f : Lookup) (guarded : Bool) (gap : Option Json) (compared : Bool) :=
  let f := if guarded then put f "guardedTemplate" (toJson true) else f
  let f := gap.elim f (put f "callGapMs")
  let f := put f "certified" (toJson false)
  let f := put f "contractsCompared" (toJson false)
  let f := put f "installed" (toJson false)
  let f := put f "scope" (toJson "supplied live population")
  put f "sourceCompared" (toJson compared)

private theorem Reads.flags {v : Verdict P} {f} (h : Reads v.body.details f) (compared : Bool) :
    Reads (v.result compared).details (flags f v.guarded v.gap compared) := by
  let j := if v.guarded then v.body.details.setObjVal! "guardedTemplate" (toJson true) else v.body.details
  let g := if v.guarded then put f "guardedTemplate" (toJson true) else f
  have added : Reads j g := by
    unfold j g
    split
    · exact h.set _ _
    · exact h
  have more : Reads (v.gap.elim j (j.setObjVal! "callGapMs")) (v.gap.elim g (put g "callGapMs")) := by
    cases v.gap
    · exact added
    · exact added.set _ _
  obtain ⟨t,eq,wf,read⟩ := more
  change Reads ((v.gap.elim j (j.setObjVal! "callGapMs")).mergeObj _) _
  rw [eq]
  have base : Reads (.obj t) (v.gap.elim g (put g "callGapMs")) := ⟨t,rfl,wf,read⟩
  exact (((((base.set "certified" (toJson false)).set "contractsCompared" (toJson false)).set
    "installed" (toJson false)).set "scope" (toJson "supplied live population")).set
    "sourceCompared" (toJson compared))

private def header (f : Lookup) (r : Result) (file : String) :=
  let f := put f "diagnostics" (.arr r.errors)
  let f := put f "exitCode" (toJson r.code.toNat)
  let f := put f "file" (toJson file)
  let f := put f "status" (toJson r.status)
  put f "command" (toJson "migrate")

private theorem Reads.command {r : Result} {f} (h : Reads r.details f) (file : String) :
    Reads (r.command "migrate" file) (header f r file) := by
  obtain ⟨t,eq,wf,read⟩ := h
  unfold Result.command Result.json
  rw [eq]
  have base : Reads (.obj t) f := ⟨t,rfl,wf,read⟩
  exact (((((base.set "diagnostics" (.arr r.errors)).set "exitCode" (toJson r.code.toNat)).set
    "file" (toJson file)).set "status" (toJson r.status)).set "command" (toJson "migrate"))

private theorem obj (xs : List (String × Json)) :
    Reads (Json.mkObj xs) (fun k => (Std.TreeMap.Raw.ofList xs compare)[k]?) :=
  ⟨_,rfl,Std.TreeMap.Raw.WF.ofList,fun _ => rfl⟩

private theorem readable (v : Verdict P) : ∃ f, Reads v.body.details f := by
  obtain ⟨d,g,t,c⟩ := v
  cases d with
  | inl s =>
    cases c with
    | none => exact ⟨_,obj _⟩
    | some val => exact ⟨_,(obj _).set "entitlements" val⟩
  | inr x => exact ⟨_,obj _⟩

theorem Verdict.status (v : Verdict P) (compared : Bool) (file : String) :
    ((v.result compared).command "migrate" file).getObjVal? "status" =
      .ok (toJson (v.result compared).status) := by
  obtain ⟨f,h⟩ := readable v
  exact ((h.flags compared).command file).found rfl

theorem Verdict.sent (v : Verdict P) (compared : Bool) (file : String)
    (eligible : (v.result compared).status = "eligible" ∨ (v.result compared).code = 0) :
    ∃ o, P o ∧ Printed ((v.result compared).command "migrate" file) o := by
  obtain ⟨decision,guarded,gap,rights⟩ := v
  cases decision with
  | inl s =>
    obtain ⟨why,pending,facts⟩ := s
    cases pending <;> cases rights <;> simp [Verdict.result,Verdict.body,Stop.result,Stop.code] at eligible
  | inr x =>
    let v : Verdict P := ⟨.inr x,guarded,gap,rights⟩
    let fields := [("roster",toJson x.val.ids),("checks",Json.arr x.val.counts),
         ("expectedEdition",toJson x.val.expected),("replacement",x.val.replacement)] ++
           rights.toList.map fun c => ("entitlements",c)
    have h : Reads v.body.details _ := obj fields
    have read := (h.flags compared).command file
    refine ⟨x.val,x.property,read.found rfl,read.found rfl,
      read.found ?_,read.found ?_,read.found ?_,read.found ?_,read.found rfl⟩
    all_goals
      change header (flags _ guarded gap compared) _ _ _ = _
      cases guarded <;> cases gap <;> cases rights <;> rfl

def Eligible (j : Json) : Prop := j.getObjVal? "status" = .ok (toJson "eligible")

-- Even a diagnostic object containing all the approval keys cannot
-- smuggle a proposed edition into a refusal.
theorem Verdict.stopped {v : Verdict P} {s : Stop} (stop : v.decision = .inl s)
    (compared : Bool) (file : String) :
    ¬ Eligible ((v.result compared).command "migrate" file) ∧
    (((v.result compared).command "migrate" file).getObjVal? "replacement").toOption = none := by
  obtain ⟨d,g,t,c⟩ := v
  cases stop
  constructor
  · unfold Eligible
    rw [Verdict.status]
    intro h
    have eq := Json.str.inj (Except.ok.inj h)
    cases c <;> cases p : s.pending <;> simp [Verdict.result,Verdict.body,Stop.result,p] at eq
  · let facts := s.facts.getObj?.toOption.toList.flatMap (·.toList)
    let info := facts.filter fun p => !["replacement","status","exitCode","reason"].contains p.1
    let fields := ("reason",toJson s.reason) :: info
    have absent : (Std.TreeMap.Raw.ofList fields compare)["replacement"]? = none := by
      apply Std.TreeMap.Raw.getElem?_ofList_of_contains_eq_false
      simp [fields,info]
    have h : Reads s.result.details _ := obj fields
    cases c with
    | none =>
      let v : Verdict P := ⟨.inl s,g,t,none⟩
      apply ((Reads.flags (v := v) h compared).command file).missing
      cases g <;> cases t <;> exact absent
    | some val =>
      let v : Verdict P := ⟨.inl s,g,t,some val⟩
      apply ((Reads.flags (v := v) (h.set "entitlements" val) compared).command file).missing
      cases g <;> cases t <;> exact absent

theorem Verdict.eligible (v : Verdict P) {compared file}
    (visible : Eligible ((v.result compared).command "migrate" file)) :
    ∃ o, P o ∧ Printed ((v.result compared).command "migrate" file) o := by
  unfold Eligible at visible
  rw [v.status] at visible
  exact v.sent compared file (.inl (Json.str.inj (Except.ok.inj visible)))

theorem Verdict.Produced.proof {run : Check (Verdict P)} {o} (h : Produced run o) : P o := by
  obtain ⟨_,_,p,_⟩ := h
  exact p

-- Extract the checked records and the exact callback result. In
-- particular a stopped inspector or a failed replacement contradicts h.
theorem Passed.roster {S : Type} [DecidableEq S] {claim : S → Prop}
    {ids target prior current make unused o} {inspect : Inspect claim}
    (h : Passed ids target prior current inspect make unused o) :
    ids ≠ [] ∧ (∀ id ∈ ids, id.trimAscii.isEmpty = false) ∧
    ∃ distinct : ids.Nodup, ∃ live,
      Rows.Matches (Rows.roster ids distinct) Subtype.val prior live ∧
      Rows.Matches (Rows.roster ids distinct) Subtype.val current live ∧
      (∀ k, claim (live.records k).root) ∧
      o.ids = ids ∧ o.expected = prior.edition.number ∧ o.target = target.number ∧
      o.expected < o.target ∧ unused () = .ok [] ∧ make () = .ok o.replacement := by
  obtain ⟨names,distinct,checks,out,_,used,installed,made,keys,expected,next⟩ := h
  obtain ⟨a,b,_,later,each⟩ := approved installed
  simp at names
  exact ⟨names.1,names.2,distinct,{out with edition := prior.edition},a,b,each,keys,expected,next,
    by rw [expected,next]; exact later,used,made⟩

theorem Submitted.roster {before after raw source o} (h : Submitted before after raw source o) :
    ∃ q, request raw = .ok q ∧ o.ids = q.ids ∧ q.ids.Nodup ∧ q.ids ≠ [] ∧
      (∀ id ∈ q.ids, id.trimAscii.isEmpty = false) ∧ o.target = q.target ∧
      o.expected < o.target ∧ Through q.ids q.target o := by
  obtain ⟨q,_,read,_,reviewed⟩ := h
  obtain ⟨α,eq,claim,ed,prior,current,inspect,make,unused,number,ran⟩ := reviewed.proof
  obtain ⟨names,valid,distinct,_,_,_,_,keys,_,target,later,_⟩ := ran.proof.roster
  exact ⟨q,read,keys,distinct,names,valid,target.trans number,later,reviewed.proof⟩

theorem eligible {before after raw source compared file}
    (v : Verdict (Submitted before after raw source))
    (visible : Eligible ((v.result compared).command "migrate" file)) :
    ∃ o q contract, Printed ((v.result compared).command "migrate" file) o ∧
      request raw = .ok q ∧ contractFor before after raw source = .ok contract ∧
      Verdict.Produced (review before after raw contract q) o ∧ Through q.ids q.target o := by
  obtain ⟨o,⟨q,contract,req,bound,ran⟩,sent⟩ := v.eligible visible
  exact ⟨o,q,contract,sent,req,bound,ran,ran.proof⟩

theorem certificate_eligible {a b raw compared file r}
    {v : Verdict (Submitted a b raw none)}
    (issued : ReviewCertificate.issue a b raw v compared = .ok r)
    (visible : Eligible (r.command "migrate" file)) :
    ∃ o, Submitted a b raw none o ∧
      (r.command "migrate" file).getObjVal? "replacement" = .ok o.replacement ∧
      (r.command "migrate" file).getObjVal? "snapshot" = .ok raw := by
  unfold ReviewCertificate.issue at issued
  cases h : v.decision with
  | inl s =>
    simp [h,Pure.pure,Except.pure] at issued
    subst r
    exact ((Verdict.stopped h compared file).1 visible).elim
  | inr x =>
    simp only [h] at issued
    split at issued
    · cases issued
      refine ⟨x.val,x.property,?_,?_⟩
      all_goals
        refine Reads.found (Reads.command (obj _) file) ?_
        cases compared <;> rfl
    · contradiction

end Fox.CLI.LiveReview
