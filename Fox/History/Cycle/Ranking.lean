import Fox.History.Cycle.Edits

namespace Fox.History.Cycle
open Expr

def candidate (m : Program) (s e : String) :=
  m.routes.any fun r => r.state == s && r.event == e && r.rules.any commits

-- Partition the reachable non-target tags into strongly connected
-- components. A larger forward closure gives a candidate larger rank.
-- The proof only needs the locally checked obligations below.
structure Region where
  states : List String
  rank : Nat
  via : String
  ranked : Bool

private def spread (es : List Effect) : Nat → List String → List String
  | 0, xs => xs
  | n+1, xs =>
    let ys := (xs ++ ((es.filter (fun a => xs.contains a.src)).map Effect.dst)).eraseDups
    if ys == xs then xs else spread es n ys

def drives (m : Program) (ss : List String) (e : String) : Bool :=
  if e == "timers" then
    ss.length == 1 && ss.all fun s => (m.timers.lookup s).isSome
  -- An overdue timer may interrupt ordinary event availability.
  else ss.all fun s => (m.timers.lookup s).isNone && candidate m s e

def internal (ss : List String) (a : Effect) :=
  ss.contains a.src && ss.contains a.dst

def regions (m : Program) (c : Response) : List Region :=
  let es := (effects m).filter fun a => !c.targets.contains a.dst
  let closure := spread es (tags m).length
  let needed := closure (c.sources.filter (!c.targets.contains ·))
  let reach := needed.map (fun x => (x,closure [x]))
  reach.map fun (s,xs) =>
    let ss := xs.filter fun x => ((reach.lookup x).getD []).contains s
    let stays := fun e => es.any (fun a => a.event == fired e && internal ss a)
    let possible := c.assumptions.filter (drives m ss)
    let via := ((possible.find? (!stays ·)).or possible.head?).getD ""
    ⟨ss,xs.length,via,stays via⟩

def covered (rs : List Region) (s : String) :=
  rs.any fun g => g.states.contains s

def localCheck (m : Program) (edits : Bool) (c : Response) (rs : List Region) (g : Region) :=
  c.assumptions.contains g.via && drives m g.states g.via &&
  g.states.all (forced m c) && fired g.via != "" &&
  (!g.ranked || (!edits && g.states.any (fun s => decide (counter m s ≠ .num 0)))) &&
  (effects m).all fun a =>
    if g.states.contains a.src && !c.targets.contains a.dst then
      (g.states.contains a.dst && (g.ranked || a.event != fired g.via)) ||
      rs.any (fun h => h.states.contains a.dst && h.rank < g.rank)
    else true

def response (m : Program) (edits : Bool) (c : Response) :=
  let rs := regions m c
  cleanProgram m && initial m &&
  c.sources.all (fun s => c.targets.contains s || covered rs s) &&
  rs.all (localCheck m edits c rs)

def decrease (m : Program) (g : Region) (a : Effect) :=
  let before := counter m a.src
  let after := replaceFields "state" a.target.fields (counter m a.dst)
  let cmp : Operator := if a.event == fired g.via then .cmp .lt else .cmp .le
  certify ("cannot prove decreasing counter for " ++ a.src ++ " / " ++ a.event)
    (invariant m a) (conj (.op (.cmp .le) (.num 0) after) (.op cmp after before))

def viaChecks (m : Program) (g : Region) :=
  g.states.map (fun s => availability m s (fired g.via)) ++
    (if g.ranked then ((commitsOf m).filter (internal g.states)).map (decrease m g) else [])

def checkDriver (m : Program) (c : Response) (s : String) :=
  (driver m c s).toList.map (availability m s)

def checks (m : Program) (c : Response) :=
  (tags m).flatMap (checkDriver m c) ++ (regions m c).flatMap (viaChecks m)

def Member (m : Program) (c : Response) (s : String) :=
  ∃ g ∈ regions m c, s ∈ g.states

structure RegionOK (m : Program) (edits : Bool) (c : Response) (g : Region) : Prop where
  assumed : g.via ∈ c.assumptions
  drive : drives m g.states g.via
  forced : ∀ s ∈ g.states, History.forced m c s
  named : fired g.via ≠ ""
  plain : g.ranked → ¬edits
  outgoing : ∀ a ∈ effects m, a.src ∈ g.states → a.dst ∉ c.targets →
    (a.dst ∈ g.states ∧ (g.ranked ∨ a.event ≠ fired g.via)) ∨
    ∃ h ∈ regions m c, a.dst ∈ h.states ∧ h.rank < g.rank
  ready : ∀ s ∈ g.states, (availability m s (fired g.via)).Valid
  descent : g.ranked → ∀ a ∈ commitsOf m, internal g.states a → (decrease m g a).Valid

structure Proof (m : Program) (edits : Bool) (c : Response) : Prop where
  clean : cleanProgram m
  frame : ∀ {l}, Seen m edits l → Framed m l.state
  start : ∀ {s}, s ∈ c.sources → s ∉ c.targets → Member m c s
  drivers : ∀ {s e}, s ∈ tags m → driver m c s = some e → (availability m s e).Valid
  region : ∀ {g}, g ∈ regions m c → RegionOK m edits c g

private theorem region_ok {m edits c g}
    (shape : localCheck m edits c (regions m c) g)
    (queries : AllSatisfied (viaChecks m g)) : RegionOK m edits c g := by
  simp only [localCheck,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true] at shape
  obtain ⟨⟨⟨⟨⟨assumed,drive⟩,forced⟩,named⟩,rank⟩,edges⟩ := shape
  obtain ⟨ready,descent⟩ := AllSatisfied.append.mp queries
  refine ⟨assumed,drive,forced,bne_iff_ne.mp named,?_,?_,AllSatisfied.map.mp ready,?_⟩
  · intro ranked
    simp [ranked] at rank
    simp [rank.1]
  · intro a ha src miss
    simpa [src,miss] using edges a ha
  · intro ranked a ha inside
    simp only [ranked,ite_true,AllSatisfied.map] at descent
    exact descent a (List.mem_filter.mpr ⟨ha,inside⟩)

-- Decode the checker layout here. Progress arguments use the named facts
-- for a specific driver or region, independent of query ordering.
theorem Proof.ofChecks {m edits c} (shape : response m edits c)
    (preserved : AllSatisfied ((commitsOf m).map (preserve m)))
    (queries : AllSatisfied (checks m c)) : Proof m edits c := by
  simp only [response,Bool.and_eq_true,List.all_eq_true] at shape
  obtain ⟨⟨⟨clean,init⟩,sources⟩,regional⟩ := shape
  simp only [checks,AllSatisfied.append,Extension.all_flatMap] at queries
  obtain ⟨drivers,via⟩ := queries
  refine ⟨clean,fun seen => framed init preserved seen,?_,?_,
    fun {g} hg => region_ok (regional g hg) (via g hg)⟩
  · intro s src miss
    simpa [Member,covered,miss] using sources s src
  · intro s e hs d
    simpa [checkDriver,d,AllSatisfied.single] using drivers s hs

theorem pending_member {m edits c l} (ok : Proof m edits c) (reach : Reach m l)
    (pend : pending c (l.state.tag :: l.tags)) : Member m c l.state.tag := by
  obtain ⟨ρ,h⟩ := reach
  induction h with
  | fresh =>
    simp [pending] at pend
    exact ok.start pend.2 pend.1
  | @next l t prev step ih =>
    obtain ⟨a,⟨ha,src,dst,_,eq,_⟩,_⟩ := moves step
    rw [pending,eq] at pend
    simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true] at pend
    have miss : t.state.tag ∉ c.targets := by simpa using pend.1
    rcases pend.2 with now | earlier
    · exact ok.start (by simpa using now) miss
    obtain ⟨g,hg,mem⟩ := ih earlier
    rw [← dst]
    rcases (ok.region hg).outgoing a ha (by rwa [src]) (by rwa [dst]) with stay | ⟨h,hh,mem,_⟩
    · exact ⟨g,hg,stay.1⟩
    · exact ⟨h,hh,mem⟩

theorem decreases {m edits c g l t a} (ok : Proof m edits c) (hg : g ∈ regions m c)
    (ranked : g.ranked) (left : Seen m edits l) (right : Seen m edits t)
    (inside : internal g.states a) (mv : Moves m l t a) (step : Applied m l t a) :
    measure m t ≤ measure m l ∧ (a.event = fired g.via → measure m t < measure m l) := by
  obtain ⟨ha,tail,guard,eq,_⟩ := step
  let env := l.state.assignment "state" ++ tail
  have h := (ok.region hg).descent ranked a ha inside
  have cond : (invariant m a).Holds env :=
    (conj_holds ..).mpr ⟨by rw [mv.2.1]; exact (ok.frame left).valid tail,guard⟩
  have test := (conj_holds ..).mp (certify_ok h cond)
  have pre : (counter m a.src).val env = (counter m l.state.tag).val (l.state.assignment "state") := by
    rw [mv.2.1]; exact (ok.frame left).rank tail
  have post : (replaceFields "state" a.target.fields (counter m a.dst)).val env =
      (counter m t.state.tag).val (t.state.assignment "state") := by
    rw [← (ok.frame right).rank env,eq]
    simp [replaceFields,subst_preserves_semantics,Record.assignment,Record.evaluate,
      Function.comp_def,val,Effect.dst,env]
  change ((Expr.op (.cmp .le) (.num 0) _).Holds env) ∧ _ at test
  unfold measure
  by_cases same : a.event = fired g.via
  · simp [same,Holds,val,pre,post] at test
    omega
  · simp [same,Holds,val,pre,post] at test
    exact ⟨by omega,fun he => (same he).elim⟩

end Fox.History.Cycle
