import Fox.Decision.Soundness

namespace Fox

def Program.route (m : Program) (s e : String) : Check Route := do
  let some r := m.routes.find? (fun r => r.state == s && r.event == e)
    | throw s!"no route {s} / {e}"
  return r

theorem Program.route_toOption (m : Program) (s e : String) :
    (m.route s e).toOption = m.routes.find? (fun r => r.state == s && r.event == e) := by
  unfold route
  cases m.routes.find? (fun r => r.state == s && r.event == e) <;> rfl

def decideStep (m : Program) (s e : Record) : Check Answer := do
  let r ← m.route s.tag e.tag
  let vals := s.assignment "state" ++ e.assignment "event"
  unless r.domain.holds vals do throw s!"out of domain {r.title}"
  let [arm] := r.rules.filter (·.enabled.holds vals) | throw s!"no unique answer {r.title}"
  return evaluateAnswer vals arm.result

-- Interpret the source decision on a bound route before normalizing it.
def Program.Answers (m : Program) (s e : Record) (a : Answer) : Prop :=
  ∃ r, m.route s.tag e.tag = .ok r ∧
    r.domain.Holds (s.assignment "state" ++ e.assignment "event") ∧
    r.handler.Answers (s.assignment "state" ++ e.assignment "event") a

private theorem enabled_singleton (ρ : Assignment) (bs : List Rule) (a : Answer)
    (one : Single (bs.map (Rule.denote ρ)) a) :
    ∃ b, bs.filter (·.enabled.holds ρ) = [b] ∧ evaluateAnswer ρ b.result = a := by
  induction bs with
  | nil => cases one
  | cons b bs ih =>
    rw [List.map_cons] at one
    cases one with
    | head en none =>
      have empty : bs.filter (·.enabled.holds ρ) = [] :=
        List.filter_eq_nil_iff.mpr fun x hx ht =>
          none _ (List.mem_map.mpr ⟨x,hx,rfl⟩) ((x.enabled.holds_iff ρ).mp ht)
      have active := (b.enabled.holds_iff ρ).mpr en
      exact ⟨b,by rw [List.filter_cons_of_pos (p := fun v : Rule => v.enabled.holds ρ) active,empty],rfl⟩
    | tail off other =>
      rw [List.filter_cons_of_neg (p := fun v : Rule => v.enabled.holds ρ) (mt (b.enabled.holds_iff ρ).mp off)]
      exact ih other

theorem route_mem {m : Program} {s e r} (h : m.route s e = .ok r) :
    r ∈ m.routes := by
  have found := m.route_toOption s e
  rw [h] at found
  exact List.mem_of_find?_eq_some found.symm

theorem route_labels {m : Program} {s e r} (h : m.route s e = .ok r) :
    r.state = s ∧ r.event = e := by
  have found := m.route_toOption s e
  rw [h] at found
  simpa using List.find?_some (a := r) found.symm

theorem decideStep_correct (m : Program) (ok : Correct m) (s e : Record) (a : Answer) :
    decideStep m s e = .ok a ↔ m.Answers s e a := by
  let ρ := s.assignment "state" ++ e.assignment "event"
  cases found : m.route s.tag e.tag with
  | error msg => simp [decideStep, found, Program.Answers, Bind.bind, Except.bind]
  | ok r =>
    by_cases dom : r.domain.Holds ρ
    · obtain ⟨d,one,unique⟩ := (ok.routes r (route_mem found)).decision ρ dom
      obtain ⟨b,selected,ret⟩ := enabled_singleton ρ r.rules d one
      have valid := (r.domain.holds_iff ρ).mpr dom
      dsimp [ρ] at valid selected ret dom unique
      simp [decideStep, Program.Answers, found, Bind.bind, Except.bind, Pure.pure, Except.pure, valid, selected, ret, dom, unique]
    · have invalid : r.domain.holds ρ = false := beq_eq_false_iff_ne.mpr dom
      simp [decideStep, Program.Answers, found, Bind.bind, Except.bind, ρ] at invalid dom ⊢
      simp [invalid,dom]

theorem execution_sound (m : Program) (h : AllSatisfied (generateVCs m)) (s e : Record) (a : Answer) :
    decideStep m s e = .ok a ↔ m.Answers s e a :=
  decideStep_correct m (verification_sound m h) s e a

theorem execution_meets {m : Program} (ok : Correct m) {s e : Record} {a : Answer}
    (returned : decideStep m s e = .ok a) :
    ∃ r, m.route s.tag e.tag = .ok r ∧ Meets m r (s.assignment "state" ++ e.assignment "event") a := by
  obtain ⟨r,h,dom,answer⟩ := (decideStep_correct m ok s e a).mp returned
  exact ⟨r,h,(ok.routes r (route_mem h)).meets dom answer⟩

def keyValue (quoted : String) : Int :=
  Int.ofNat (quoted.toList.foldl (fun x c => 128*x + c.toNat) 1)

def sample (m : Program) (env : Env) (schema : Schema) (n : Node) : Check Record := do
  let tag := (n.arg 0).text
  let fs ← lookup n schema tag
  let mut args := env
  for a in (n.one "arguments").all "argument" do
    let text := (a.one "expr").text
    if text.startsWith "\"" && text.endsWith "\"" then
      let t ← lookup a fs (a.word 0)
      ensure a (m.types.lookup t == some .key) "expected key type"
      let i := keyValue text
      args := (text, (.num i,t)) :: args
    else
      ensure a (text == "" || (numeral text).isSome || (args.lookup text).isSome ||
        (text.endsWith "ms" && (numeral (String.ofList text.toList.dropLast.dropLast)).isSome)) "expected literal or given sample"
  let v ← construct m.toSchemaSet schema args [] n
  ensure n ((m.bounds fs v.fields).holds []) "out of domain example"
  return v

structure Display where
  field : String → String → Int → String := fun _ _ n => toString n

def Display.record (format : Display) (r : Record) : String :=
  let fields := r.fields.map fun (name,value) => s!"{name} = {format.field r.tag name (value.val [])}"
  if fields.isEmpty then r.tag else r.tag ++ "(" ++ String.intercalate ", " fields ++ ")"

def Display.work (format : Display) (ws : List Record) : String :=
  if ws.isEmpty then "no requests" else "request " ++ String.intercalate ", " (ws.map format.record)

def Display.answer (format : Display) : Answer → String
  | .reject reason => "reject " ++ reason
  | .commit state ws => format.record state ++ ", " ++ format.work ws

def concreteRecord := Display.record {}
def concreteWork := Display.work {}
def concreteAnswer := Display.answer {}

def expectResult (m : Program) (env : Env) (n : Node) (d : Answer) : Check Unit := do
  let t := if n.kind == "result" then n.arg 0 else n
  let expected ← if t.kind == "refusal" then pure (.reject (t.word 1)) else do
    let state ← sample m env m.states (t.one "record")
    let work ← (t.all "request").mapM (sample m env m.sinks)
    pure (Result.commit state work)
  ensure t (expected == d) s!"example mismatch\n  = expected: {concreteAnswer expected}\n  =    found: {concreteAnswer d}"

def undoAnswer (f : Frame Record) : Answer :=
  match f.stack with
  | [] => .reject "NothingToUndo"
  | prior :: _ => .commit prior []

def exampleStart (m : Program) (n : Node) : Check (Env × Record) := do
  let mut env : Env := []
  for i in [:n.parts.size] do
    if n.word i == "names" then
      let ty := n.word (i+2)
      ensure n (m.types.lookup ty == some .key) "given requires a key"
      for name in (n.arg i).names do
        env ← insert n env name (.num (-(env.length+1 : Int)), ty)
  let init ← if let some initial := n.find? "record" then sample m env m.states initial
             else pure (Record.mk "fresh" [])
  return (env,init)

def replay (m : Program) (n : Node) : Check Unit := do
  let (env,init) ← exampleStart m n
  let mut f : Frame Record := ⟨init,[]⟩
  let mut entered := 0
  let mut now := 0
  for st in n.all "step" do
    let t := ((st.find? "duration").map duration).getD now
    ensure st (t ≥ now) "time went backwards"
    now := t
    let due := (m.timers.lookup f.current.tag).any fun ms => now - entered > ms
    ensure st (due == st.has "move") "unexpected expiry observation"
    if due then
      let d ← decideStep m f.current {tag := "after"}
      expectResult m env (st.one "move") d
      f := applyResult f false d
      entered := now
    if st.has "wake" then continue
    let old := f.current.tag
    if st.has "undo" then
      ensure st (m.annotations.any (·.kind == "undo")) "undo not enabled"
      expectResult m env (st.one "result") (undoAnswer f)
      f := undo f
    else
      let e ← sample m env m.events (st.one "request")
      let d ← decideStep m f.current e
      expectResult m env (st.one "result") d
      f := applyResult f (← m.route old e.tag).reversible d
    if old != f.current.tag then entered := now

end Fox
