import Fox.Codegen.Python.Types

namespace Fox.Codegen.Python

private def valid (m : Program) (k : Kind) : List String := Id.run do
  let mut rows := [s!"def valid_{k.side}({k.side}: t.{k.name}) -> bool:", s!"    match {k.side}:"]
  let mut free := []
  for (tag,fs) in variants m k do
    let name := language.ctor m k tag
    let vs := args language k fs
    let checks := (vs.zip fs).map fun (v,_,ty) =>
      let (l,h) := bounds m ty
      if isKey m ty then s!"KEY.fullmatch({v}) is not None" else s!"{language.literal l} <= {v} <= {language.literal h}"
    let inv := m.inv tag
    let checks := if k == .state && inv != .yes then checks ++ [(expr language inv).grouped] else checks
    if checks.isEmpty then
      free := free ++ [name ++ "()"]
    else
      rows := rows ++ [s!"        case {name}({comma vs}):", s!"            return {String.intercalate " and " checks}"]
  if free.length == (variants m k).length then return []
  if !free.isEmpty then
    rows := rows ++ [s!"        case {String.intercalate " | " free}:", "            return True"]
  return [lines rows]

private def answer (m : Program) (save : Bool) : Answer → String
  | .reject reason => s!"t.Reject(\"{reason}\")"
  | .commit s ws =>
    let rs := comma (ws.map (record m language .request))
    let work := if ws.isEmpty then "" else ", (" ++ rs ++ (if ws.length == 1 then "," else "") ++ ")"
    "t.Commit(" ++ record m language .state s ++ work ++ (if save then ", reversible=True" else "") ++ ")"

private def decision (m : Program) : String := Id.run do
  let mut rows := ["def decide(state: t.State, event: t.Event) -> t.Answer:", "    match state, event:"]
  for h in handlers language m do
    if h.delay.isSome then continue
    rows := rows ++ [s!"        case {call h.state}, {call h.event}:"]
    for (test,a) in h.body.tests do
      rows := rows ++ [s!"            if {(expr language test).text}:", "                return " ++ answer m h.save a]
    rows := rows ++ ["            return " ++ answer m h.save h.body.fallback]
  -- Python checkers cannot always prove exhaustiveness across two unions.
  return lines (rows ++ ["        case _:", "            return " ++ answer m false (otherwise m)])

private def expiry (m : Program) : List String := Id.run do
  if m.timers.isEmpty then return []
  let mut rows := ["def timer(state: t.State) -> tuple[int, t.Commit] | None:", "    match state:"]
  for h in handlers language m do
    let some d := h.delay | continue
    rows := rows ++ [s!"        case {call h.state}:", s!"            return {language.literal d}, {answer m false h.body.fallback}"]
  return [lines (rows ++ ["        case _:", "            return None"])]

private def rounding (mode : String) : String :=
  let value := match mode with
    | "round_down" => "x // d"
    | "round_up" => "(x + d - 1) // d"
    | _ => "(x + d // 2) // d"
  lines [s!"def {mode}(x: int, d: int) -> int:", s!"    return -{mode}(-x, d) if x < 0 else {value}"]

private def store := r#"@dataclass(frozen=True, slots=True)
class Store:
    state: t.State = field(default_factory=t.Fresh)
    entered: int = 0
    clock: int = 0
    processed: frozenset[str] = frozenset()
    outbox: tuple[t.Request, ...] = ()
    stack: tuple[t.State, ...] = ()

    @property
    def revision(self) -> int:
        return len(self.processed)

    @property
    def wake_at(self) -> int | None:
"#

private def wake := r#"        due = timer(self.state)
        return None if due is None else self.entered + due[0] + 1"#

private def apply := r#"def apply(store: Store, answer: t.Answer) -> Store:
    match answer:
        case t.Reject():
            return store
        case t.Commit(state, requests, reversible):
            entered = store.entered if state.STAGE == store.state.STAGE else store.clock
            stack = (*store.stack, store.state) if reversible else ()
            return replace(store, state=state, entered=entered,
                           outbox=store.outbox + requests, stack=stack)"#

private def gate := r#"def post(store: Store, message_id: str, revision: int, now_ms: int,
         event: t.Event | None) -> tuple[Store, tuple[t.Answer, ...]]:
    """Pass None to wake. Save the returned store atomically before delivery."""
    if message_id in store.processed:
        raise ValueError("Duplicate")
    if revision != store.revision:
        raise ValueError("StaleRevision")
    if now_ms < store.clock:
        raise ValueError("StaleTime")
    if not 0 <= store.entered <= store.clock:
        raise ValueError("InvalidInput")
"#

private def gateState := r#"    if not all(valid_state(state) for state in (store.state, *store.stack)):
        raise ValueError("InvalidInput")
"#

private def gateEvent := r#"    if event is not None and not valid_event(event):
        raise ValueError("InvalidInput")
"#

private def accept := r#"    store = replace(store, clock=now_ms, processed=store.processed | {message_id})
    answers: list[t.Answer] = []
"#

private def expire := r#"    due = timer(store.state)
    if due is not None and now_ms - store.entered > due[0]:
        store = apply(store, due[1])
        answers.append(due[1])
"#

private def dispatch := r#"    if event is not None:
        answer = decide(store.state, event)
        store = apply(store, answer)
        answers.append(answer)
"#

private def dispatchUndo := r#"    match event:
        case None:
            pass
        case t.Undo():
            undone: t.Answer = t.Commit(store.stack[-1]) if store.stack else t.Reject("NothingToUndo")
            store = replace(apply(store, undone), stack=store.stack[:-1])
            answers.append(undone)
        case _:
            answer = decide(store.state, event)
            store = apply(store, answer)
            answers.append(answer)
"#

def rules (m : Program) : String :=
  let keyed := (m.states ++ m.events).any fun (_,fs) => fs.any fun (_,ty) => isKey m ty
  let states := valid m .state
  let events := valid m .event
  let timers := expiry m
  let imports := (if keyed then "import re\n" else "") ++
    "from dataclasses import dataclass, field, replace\n\nimport types_" ++ Generate.moduleName m ++ " as t" ++
    (if keyed then "\n\nKEY = re.compile(r\"[A-Za-z0-9_@.-]+\")" else "")
  let helpers := (usedRoundings m).map rounding
  String.intercalate "\n\n\n" <| [imports] ++ helpers ++ states ++ events ++ [decision m] ++ timers ++
    [store ++ (if timers.isEmpty then "        return None" else wake), apply,
      gate ++ (if states.isEmpty then "" else gateState) ++ (if events.isEmpty then "" else gateEvent) ++ accept ++
        (if timers.isEmpty then "" else expire) ++ (if reversible m then dispatchUndo else dispatch) ++
        "    return store, tuple(answers)"]

end Fox.Codegen.Python
