import Fox.Codegen.Python.Types

namespace Fox.Codegen.Python

private def valid (m : Program) (k : Kind) : String := Id.run do
  let mut rows := [s!"def _valid_{k.side}(value: object) -> bool:", "    match value:"]
  let mut free := []
  for (tag,fs) in variants m k do
    let name := language.ctor m k tag
    let vs := args language k fs
    let checks := (vs.zip fs).map fun (v,_,ty) =>
      let (l,h) := bounds m ty
      if isKey m ty then s!"_key({v})" else s!"_number({v}, {language.literal l}, {language.literal h})"
    let inv := m.inv tag
    let checks := if k == .state && inv != .yes then checks ++ [(expr language inv).grouped] else checks
    if checks.isEmpty then
      free := free ++ [name ++ "()"]
      continue
    let test := match checks with
      | [one] => one
      | _ => "(" ++ String.intercalate "\n                    and " checks ++ ")"
    rows := rows ++ [s!"        case {name}({comma vs}):", s!"            return {test}"]
  if !free.isEmpty then
    rows := rows ++ [s!"        case {String.intercalate " | " free}:", "            return True"]
  return lines (rows ++ ["        case _:", "            return False"])

private def answer (m : Program) (save : Bool) : Answer → String
  | .reject reason => s!"t.Reject(\"{reason}\")"
  | .commit s ws =>
    let rs := comma (ws.map (record m language .request))
    let work := if ws.isEmpty then "" else ", (" ++ rs ++ (if ws.length == 1 then "," else "") ++ ")"
    "t.Commit(" ++ record m language .state s ++ work ++ (if save then ", reversible=True" else "") ++ ")"

private def decision (m : Program) : String := Id.run do
  let mut rows := ["def _decide(state: t.State, event: t.Event) -> t.Answer:", "    match state, event:"]
  for h in handlers language m do
    if h.delay.isSome then continue
    rows := rows ++ [s!"        case {call h.state}, {call h.event}:"]
    for (test,a) in h.body.tests do
      rows := rows ++ [s!"            if {(expr language test).text}:", "                return " ++ answer m h.save a]
    rows := rows ++ ["            return " ++ answer m h.save h.body.fallback]
  -- Python checkers cannot always prove exhaustiveness across two unions.
  return lines (rows ++ ["        case _:", "            return " ++ answer m false (otherwise m)])

private def expiry (m : Program) : String := Id.run do
  let mut rows := ["def _timer(state: t.State) -> tuple[int, t.Commit] | None:"]
  if !m.timers.isEmpty then
    rows := rows ++ ["    match state:"]
    for h in handlers language m do
      let some d := h.delay | continue
      rows := rows ++ [s!"        case {call h.state}:", s!"            return {language.literal d}, {answer m false h.body.fallback}"]
    return lines (rows ++ ["        case _:", "            return None"])
  return lines (rows ++ ["    return None"])

private def inputs := r#"def _whole(value: object) -> bool:
    match value:
        case bool():
            return False
        case int():
            return True
        case _:
            return False


def _text(value: object) -> bool:
    match value:
        case str():
            return True
        case _:
            return False"#

private def number := r#"def _number(value: int, low: int, high: int) -> bool:
    return _whole(value) and low <= value <= high"#

private def key := r#"def _key(value: str) -> bool:
    return (_text(value) and bool(value) and value.isascii()
            and all(c.isalnum() or c in "_@.-" for c in value))"#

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
        timer = _timer(self.state)
        return None if timer is None else self.entered + timer[0] + 1"#

private def check := r#"def _check(store: Store, message_id: str, revision: int, now_ms: int,
           event: t.Event | None) -> None:
    if not _text(message_id):
        raise ValueError("InvalidInput")
    if message_id in store.processed:
        raise ValueError("Duplicate")
    if not _whole(revision) or revision != store.revision:
        raise ValueError("StaleRevision")
    if not _whole(now_ms) or now_ms < store.clock:
        raise ValueError("StaleTime")
    if (not _valid_state(store.state) or not (0 <= store.entered <= store.clock)
            or not all(_valid_state(s) for s in store.stack)
            or (event is not None and not _valid_event(event))):
        raise ValueError("InvalidInput")"#

private def apply := r#"def _apply(store: Store, answer: t.Answer) -> Store:
    match answer:
        case t.Reject():
            return store
        case t.Commit(state, requests, reversible):
            entered = store.entered if state.STAGE == store.state.STAGE else store.clock
            stack = (*store.stack, store.state) if reversible else ()
            return replace(store, state=state, entered=entered,
                           outbox=store.outbox + requests, stack=stack)"#

private def undo := r#"def _undo(store: Store) -> tuple[Store, t.Answer]:
    if not store.stack:
        return store, t.Reject("NothingToUndo")
    answer = t.Commit(store.stack[-1])
    return replace(_apply(store, answer), stack=store.stack[:-1]), answer"#

private def post := r#"def post(store: Store, message_id: str, revision: int, now_ms: int,
         event: t.Event | None) -> tuple[Store, tuple[t.Answer, ...]]:
    """Pass None to wake. Save the returned store atomically before delivery."""
    _check(store, message_id, revision, now_ms, event)
    store = replace(store, clock=now_ms, processed=store.processed | {message_id})
    answers: list[t.Answer] = []
    timer = _timer(store.state)
    if timer is not None and now_ms - store.entered > timer[0]:
        store = _apply(store, timer[1])
        answers.append(timer[1])
"#

private def dispatch := r#"    if event is not None:
        answer = _decide(store.state, event)
        store = _apply(store, answer)
        answers.append(answer)
"#

private def dispatchUndo := r#"    match event:
        case None:
            pass
        case t.Undo():
            store, answer = _undo(store)
            answers.append(answer)
        case _:
            answer = _decide(store.state, event)
            store = _apply(store, answer)
            answers.append(answer)
"#

def rules (m : Program) : String :=
  let fields := (m.states ++ m.events).flatMap Prod.snd
  let imports := "from dataclasses import dataclass, field, replace\n\nimport types_" ++ Generate.moduleName m ++ " as t"
  String.intercalate "\n\n\n" <| [imports, inputs] ++
    (if fields.any (fun (_,ty) => !isKey m ty) then [number] else []) ++
    (if fields.any (fun (_,ty) => isKey m ty) then [key] else []) ++
    [valid m .state, valid m .event, decision m, expiry m, store, check, apply] ++
    (if reversible m then [undo] else []) ++
    [post ++ (if reversible m then dispatchUndo else dispatch) ++ "    return store, tuple(answers)"]

end Fox.Codegen.Python
