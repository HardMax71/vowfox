import Fox.Codegen.Model

namespace Fox.Codegen.Python

-- Escape Python keywords and protect the escape prefix against collisions.
private def field (f : String) : String :=
  let reserved := ["as", "assert", "async", "await", "break", "class", "continue", "def", "del",
    "elif", "except", "finally", "for", "from", "global", "import", "is", "lambda", "nonlocal",
    "pass", "raise", "return", "try", "while", "with", "yield", "and", "else", "if", "in", "not", "or"]
  if reserved.contains f || f.startsWith "fox_" then "fox_" ++ f else f

private def fieldType (m : Program) (fs : Fields) (ty : String) : String :=
  let name := if isKey m ty then "str" else "int"
  if (fs.lookup name).isSome then "_builtins." ++ name else name

private def data (m : Program) (k : Kind) : String := Id.run do
  let mut rows := []
  let mut names := []
  for (tag,fs) in variants m k do
    let name := k.ctor m tag
    names := names ++ [name]
    let fields := fs.map fun (f,ty) =>
      let typ := fieldType m fs ty
      s!"    {field f}: {typ}  # {ty}"
    rows := rows ++ [lines <| ["@dataclass(frozen=True, slots=True)", s!"class {name}:"] ++
      if fields.isEmpty then ["    pass"] else fields]
  let union := if names.isEmpty then "NoReturn" else String.intercalate " | " names
  return String.intercalate "\n\n\n" (rows ++ [s!"{k.name}: TypeAlias = {union}"])

private def valid (m : Program) (k : Kind) : String := Id.run do
  let mut rows := [s!"def _valid_{k.side}(value: object) -> bool:"]
  let mut empty := []
  for (tag,fs) in variants m k do
    let checks := fs.map fun (f,ty) =>
      let v := "value." ++ field f
      let (l,h) := bounds m ty
      if isKey m ty then s!"_key({v})" else s!"_number({v}, {literal .python l}, {literal .python h})"
    let values := fs.map fun (f,_) => ("state_" ++ f, Expr.var ("value." ++ field f))
    let inv := (m.inv tag).subst values
    let checks := if k == .state && inv != .yes then checks ++ [expr .python inv] else checks
    if checks.isEmpty then
      empty := empty ++ [k.ctor m tag]
      continue
    let test := match checks with
      | [one] => one
      | _ => "(" ++ String.intercalate "\n                and " checks ++ ")"
    rows := rows ++ [s!"    if type(value) is {k.ctor m tag}:", s!"        return {test}"]
  let remaining := match empty with
    | [] => "False"
    | [one] => "type(value) is " ++ one
    | many => "type(value) in (" ++ comma many ++ ")"
  return lines (rows ++ ["    return " ++ remaining])

private def answer (m : Program) (save : Bool) : Answer → String
  | .reject reason => s!"Reject(\"{reason}\")"
  | .commit s ws =>
    let rs := comma (ws.map (record m .python .request))
    let work := if ws.isEmpty then "" else ", (" ++ rs ++ (if ws.length == 1 then "," else "") ++ ")"
    "Commit(" ++ record m .python .state s ++ work ++ (if save then ", reversible=True" else "") ++ ")"

private def decision (m : Program) : String := Id.run do
  let mut rows := ["def _decide(state: State, event: Event) -> Answer:", "    match state, event:"]
  for h in handlers .python m do
    if h.delay.isSome then continue
    rows := rows ++ [s!"        case {call h.state}, {call h.event}:"]
    for (test,a) in h.body.tests do
      rows := rows ++ [s!"            if {guardExpr .python test}:", "                return " ++ answer m h.save a]
    rows := rows ++ ["            return " ++ answer m h.save h.body.fallback]
  -- Python checkers cannot always prove exhaustiveness across two unions.
  return lines (rows ++ ["        case _:", "            return " ++ answer m false (otherwise m)])

private def expiry (m : Program) : String := Id.run do
  let mut rows := ["def _timer(state: State) -> tuple[int, Commit] | None:"]
  if !m.timers.isEmpty then
    rows := rows ++ ["    match state:"]
    for h in handlers .python m do
      let some d := h.delay | continue
      rows := rows ++ [s!"        case {call h.state}:", s!"            return {literal .python d}, {answer m false h.body.fallback}"]
    return lines (rows ++ ["        case _:", "            return None"])
  return lines (rows ++ ["    return None"])

private def types := r#"@dataclass(frozen=True, slots=True)
class Commit:
    state: State
    requests: tuple[Request, ...] = ()
    reversible: bool = False


@dataclass(frozen=True, slots=True)
class Reject:
    reason: str


Answer: TypeAlias = Commit | Reject"#

private def number := r#"def _number(value: object, low: int, high: int) -> bool:
    return type(value) is int and low <= value <= high"#

private def key := r#"def _key(value: object) -> bool:
    return (type(value) is str and bool(value) and value.isascii()
            and all(c.isalnum() or c in "_@.-" for c in value))"#

private def runtime := r#"@dataclass(frozen=True, slots=True)
class Store:
    state: State = Fresh()
    entered: int = 0
    clock: int = 0
    processed: frozenset[str] = frozenset()
    outbox: tuple[Request, ...] = ()
    stack: tuple[State, ...] = ()

    @property
    def revision(self) -> int:
        return len(self.processed)

    @property
    def wake_at(self) -> int | None:
        timer = _timer(self.state)
        return None if timer is None else self.entered + timer[0] + 1


def post(store: Store, message_id: str, revision: int, now_ms: int,
         event: Event | None) -> tuple[Store, tuple[Answer, ...]]:
    """Pass None to wake. Save the returned store atomically before delivery."""
    if type(message_id) is not str:
        raise ValueError("InvalidInput")
    if message_id in store.processed:
        raise ValueError("Duplicate")
    if type(revision) is not int or revision != store.revision:
        raise ValueError("StaleRevision")
    if type(now_ms) is not int or now_ms < store.clock:
        raise ValueError("StaleTime")
    if (not _valid_state(store.state) or not (0 <= store.entered <= store.clock)
            or not all(_valid_state(s) for s in store.stack)
            or (event is not None and not _valid_event(event))):
        raise ValueError("InvalidInput")

    state, entered, stack = store.state, store.entered, store.stack
    answers: list[Answer] = []
    timer = _timer(state)
    if timer is not None and now_ms - entered > timer[0]:
        expiry = timer[1]
        answers.append(expiry)
        state, entered, stack = expiry.state, now_ms, ()

"#

private def finish (m : Program) :=
  let outbox := if m.sinks.isEmpty then "    outbox = store.outbox" else
    "    work = tuple(r for a in answers if isinstance(a, Commit) for r in a.requests)\n" ++
    "    outbox = store.outbox + work"
  r#"        answer = _decide(state, event)
        if isinstance(answer, Commit):
            stack = (*stack, state) if answer.reversible else ()
            if type(state) is not type(answer.state):
                entered = now_ms
            state = answer.state
        answers.append(answer)

"# ++ outbox ++ r#"
    updated = Store(state, entered, now_ms, store.processed | {message_id}, outbox, stack)
    return updated, tuple(answers)
"#

private def undo := r#"    if type(event) is Undo:
        if stack:
            if type(state) is not type(stack[-1]):
                entered = now_ms
            state, stack = stack[-1], stack[:-1]
            answers.append(Commit(state))
        else:
            answers.append(Reject("NothingToUndo"))
    elif event is not None:
"#

def render (m : Program) (notes : List String) : String :=
  let rt := runtime ++ (if reversible m then undo else "    if event is not None:\n") ++ finish m
  let fields := (m.states ++ m.events).flatMap Prod.snd
  let validators := (if fields.any (fun (_,ty) => !isKey m ty) then [number] else []) ++
    (if fields.any (fun (_,ty) => isKey m ty) then [key] else [])
  let typing := if m.sinks.isEmpty then "NoReturn, TypeAlias" else "TypeAlias"
  let shadow := (m.states ++ m.events ++ m.sinks).any fun (_,fs) =>
    fs.any fun (_,ty) => (fieldType m fs ty).startsWith "_builtins."
  let imports := (if shadow then "import builtins as _builtins\n" else "") ++
    "from dataclasses import dataclass\nfrom typing import " ++ typing
  String.intercalate "\n\n\n" <| [header .python m notes ++ "\n" ++ imports] ++
    kinds.map (data m) ++ [types] ++ validators ++ [valid m .state, valid m .event, decision m, expiry m, rt]

end Fox.Codegen.Python
