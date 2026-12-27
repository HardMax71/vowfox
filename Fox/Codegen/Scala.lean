import Fox.Codegen.Model

namespace Fox.Codegen.Scala

private def field (f : String) :=
  let conflicts := ["ordinal", "copy", "productArity", "productPrefix", "productIterator", "productElementNames",
    "toString", "getClass", "hashCode", "clone", "notify", "notifyAll", "wait", "finalize"]
  let name := if conflicts.contains f || f.startsWith "fox_" then "fox_" ++ f else f
  let keywords := ["abstract", "case", "catch", "class", "def", "do", "else", "enum", "export", "extends",
    "false", "final", "finally", "for", "forSome", "given", "if", "implicit", "import", "lazy", "match",
    "new", "null", "object", "override", "package", "private", "protected", "return", "sealed", "super",
    "then", "this", "throw", "trait", "true", "try", "type", "val", "var", "while", "with", "yield"]
  if keywords.contains name || name.endsWith "_" then "`" ++ name ++ "`" else name

private def data (m : Program) (k : Kind) : String := Id.run do
  let vs := variants m k
  if vs.isEmpty then return "sealed trait " ++ k.name
  let mut rows := ["enum " ++ k.name ++ " {"]
  for (tag,fs) in vs do
    let params := fs.map fun (f,ty) =>
      let typ := if isKey m ty then "String" else "BigInt"
      s!"{field f}: {typ} /* {ty} */"
    let fields := if fs.isEmpty then "" else "(" ++ comma params ++ ")"
    rows := rows ++ [s!"  case {k.ctor m tag}{fields}"]
  return lines (rows ++ ["}"] ++ if k == .request then [] else [s!"import {k.name}.*"])

private def valid (m : Program) (k : Kind) : String := Id.run do
  let mut rows := ["private def valid" ++ k.name ++ "(value: " ++ k.name ++ "): Boolean = value match {"]
  for (tag,fs) in variants m k do
    let vs := args .scala k fs
    let pat := k.ctor m tag ++ if vs.isEmpty then "" else "(" ++ comma vs ++ ")"
    let checks := (vs.zip fs).map fun (v,_,ty) =>
      let (l,h) := bounds m ty
      if isKey m ty then s!"{v} != null && {v}.matches(\"[a-zA-Z0-9_@.-]+\")"
      else s!"{v} != null && {literal .scala l} <= {v} && {v} <= {literal .scala h}"
    let inv := m.inv tag
    let checks := if k == .state && inv != .yes then checks ++ [expr .scala inv] else checks
    let test := if checks.isEmpty then "true" else String.intercalate " &&\n    " checks
    rows := rows ++ [s!"  case {pat} => {test}"]
  return lines (rows ++ ["}"])

private def answer (m : Program) (save : Bool) : Answer → String
  | .reject reason => s!"Reject(\"{reason}\")"
  | .commit s ws =>
    let rs := comma (ws.map fun w => "Request." ++ record m .scala .request w)
    let work := if ws.isEmpty then "" else ", List(" ++ rs ++ ")"
    "Commit(" ++ record m .scala .state s ++ work ++ (if save then ", reversible = true" else "") ++ ")"

private def decision (m : Program) : String := Id.run do
  let mut rows := ["private def decide(state: State, event: Event): Answer = (state, event) match {"]
  for h in handlers .scala m do
    if h.delay.isSome then continue
    rows := rows ++ [s!"  case ({h.state}, {h.event}) =>"]
    let tests := h.body.tests.map fun (test,a) =>
      s!"if ({guardExpr .scala test}) {answer m h.save a}"
    rows := rows ++ ["    " ++ String.intercalate "\n    else " (tests ++ [answer m h.save h.body.fallback])]
  if hasDefault m then
    rows := rows ++ ["  case _ => " ++ answer m false (otherwise m)]
  return lines (rows ++ ["}"])

private def expiry (m : Program) : String := Id.run do
  let sig := "private def timer(state: State): Option[(BigInt, Commit)] = "
  if m.timers.isEmpty then return sig ++ "None"
  let mut rows := [sig ++ "state match {"]
  for h in handlers .scala m do
    let some d := h.delay | continue
    rows := rows ++ [s!"  case {h.state} => Some(({literal .scala d}, {answer m false h.body.fallback}))"]
  return lines (rows ++ ["  case _ => None", "}"])

private def types := r#"sealed trait Answer
final case class Reject(reason: String) extends Answer
final case class Commit(state: State, requests: List[Request] = Nil,
                        reversible: Boolean = false) extends Answer"#

private def store := r#"final case class Store(
    state: State = Fresh,
    entered: BigInt = 0,
    clock: BigInt = 0,
    processed: Set[String] = Set.empty,
    outbox: Vector[Request] = Vector.empty,
    stack: List[State] = Nil
) {
  def revision: Int = processed.size
  def wakeAt: Option[BigInt] = timer(state).map(t => entered + t._1 + 1)
}

// Pass None to wake. Save the returned store atomically before delivery.
def post(store: Store, messageId: String, revision: Int, nowMs: BigInt,
         event: Option[Event]): Either[String, (Store, List[Answer])] = {
  if (messageId == null) return Left("InvalidInput")
  if (store.processed.contains(messageId)) return Left("Duplicate")
  if (revision != store.revision) return Left("StaleRevision")
  if (nowMs == null || nowMs < store.clock) return Left("StaleTime")
  if (store.entered < 0 || store.entered > store.clock || store.state == null ||
      !validState(store.state) || store.stack.exists(s => s == null || !validState(s)) || event == null ||
      event.exists(e => e == null || !validEvent(e))) return Left("InvalidInput")

  var next = store.copy(clock = nowMs, processed = store.processed + messageId)
  val answers = List.newBuilder[Answer]
  def applyAnswer(answer: Answer): Unit = {
    answers += answer
    answer match {
      case Commit(state, work, reversible) =>
        val entered = if (next.state.ordinal == state.ordinal) next.entered else nowMs
        val stack = if (reversible) next.state :: next.stack else Nil
        next = next.copy(state = state, entered = entered, stack = stack, outbox = next.outbox ++ work)
      case Reject(_) => ()
    }
  }

  timer(store.state).foreach { case (delay, expiry) =>
    if (nowMs - store.entered > delay) applyAnswer(expiry)
  }
  event.foreach {"#

private def undo := r#"    case Undo =>
      next.stack match {
        case previous :: rest =>
          applyAnswer(Commit(previous))
          next = next.copy(stack = rest)
        case Nil => applyAnswer(Reject("NothingToUndo"))
      }
"#

private def finish := r#"    case e => applyAnswer(decide(next.state, e))
  }
  Right((next, answers.result()))
}"#

def render (m : Program) (notes : List String) : String :=
  let rt := store ++ "\n" ++ (if reversible m then undo else "") ++ finish
  let parts := kinds.map (data m) ++ [types, valid m .state, valid m .event, decision m, expiry m, rt]
  header .scala m notes ++ "\nobject " ++ Generate.moduleName m ++ " {\n" ++
    indent 2 (String.intercalate "\n\n" parts) ++ "\n}\n"

end Fox.Codegen.Scala
