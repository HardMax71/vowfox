import Fox.Codegen.Tests

namespace Fox.Codegen.Rust

private def language : Syntax where
  literal i := if i.natAbs < 2^63 then s!"BigInt::from({i}i64)" else s!"\"{i}\".parse::<BigInt>().unwrap()"
  read v := v ++ ".clone()"
  binding i f := if f.any Char.isUpper || f.contains "__" then toString i else f
  choose c a b := "if " ++ c ++ " { " ++ a.text ++ " } else { " ++ b.text ++ " }"

private def data (m : Program) (k : Kind) : String := Id.run do
  let vs := variants m k
  let mut rows := ["#[derive(Debug, Clone, PartialEq, Eq)]",
    "pub enum " ++ k.name ++ " {"]
  for (tag,fs) in vs do
    let params := fs.map fun (f,ty) =>
      let typ := if isKey m ty then "String" else "BigInt"
      s!"/* {f}: {ty} */ {typ}"
    let fields := if fs.isEmpty then "" else "(" ++ comma params ++ ")"
    rows := rows ++ [s!"    {k.ctor m tag}{fields},"]
  return lines (rows ++ ["}"] ++ if k == .request then [] else [s!"use self::{k.name}::*;"])

private def valid (m : Program) (k : Kind) : String := Id.run do
  let mut rows := ["fn valid_" ++ k.side ++ "(value: &" ++ k.name ++
    ") -> bool {", "    match value {"]
  for (tag,fs) in variants m k do
    let vs := args language k fs
    let pat := k.ctor m tag ++ if vs.isEmpty then "" else "(" ++ comma vs ++ ")"
    let checks := (vs.zip fs).map fun (v,_,ty) =>
      let (l,h) := bounds m ty
      if isKey m ty then "!" ++ v ++ ".is_empty() && " ++ v ++
        ".bytes().all(|b| b.is_ascii_alphanumeric() || b\"_@.-\".contains(&b))"
      else s!"&{language.literal l} <= {v} && {v} <= &{language.literal h}"
    let inv := (m.inv tag).subst (bindings language k fs)
    let checks := if k == .state && inv != .yes then checks ++ [(expr language inv).grouped] else checks
    let test := if checks.isEmpty then "true" else String.intercalate "\n            && " checks
    rows := rows ++ [s!"        {pat} => {test},"]
  return lines (rows ++ ["    }", "}"])

private def answer (m : Program) (save : Bool) : Answer → String
  | .reject reason => s!"Reject(\"{reason}\")"
  | .commit s ws =>
    let rs := comma (ws.map fun w => "Request::" ++ record m language .request w)
    let cmd := if save then "reversible" else "commit"
    s!"{cmd}({record m language .state s}, vec![{rs}])"

private def decision (m : Program) : String := Id.run do
  let mut rows := ["fn decide(state: &State, event: &Event) -> Answer {", "    match (state, event) {"]
  for h in handlers language m do
    if h.delay.isSome then continue
    let pat := "        (" ++ h.state ++ ", " ++ h.event ++ ") => "
    let last := answer m h.save h.body.fallback
    if h.body.tests.isEmpty then
      rows := rows ++ [pat ++ last ++ ","]
    else
      rows := rows ++ [pat ++ "{"]
      for (test,a) in h.body.tests do
        rows := rows ++ ["            if " ++ (expr language test).text ++ " {",
          "                return " ++ answer m h.save a ++ ";", "            }"]
      rows := rows ++ ["            " ++ last, "        }"]
  if hasDefault m then
    rows := rows ++ ["        _ => " ++ answer m false (otherwise m) ++ ","]
  return lines (rows ++ ["    }", "}"])

private def expiry (m : Program) : String := Id.run do
  if m.timers.isEmpty then return "fn timer(_: &State) -> Option<(BigInt, Answer)> { None }"
  let mut rows := ["fn timer(state: &State) -> Option<(BigInt, Answer)> {", "    match state {"]
  for h in handlers language m do
    let some d := h.delay | continue
    rows := rows ++ [s!"        {h.state} => Some(({language.literal d}, {answer m false h.body.fallback})),"]
  return lines (rows ++ ["        _ => None,", "    }", "}"])

private def types := r#"#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Answer {
    Reject(&'static str),
    Commit { state: State, requests: Vec<Request>, reversible: bool },
}
use self::Answer::*;"#

private def helpers (m : Program) : List String := Id.run do
  let mut result := []
  for save in [false, true] do
    let used := (handlers language m).any fun h =>
      h.save == save && (h.body.fallback :: h.body.tests.map Prod.snd).any fun
        | .commit .. => true
        | _ => false
    if used || (!save && reversible m) then
      let name := if save then "reversible" else "commit"
      result := result ++ [lines [
        "fn " ++ name ++ "(state: State, requests: Vec<Request>) -> Answer {",
        "    Commit { state, requests, reversible: " ++ toString save ++ " }", "}"]]
  return result

private def store := r#"#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Store {
    pub state: State,
    pub entered: BigInt,
    pub clock: BigInt,
    pub processed: HashSet<String>,
    pub outbox: Vec<Request>,
    pub stack: Vec<State>,
}

impl Default for Store {
    fn default() -> Self {
        Self {
            state: Fresh,
            entered: 0.into(),
            clock: 0.into(),
            processed: HashSet::new(),
            outbox: Vec::new(),
            stack: Vec::new(),
        }
    }
}

impl Store {
    pub fn revision(&self) -> usize { self.processed.len() }

    pub fn wake_at(&self) -> Option<BigInt> {
        timer(&self.state).map(|(delay, _)| &self.entered + delay + 1)
    }

    fn set_state(&mut self, state: &State) {
        if std::mem::discriminant(&self.state) != std::mem::discriminant(state) {
            self.entered = self.clock.clone();
        }
        self.state = state.clone();
    }

    fn apply_answer(&mut self, answer: &Answer) {
        if let Commit { state, requests, reversible } = answer {
            if *reversible {
                self.stack.push(self.state.clone());
            } else {
                self.stack.clear();
            }
            self.set_state(state);
            self.outbox.extend_from_slice(requests);
        }
    }

    /// Pass None to wake. Save the updated store atomically before delivery.
    pub fn post(&mut self, message_id: &str, revision: usize, now_ms: BigInt,
                event: Option<Event>) -> Result<Vec<Answer>, &'static str> {
        if self.processed.contains(message_id) { return Err("Duplicate"); }
        if revision != self.revision() { return Err("StaleRevision"); }
        if now_ms < self.clock { return Err("StaleTime"); }
        if self.entered < 0.into() || self.entered > self.clock || !valid_state(&self.state)
            || !self.stack.iter().all(valid_state) || event.as_ref().is_some_and(|e| !valid_event(e)) {
            return Err("InvalidInput");
        }

        self.clock = now_ms;
        self.processed.insert(message_id.to_owned());
        let mut answers = Vec::new();
        match timer(&self.state) {
            Some((delay, expiry)) if &self.clock - &self.entered > delay => {
                self.apply_answer(&expiry);
                answers.push(expiry);
            }
            _ => (),
        }
"#

private def undo := r#"        match event {
            Some(Undo) => match self.stack.pop() {
                Some(previous) => {
                    self.set_state(&previous);
                    answers.push(commit(previous, vec![]));
                }
                None => answers.push(Reject("NothingToUndo")),
            },
            Some(e) => {
                let answer = decide(&self.state, &e);
                self.apply_answer(&answer);
                answers.push(answer);
            }
            None => (),
        }
"#

private def dispatch := r#"        if let Some(e) = event {
            let answer = decide(&self.state, &e);
            self.apply_answer(&answer);
            answers.push(answer);
        }
"#

private def finish := r#"        Ok(answers)
    }
}
"#

private def render (m : Program) (notes : List String) : String :=
  let imports := "use num_bigint::BigInt;\nuse std::collections::HashSet;"
  let tests := "#[cfg(test)]\n#[path = \"" ++ "test_" ++ Generate.moduleName m ++ ".rs" ++ "\"]\nmod tests;\n"
  let rt := store ++ (if reversible m then undo else dispatch) ++ finish
  String.intercalate "\n\n" <| [header language m notes ++ "\n" ++ imports] ++
    kinds.map (data m) ++ [types] ++ helpers m ++
    [valid m .state, valid m .event, decision m, expiry m, rt.trimAsciiEnd.toString, tests]

private def delivery := r#"use super::*;

#[test]
fn delivery() {
    let mut store = Store::default();
    store.post("one", 0, 1.into(), None).unwrap();
    assert_eq!(store.revision(), 1);
    let saved = store.clone();
    assert_eq!(store.post("one", 0, 1.into(), None), Err("Duplicate"));
    assert_eq!(store.post("two", 0, 1.into(), None), Err("StaleRevision"));
    assert_eq!(store.post("two", 1, 0.into(), None), Err("StaleTime"));
    assert_eq!(store, saved);
}"#

def target : Target := { language with
  name := "rust"
  ext := "rs"
  render
  number := fun x => if x.natAbs < 2^31 then s!"{x}.into()" else language.literal x
  key := fun label => label ++ ".into()"
  scope := fun k => k.name ++ "::"
  list := fun xs => "vec![" ++ comma xs ++ "]"
  reject := fun code => s!"Answer::Reject(\"{code}\")"
  commit := fun state requests save =>
    "Answer::Commit { state: " ++ state ++ ", requests: " ++ requests ++ ", reversible: " ++ toString save ++ " }"
  wakeAt := "wake_at()"
  step := fun _ params answers checks =>
    [s!"let answers = store.post({params}).unwrap();", s!"assert_eq!(answers, {answers});"] ++
    checks.map fun (attr,v) => s!"assert_eq!(store.{attr}, {v});"
  test := fun i name initial body =>
    let first := (initial.map fun s => "Store { state: " ++ s ++ ", ..Store::default() }").getD "Store::default()"
    lines ["#[test]", s!"fn test_{i}_{Tests.snake name}() " ++ "{", "    let mut store = " ++ first ++ ";", indent 4 body, "}"]
  file := fun _ tests => [delivery, "", String.intercalate "\n\n" tests, ""] }

end Fox.Codegen.Rust
