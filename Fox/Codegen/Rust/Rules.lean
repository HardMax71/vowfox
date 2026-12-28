import Fox.Codegen.Rust.Types

namespace Fox.Codegen.Rust

private def valid (m : Program) (k : Kind) : String := Id.run do
  let mut rows := ["fn valid_" ++ k.side ++ "(value: &" ++ k.name ++
    ") -> bool {", "    match value {"]
  for (tag,fs) in variants m k do
    let vs := args language k fs
    let pat := language.ctor m k tag ++ if vs.isEmpty then "" else "(" ++ comma vs ++ ")"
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
    let rs := comma (ws.map (record m language .request))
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

private def rounding (mode : String) : String :=
  let value := match mode with
    | "round_down" => "x / d"
    | "round_up" => "(x + &d - 1) / d"
    | _ => "(x + &d / 2) / d"
  lines ["fn " ++ mode ++ "(x: BigInt, d: BigInt) -> BigInt {",
    "    if x < BigInt::ZERO { -" ++ mode ++ "(-x, d) } else { " ++ value ++ " }", "}"]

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
}"#

def rules (m : Program) : String :=
  let name := Generate.moduleName m
  let imports := lines ["use num_bigint::BigInt;", "use std::collections::HashSet;", "",
    s!"#[path = \"types_{name}.rs\"]", "mod types;", "pub use types::*;",
    "use self::State::*;", "use self::Event::*;", "use self::Answer::*;"]
  let tests := lines ["#[cfg(test)]", s!"#[path = \"test_{name}.rs\"]", "mod tests;"]
  String.intercalate "\n\n" <| [imports] ++ helpers m ++ (usedRoundings m).map rounding ++
    [valid m .state, valid m .event, decision m, expiry m,
      store ++ (if reversible m then undo else dispatch) ++ finish, tests]

end Fox.Codegen.Rust
