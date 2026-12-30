//! Small, deterministic tests exercise the wire and turn boundaries without
//! needing the authoring tool. See tests/compare.py for full exported plans.
use super::*;
use serde_json::Value;

const PLAN: &str = r#"{
 "format":"vowfox.turn/1","module":"Desk.Request",
 "types":{"Count":{"kind":"int","lo":"0","hi":"10"},"Id":{"kind":"key"}},
 "states":{"fresh":{},"Open":{"n":"Count","id":"Id"},"Closed":{}},
 "events":{"Desk.Save":{"id":"Id","n":"Count"}},
 "sinks":{"Desk.Alert":{"id":"Id"},"Desk.Close":{}},
 "invariants":{"Open":[">",["v","state_n"],["i","0"]]},
 "timers":{"Open":"10"},"undo":true,
 "routes":[
  {"state":"fresh","event":"Desk.Save","domain":[">",["v","event_n"],["i","0"]],"reversible":false,
   "rules":[{"guard":["b",true],"answer":{"next":{"tag":"Open","fields":{"id":["v","event_id"],"n":["v","event_n"]}},"work":[]}}]},
  {"state":"Open","event":"Desk.Save","domain":["b",true],"reversible":true,
   "rules":[
     {"guard":["==",["v","state_id"],["v","event_id"]],"answer":{"next":{"tag":"Open","fields":{"id":["v","state_id"],"n":["v","event_n"]}},"work":[]}},
     {"guard":["!=",["v","state_id"],["v","event_id"]],"answer":{"reject":"WrongId"}}
   ]},
  {"state":"Open","event":"after","domain":["b",true],"reversible":false,
   "rules":[{"guard":["b",true],"answer":{"next":{"tag":"Closed","fields":{}},"work":[{"tag":"Desk.Alert","fields":{"id":["v","state_id"]}},{"tag":"Desk.Close","fields":{}}]}}]},
  {"state":"Closed","event":"Desk.Save","domain":["b",true],"reversible":false,
   "rules":[{"guard":["b",true],"answer":{"reject":"TooLate"}}]}
 ]
}"#;

fn plan() -> Plan {
    Plan::parse(PLAN.as_bytes()).unwrap()
}

fn save(age: u64, id: &str) -> Value {
    json!({"state":"Open","fields":{"id":"A.1","n":1},"ageMs":age,
        "stack":[{"state":"fresh"}],
        "event":{"port":"Desk.Save","fields":{"id":id,"n":2}}})
}

fn decide(q: Value) -> Value {
    turn::decide(&plan(), q.to_string().as_bytes()).unwrap()
}

#[test]
fn malformed_plan_cannot_publish_an_invalid_next_state() {
    let mut q = save(0, "A.1");
    q["event"]["fields"]["n"] = json!(0);
    let error = turn::decide(&plan(), q.to_string().as_bytes()).unwrap_err();
    assert!(error.contains("invariant of Open"));
}

#[test]
fn retry_at_deadline_then_undo_twice() {
    let saved = decide(save(10, "A.1"));
    assert_eq!(saved["fields"], json!({"n":2,"id":"A.1"}));
    assert_eq!(saved["wakeInMs"], 1);
    assert_eq!(
        saved["stack"],
        json!([
            {"state":"Open","fields":{"id":"A.1","n":1}},
            {"state":"fresh","fields":{}}
        ])
    );
    let undo = decide(
        json!({"state":"Open","fields":saved["fields"],"stack":saved["stack"],"ageMs":10,"event":"undo"}),
    );
    assert_eq!(undo["fields"], json!({"n":1,"id":"A.1"}));
    assert_eq!(undo["ageMs"], 10);
    let first = decide(
        json!({"state":"Open","fields":undo["fields"],"stack":undo["stack"],"ageMs":10,"event":"undo"}),
    );
    assert_eq!(first["state"], "fresh");
    assert_eq!(first["ageMs"], 0);
    assert_eq!(first["stack"], json!([]));
    let empty = decide(json!({"state":"fresh","event":"undo"}));
    assert_eq!(empty["reason"], "NothingToUndo");
}

#[test]
fn expiry_commits_ordered_work_before_refusal() {
    let got = decide(save(11, "A.1"));
    let requests =
        json!([{"port":"Desk.Alert","fields":{"id":"A.1"}},{"port":"Desk.Close","fields":{}}]);
    assert_eq!(
        got,
        json!({
            "decision":"reject","reason":"TooLate","ageMs":0,"wakeInMs":null,
            "state":"Closed","fields":{},"stack":[],"requests":requests,
            "answers":[{"decision":"commit","state":"Closed","fields":{},"requests":requests},
                       {"decision":"reject","reason":"TooLate"}]
        })
    );
    let mut late = save(100, "A.1");
    late["event"] = json!("undo");
    let undo = decide(late);
    assert_eq!(undo["requests"], requests);
    assert_eq!(undo["reason"], "NothingToUndo");
}

#[test]
fn refusal_keeps_frame_and_keys_are_per_request() {
    let got = decide(save(3, "a.1"));
    assert_eq!(got["reason"], "WrongId");
    assert_eq!(got["fields"], json!({"id":"A.1","n":1}));
    assert_eq!(got["ageMs"], 3);
    assert_eq!(got["stack"], json!([{"state":"fresh","fields":{}}]));
    let idle = decide(json!({"state":"Open","fields":{"id":"B","n":1},"ageMs":5,
        "event":{"port":"wake"},"stack":[{"state":"Open","fields":{"n":2,"id":"C"}}]}));
    assert_eq!(idle["stack"][0]["fields"]["id"], "C");
    assert_eq!(idle["decision"], "idle");
    assert_eq!(idle["wakeInMs"], 6);
}

#[test]
fn malformed_inputs_fail_instead_of_becoming_refusals() {
    let plan = plan();
    for q in [
        r#"{"state":"fresh","event":"wake","ageMs":null}"#,
        r#"{"state":"fresh","event":"wake","fields":null}"#,
        r#"{"state":"fresh","event":"wake","stack":[{"state":"fresh","extra":0}]}"#,
        r#"{"state":"fresh","event":"wake","stack":[{"state":"Open","fields":{"id":"A","n":0}}]}"#,
        r#"{"state":"fresh","event":"wake","stack":[["fresh",{}]]}"#,
        r#"{"state":"fresh","event":"after"}"#,
        r#"{"state":"fresh","event":["wake",{}]}"#,
        r#"{"state":"fresh","event":{"port":"wake","fields":{"n":1}}}"#,
        r#"{"state":"fresh","event":{"port":"Desk.Save","fields":{"id":"A","n":1,"x":1}}}"#,
        r#"{"state":"fresh","event":{"port":"Desk.Save","fields":{"id":"A","n":1,"\u006e":2}}}"#,
        r#"{"state":"fresh","event":{"port":"Desk.Save","fields":{"id":"A","n":0}}}"#,
        r#"{"state":"fresh","event":{"port":"Desk.Save","fields":{"id":"A","n":11}}}"#,
        r#"{"state":"Open","fields":{"id":"A","n":1},"event":"wake"}"#,
        r#"{"state":"Open","fields":{"id":"A","id":"B","n":1},"ageMs":1,"event":"wake"}"#,
        r#"{"state":"Open","fields":{"id":"A","n":0},"ageMs":1,"event":"wake"}"#,
        r#"{"state":"Open","fields":{"id":"A","n":1},"ageMs":11,"event":"bogus"}"#,
        r#"{"state":"fresh","event":"wake","event":"undo"}"#,
        r#"{"state":"fresh","event":"wake","extra":false}"#,
        r#"{"state":"fresh","event":"wake","ageMs":{"$serde_json::private::Number":"11"}}"#,
    ] {
        assert!(turn::decide(&plan, q.as_bytes()).is_err(), "{q}");
    }
}

#[test]
fn startup_rejects_bad_plan_before_the_first_turn() {
    for (from, to) in [
        ("vowfox.turn/1", "vowfox.turn/2"),
        (r#""kind":"key""#, r#""kind":"key","extra":[] "#),
        (r#""kind":"int""#, r#""kind":"mystery""#),
        (r#""hi":"10""#, r#""hi":"-2""#),
        (r#""fresh":{}"#, r#""fresh":{},"fresh":{}"#),
        (r#""n":"Count""#, r#""n":"Unknown""#),
        (r#""undo":true"#, r#""undo":false"#),
        (r#""event":"after""#, r#""event":"Desk.Save""#),
        (r#""timers":{"Open":"10"}"#, r#""timers":{}"#),
        (
            r#""work":[]"#,
            r#""work":[{"tag":"Desk.Close","fields":{"n":["i","1"]}}]"#,
        ),
        (r#""work":[]"#, r#""work":[["Desk.Close",{}]]"#),
        (
            r#""fields":{"id":["v","event_id"],"n":["v","event_n"]}"#,
            r#""fields":{"id":["v","event_id"]}"#,
        ),
        (r#""guard":["b",true]"#, r#""guard":["i","1_"]"#),
        (r#""guard":["b",true]"#, r#""guard":["v","state_missing"]"#),
        (
            r#""guard":["b",true]"#,
            r#""guard":["exec",["i","1"],["i","0"]]"#,
        ),
    ] {
        let data = PLAN.replacen(from, to, 1);
        assert!(Plan::parse(data.as_bytes()).is_err(), "{from} → {to}");
    }
}

#[test]
fn malformed_or_ambiguous_routes_never_choose_the_first_match() {
    let request = save(1, "A.1").to_string();
    for op in ["==", "!="] {
        let data = PLAN.replace(if op == "==" { "!=" } else { "==" }, op);
        let plan = Plan::parse(data.as_bytes()).unwrap();
        assert!(turn::decide(&plan, request.as_bytes()).is_err());
    }
}

#[test]
fn bad_lines_do_not_poison_the_next_turn() {
    let mut out = vec![];
    let input = &b"\xff\n\n{\"state\":\"fresh\",\"event\":\"wake\"}\r\n"[..];
    let code = serve(&plan(), input, &mut out).unwrap();
    assert_eq!(code, ExitCode::FAILURE);
    let rows: Vec<Value> = std::str::from_utf8(&out)
        .unwrap()
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    assert_eq!(rows.len(), 3);
    assert!(rows[0]["error"].is_string());
    assert!(rows[1]["error"].is_string());
    assert_eq!(rows[2]["decision"], "idle");
}
