//! Stateless boundary for Fox.Runtime.turn. The host supplies elapsed time
//! and the entire current frame, including any saved undo states.
use crate::{
    Values,
    plan::{Answer, Plan, Record, Schema},
    scalar::{Keys, natural, number},
    wire::{self, Unique},
};
use num_bigint::BigInt;
use num_traits::Zero;
use serde::{Deserialize, Deserializer};
use serde_json::{Value, json, value::RawValue};

type RawFields<'a> = Unique<&'a RawValue>;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request<'a> {
    state: String,
    #[serde(default, borrow)]
    fields: RawFields<'a>,
    #[serde(default, rename = "ageMs", deserialize_with = "provided")]
    age: Option<&'a RawValue>,
    #[serde(default, borrow)]
    stack: Vec<&'a RawValue>,
    event: &'a RawValue,
}

// Absence is allowed on untimed states. Explicit null is invalid.
fn provided<'de, D: Deserializer<'de>>(d: D) -> Result<Option<&'de RawValue>, D::Error> {
    <&RawValue>::deserialize(d).map(Some)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Saved<'a> {
    state: String,
    #[serde(default, borrow)]
    fields: RawFields<'a>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Event<'a> {
    port: String,
    #[serde(default, borrow)]
    fields: RawFields<'a>,
}

fn decode(
    plan: &Plan,
    schema: &Schema,
    tag: String,
    raw: RawFields,
    keys: &mut Keys,
) -> Result<Record, String> {
    let expected = schema.get(&tag).ok_or("unknown state or port")?;
    if raw.len() != expected.len() {
        return Err(format!("wrong fields for {tag}"));
    }
    let mut fields = Values::new();
    for (name, ty) in &expected.0 {
        let v = raw
            .get(name)
            .ok_or_else(|| format!("missing field {tag}.{name}"))?;
        let domain = plan.types.get(ty).ok_or("unknown field type")?;
        let n = domain
            .decode(v, keys)
            .map_err(|why| format!("{tag}.{name}: {why}"))?;
        fields.insert(name.clone(), n);
    }
    Ok(Record { tag, fields })
}

fn state(plan: &Plan, tag: String, raw: RawFields, keys: &mut Keys) -> Result<Record, String> {
    let record = decode(plan, &plan.states, tag, raw, keys)?;
    invariant(plan, &record)?;
    Ok(record)
}

fn invariant(plan: &Plan, record: &Record) -> Result<(), String> {
    if let Some(inv) = plan.invariants.get(&record.tag)
        && !inv.holds(&record.fields, &Values::new())?
    {
        return Err(format!("state violates an invariant of {}", record.tag));
    }
    Ok(())
}

fn encode(
    plan: &Plan,
    schema: &Schema,
    kind: &str,
    r: &Record,
    keys: &Keys,
) -> Result<Value, String> {
    let expected = schema.get(&r.tag).ok_or("unknown output")?;
    let mut fields = serde_json::Map::new();
    for (name, n) in &r.fields {
        let domain = expected
            .get(name)
            .and_then(|ty| plan.types.get(ty))
            .ok_or("unknown output field")?;
        fields.insert(name.clone(), domain.encode(n, keys)?);
    }
    Ok(json!({(kind):r.tag,"fields":fields}))
}

struct Turn<'a> {
    plan: &'a Plan,
    keys: Keys,
    current: Record,
    stack: Vec<Record>,
    age: BigInt,
    answers: Vec<Value>,
    requests: Vec<Value>,
}

impl Turn<'_> {
    fn stored(&self, r: &Record) -> Result<Value, String> {
        encode(self.plan, &self.plan.states, "state", r, &self.keys)
    }

    fn reject(&mut self, code: &str) {
        self.answers
            .push(json!({"decision":"reject","reason":code}));
    }

    fn commit(&mut self, next: Record, work: Vec<Value>) -> Result<Record, String> {
        // Check the intermediate state as well as the final one. A due expiry
        // can be followed by another action within the same request.
        invariant(self.plan, &next)?;
        // Only a change of state tag restarts the stage clock. A same-stage
        // retry may change every field while keeping the original deadline.
        if self.current.tag != next.tag {
            self.age.set_zero();
        }
        let mut row = self.stored(&next)?;
        self.requests.extend(work.iter().cloned());
        row["decision"] = Value::from("commit");
        row["requests"] = Value::Array(work);
        self.answers.push(row);
        Ok(std::mem::replace(&mut self.current, next))
    }

    fn step(&mut self, tag: &str, event: &Values) -> Result<(), String> {
        let route = self.plan.route(&self.current.tag, tag)?;
        let prior = &self.current.fields;
        match route.select(prior, event)? {
            Answer::Reject(code) => self.reject(code),
            Answer::Commit(next, work) => {
                let next = next.evaluate(prior, event)?;
                let mut requests = Vec::new();
                for item in work {
                    let r = item.evaluate(prior, event)?;
                    requests.push(encode(self.plan, &self.plan.sinks, "port", &r, &self.keys)?);
                }
                let previous = self.commit(next, requests)?;
                if route.reversible {
                    self.stack.push(previous);
                } else {
                    self.stack.clear();
                }
            }
        }
        Ok(())
    }

    fn undo(&mut self) -> Result<(), String> {
        if !self.plan.undo {
            return Err("undo is disabled".into());
        }
        if let Some(next) = self.stack.pop() {
            self.commit(next, vec![])?;
        } else {
            self.reject("NothingToUndo");
        }
        Ok(())
    }

    fn reply(self) -> Result<Value, String> {
        let mut out = self.stored(&self.current)?;
        if let Some(last) = self.answers.last() {
            out["decision"] = last["decision"].clone();
            if let Some(reason) = last.get("reason") {
                out["reason"] = reason.clone();
            }
        } else {
            out["decision"] = Value::from("idle");
        }
        out["ageMs"] = number(&self.age)?;
        out["wakeInMs"] = match self.plan.timers.get(&self.current.tag) {
            Some(ms) => number(&(ms + 1u32 - &self.age).max(BigInt::zero()))?,
            None => Value::Null,
        };
        out["stack"] = Value::Array(
            self.stack
                .iter()
                .rev()
                .map(|s| self.stored(s))
                .collect::<Result<_, _>>()?,
        );
        out["answers"] = Value::Array(self.answers);
        // Keep expiry work even if the subsequent customer event was refused.
        out["requests"] = Value::Array(self.requests);
        Ok(out)
    }
}

pub fn decide(plan: &Plan, bytes: &[u8]) -> Result<Value, String> {
    let request: Request = wire::object(bytes)?;
    let mut keys = Keys::new();
    let current = state(plan, request.state, request.fields, &mut keys)?;
    let delay = plan.timers.get(&current.tag);
    let age = match request.age {
        Some(n) => natural(n)?,
        None if delay.is_some() => return Err("timed state requires ageMs".into()),
        None => BigInt::zero(),
    };
    if !plan.undo && !request.stack.is_empty() {
        return Err("unexpected undo stack".into());
    }
    let mut stack = Vec::new();
    // Fox serializes the top first. Internally use the end of the vector.
    for saved in request.stack.into_iter().rev() {
        let s: Saved = wire::object(saved.get().as_bytes())?;
        stack.push(state(plan, s.state, s.fields, &mut keys)?);
    }
    let raw = request.event.get();
    let event: Event = if raw.starts_with('"') {
        Event {
            port: serde_json::from_str(raw).map_err(|_| "invalid event")?,
            fields: RawFields::default(),
        }
    } else {
        wire::object(raw.as_bytes())?
    };
    let event = match event.port.as_str() {
        "undo" | "wake" if event.fields.is_empty() => Record {
            tag: event.port,
            fields: Values::new(),
        },
        _ => decode(plan, &plan.events, event.port, event.fields, &mut keys)?,
    };

    let mut turn = Turn {
        plan,
        keys,
        current,
        stack,
        age,
        answers: vec![],
        requests: vec![],
    };
    // Expiration is strict and occurs at most once, before the input.
    if delay.is_some_and(|d| d < &turn.age) {
        turn.step("after", &Values::new())?;
    }
    match event.tag.as_str() {
        "wake" => {}
        "undo" => turn.undo()?,
        _ => turn.step(&event.tag, &event.fields)?,
    }
    turn.reply()
}
