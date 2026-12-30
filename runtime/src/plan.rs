//! Load the data produced by Fox.CLI.Pack. Check structure and resolve
//! references before accepting requests. Proof obligations belong to pack.
use crate::{
    Fields, Values,
    expr::{Expr, Scope},
    scalar::{Descriptor, Domain, unsigned},
    wire::{self, Object, Unique},
};
use num_bigint::BigInt;
use serde::Deserialize;
use serde_json::Value;
use std::collections::BTreeMap;

pub const FORMAT: &str = "vowfox.turn/1";
pub type Schema = Unique<Fields>;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Artifact {
    format: String,
    module: String,
    types: Unique<Object<Descriptor>>,
    states: Schema,
    events: Schema,
    sinks: Schema,
    invariants: Unique<Value>,
    timers: Unique<String>,
    undo: bool,
    routes: Vec<Object<Row>>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Row {
    state: String,
    event: String,
    domain: Value,
    reversible: bool,
    rules: Vec<Object<Rule>>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Rule {
    guard: Value,
    answer: Outcome,
}

#[derive(Deserialize)]
#[serde(untagged, deny_unknown_fields)]
enum Outcome {
    Reject {
        reject: String,
    },
    Commit {
        next: Object<Output>,
        work: Vec<Object<Output>>,
    },
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Output {
    tag: String,
    fields: Unique<Value>,
}

pub struct Plan {
    pub types: BTreeMap<String, Domain>,
    pub states: Schema,
    pub events: Schema,
    pub sinks: Schema,
    pub invariants: BTreeMap<String, Expr>,
    pub timers: BTreeMap<String, BigInt>,
    pub undo: bool,
    routes: BTreeMap<String, BTreeMap<String, Route>>,
}

pub struct Route {
    domain: Expr,
    pub reversible: bool,
    rules: Vec<(Expr, Answer)>,
}

pub enum Answer {
    Reject(String),
    Commit(Template, Vec<Template>),
}

pub struct Template {
    tag: String,
    fields: BTreeMap<String, Expr>,
}

pub struct Record {
    pub tag: String,
    pub fields: Values,
}

impl Output {
    fn bind(self, scope: &Scope, schema: &Schema) -> Result<Template, String> {
        let expected = schema
            .get(&self.tag)
            .ok_or_else(|| format!("unknown output {}", self.tag))?;
        if self.fields.keys().ne(expected.keys()) {
            return Err(format!("wrong output fields for {}", self.tag));
        }
        let mut fields = BTreeMap::new();
        for (k, v) in self.fields.0 {
            fields.insert(k, scope.bind(&v)?);
        }
        Ok(Template {
            tag: self.tag,
            fields,
        })
    }
}

impl Rule {
    fn bind(
        self,
        scope: &Scope,
        states: &Schema,
        sinks: &Schema,
    ) -> Result<(Expr, Answer), String> {
        let answer = match self.answer {
            Outcome::Reject { reject } if reject.is_empty() => {
                return Err("empty refusal code".into());
            }
            Outcome::Reject { reject } => Answer::Reject(reject),
            Outcome::Commit {
                next: Object(next),
                work,
            } => Answer::Commit(
                next.bind(scope, states)?,
                work.into_iter()
                    .map(|Object(w)| w.bind(scope, sinks))
                    .collect::<Result<_, _>>()?,
            ),
        };
        Ok((scope.bind(&self.guard)?, answer))
    }
}

impl Plan {
    pub fn parse(bytes: &[u8]) -> Result<Self, String> {
        let a: Artifact = wire::object(bytes)?;
        if a.format != FORMAT {
            return Err(format!("expected {FORMAT}"));
        }
        if a.module.is_empty() || !a.states.get("fresh").is_some_and(|s| s.is_empty()) {
            return Err("missing module or empty fresh state".into());
        }
        if ["wake", "undo", "after"]
            .iter()
            .any(|e| a.events.contains_key(*e))
        {
            return Err("reserved event name".into());
        }
        let mut types = BTreeMap::new();
        for (ty, Object(desc)) in a.types.0 {
            if ty.is_empty() {
                return Err("empty type name".into());
            }
            types.insert(ty, desc.bind()?);
        }
        for schema in [&a.states, &a.events, &a.sinks] {
            for (tag, fields) in &schema.0 {
                if tag.is_empty() {
                    return Err("empty schema entry".into());
                }
                for (field, ty) in &fields.0 {
                    if field.is_empty() || !types.contains_key(ty) {
                        return Err(format!("invalid field {tag}.{field} of type {ty}"));
                    }
                }
            }
        }

        let empty = Fields::default();
        let state_fields = |tag: &str| {
            a.states
                .get(tag)
                .ok_or_else(|| format!("unknown state {tag}"))
        };
        let mut invariants = BTreeMap::new();
        for (tag, v) in a.invariants.0 {
            let scope = Scope {
                state: state_fields(&tag)?,
                event: &empty,
            };
            invariants.insert(tag, scope.bind(&v)?);
        }
        let mut timers = BTreeMap::new();
        for (tag, ms) in a.timers.0 {
            state_fields(&tag)?;
            timers.insert(tag, unsigned(&ms)?);
        }

        // Every public pair has one row. Timed states have exactly one
        // additional internal row. Check count, membership and uniqueness.
        let expected = a
            .states
            .len()
            .checked_mul(a.events.len())
            .and_then(|n| n.checked_add(timers.len()));
        if a.routes.is_empty() || Some(a.routes.len()) != expected {
            return Err("wrong number of routes".into());
        }
        let mut routes = BTreeMap::<String, BTreeMap<String, Route>>::new();
        for Object(row) in a.routes {
            let event = if row.event == "after" && timers.contains_key(&row.state) {
                &empty
            } else {
                a.events
                    .get(&row.event)
                    .ok_or_else(|| format!("unexpected event {}", row.event))?
            };
            let scope = Scope {
                state: state_fields(&row.state)?,
                event,
            };
            if row.rules.is_empty() || (row.reversible && !a.undo) {
                return Err(format!("invalid route {} / {}", row.state, row.event));
            }
            let route = Route {
                domain: scope.bind(&row.domain)?,
                reversible: row.reversible,
                rules: row
                    .rules
                    .into_iter()
                    .map(|Object(b)| b.bind(&scope, &a.states, &a.sinks))
                    .collect::<Result<_, _>>()?,
            };
            if routes
                .entry(row.state)
                .or_default()
                .insert(row.event, route)
                .is_some()
            {
                return Err("duplicate route".into());
            }
        }
        Ok(Plan {
            types,
            states: a.states,
            events: a.events,
            sinks: a.sinks,
            invariants,
            timers,
            undo: a.undo,
            routes,
        })
    }

    pub fn route(&self, state: &str, event: &str) -> Result<&Route, String> {
        self.routes
            .get(state)
            .and_then(|r| r.get(event))
            .ok_or_else(|| "unknown route".into())
    }
}

impl Route {
    pub fn select(&self, state: &Values, event: &Values) -> Result<&Answer, String> {
        if !self.domain.holds(state, event)? {
            return Err("input outside route domain".into());
        }
        let mut selected = None;
        for (guard, answer) in &self.rules {
            if guard.holds(state, event)? && selected.replace(answer).is_some() {
                return Err("multiple enabled rules".into());
            }
        }
        selected.ok_or_else(|| "no enabled rule".into())
    }
}

impl Template {
    pub fn evaluate(&self, state: &Values, event: &Values) -> Result<Record, String> {
        let mut fields = Values::new();
        for (k, e) in &self.fields {
            fields.insert(k.clone(), e.eval(state, event)?);
        }
        Ok(Record {
            tag: self.tag.clone(),
            fields,
        })
    }
}
