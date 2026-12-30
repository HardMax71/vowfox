//! Exact JSON boundary. Never route a customer number through f64.
use num_bigint::{BigInt, Sign};
use num_traits::{One, ToPrimitive, Zero};
use serde::Deserialize;
use serde_json::{Number, Value, value::RawValue};
use std::collections::{BTreeMap, BTreeSet};

pub type Keys = BTreeMap<BigInt, String>;

// Bound zero padding when reading a corrupt plan. The same magnitude
// bounds positive JSON exponent expansion in Lean's parser.
const MAX_SCALE: usize = 100_000;

#[derive(Deserialize)]
#[serde(deny_unknown_fields, tag = "kind", rename_all = "lowercase")]
pub enum Descriptor {
    Key {},
    Int {
        lo: String,
        hi: String,
    },
    Bool {
        lo: String,
        hi: String,
    },
    Instant {
        lo: String,
        hi: String,
    },
    Decimal {
        lo: String,
        hi: String,
        scale: usize,
    },
    Choice {
        lo: String,
        hi: String,
        names: Vec<String>,
    },
}

enum Kind {
    Key,
    Natural,
    Boolean,
    Decimal(usize),
    Choice(Vec<String>),
}
pub struct Domain {
    kind: Kind,
    lo: BigInt,
    hi: BigInt,
}

pub fn unsigned(digits: &str) -> Result<BigInt, String> {
    if !digits.bytes().all(|b| b.is_ascii_digit()) {
        return Err("invalid natural number".into());
    }
    digits.parse().map_err(|_| "invalid natural number".into())
}

impl Descriptor {
    pub fn bind(self) -> Result<Domain, String> {
        use Descriptor::*;
        let (kind, lo, hi) = match self {
            Key {} => {
                return Ok(Domain {
                    kind: Kind::Key,
                    lo: BigInt::zero(),
                    hi: BigInt::zero(),
                });
            }
            Int { lo, hi } => (Kind::Natural, lo, hi),
            Bool { lo, hi } if lo == "0" && hi == "1" => (Kind::Boolean, lo, hi),
            Instant { lo, hi } if lo == "0" && hi == "9223372036854775807" => {
                (Kind::Natural, lo, hi)
            }
            Decimal { lo, hi, scale } if (1..=MAX_SCALE).contains(&scale) => {
                (Kind::Decimal(scale), lo, hi)
            }
            Choice { lo, hi, names }
                if !names.is_empty()
                    && lo == "0"
                    && hi == (names.len() - 1).to_string()
                    && names.iter().all(|n| !n.is_empty())
                    && names.iter().collect::<BTreeSet<_>>().len() == names.len() =>
            {
                (Kind::Choice(names), lo, hi)
            }
            _ => return Err("invalid type descriptor".into()),
        };
        let (lo, hi) = (unsigned(&lo)?, unsigned(&hi)?);
        if lo > hi {
            return Err("invalid type bounds".into());
        }
        Ok(Domain { kind, lo, hi })
    }
}

// Input has already been checked for JSON syntax. For a positive exponent,
// shift remaining places into the mantissa just like Lean.JsonNumber.shiftl.
fn numeric(raw: &RawValue, scale: usize) -> Result<BigInt, String> {
    let source = raw.get();
    if !matches!(source.as_bytes().first(), Some(b'0'..=b'9' | b'-')) {
        return Err("number expected".into());
    }
    let (mantissa, power) = source.split_once(['e', 'E']).unwrap_or((source, "0"));
    let power = power.parse::<i64>().map_err(|_| "exponent out of range")?;
    if power > 100_000 {
        return Err("exponent too large".into());
    }
    let (whole, fraction) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    let effective = (fraction.len() as i128) - i128::from(power);
    if effective.max(0) != scale as i128 {
        return Err(if scale == 0 {
            "natural number expected"
        } else {
            "wrong decimal scale"
        }
        .into());
    }
    let mut units = format!("{whole}{fraction}")
        .parse::<BigInt>()
        .map_err(|_| "number expected")?;
    if units.sign() == Sign::Minus {
        return Err("negative input".into());
    }
    if effective < 0 && !units.is_zero() {
        units *= BigInt::from(10).pow((-effective) as u32);
    }
    Ok(units)
}

pub fn natural(raw: &RawValue) -> Result<BigInt, String> {
    numeric(raw, 0)
}

pub fn number(n: &BigInt) -> Result<Value, String> {
    if let Some(n) = n.to_u64() {
        Ok(Value::from(n))
    } else {
        n.to_string()
            .parse::<Number>()
            .map(Value::Number)
            .map_err(|_| "cannot encode integer".into())
    }
}

fn string(raw: &RawValue) -> Result<String, String> {
    serde_json::from_str(raw.get()).map_err(|_| "string expected".into())
}

fn decimal_string(text: &str, scale: usize) -> Result<BigInt, String> {
    let (whole, fraction) = text.split_once('.').ok_or("decimal point expected")?;
    if whole.is_empty() || fraction.len() != scale {
        return Err("wrong decimal scale".into());
    }
    unsigned(&format!("{whole}{fraction}"))
}

impl Domain {
    fn check(&self, n: &BigInt) -> Result<(), String> {
        if n < &self.lo || n > &self.hi {
            return Err("out of domain".into());
        }
        Ok(())
    }

    pub fn decode(&self, raw: &RawValue, keys: &mut Keys) -> Result<BigInt, String> {
        let n = match &self.kind {
            Kind::Key => {
                let key = string(raw)?;
                if key.is_empty()
                    || !key
                        .bytes()
                        .all(|c| c.is_ascii_alphanumeric() || b"_@.-".contains(&c))
                {
                    return Err("invalid key".into());
                }
                // Fox.keyValue starts with 1 and includes both quotes.
                let digits = [&[1, b'"'][..], key.as_bytes(), b"\""].concat();
                let id = BigInt::from_radix_be(Sign::Plus, &digits, 128).ok_or("invalid key")?;
                keys.insert(id.clone(), key);
                return Ok(id);
            }
            Kind::Boolean if raw.get() == "true" => BigInt::one(),
            Kind::Boolean if raw.get() == "false" => BigInt::zero(),
            Kind::Natural | Kind::Boolean => natural(raw)?,
            Kind::Decimal(scale) if raw.get().starts_with('"') => {
                decimal_string(&string(raw)?, *scale)?
            }
            Kind::Decimal(scale) => numeric(raw, *scale)?,
            Kind::Choice(names) => {
                let name = string(raw)?;
                BigInt::from(
                    names
                        .iter()
                        .position(|k| k == &name)
                        .ok_or("unknown choice")?,
                )
            }
        };
        self.check(&n)?;
        Ok(n)
    }

    pub fn encode(&self, n: &BigInt, keys: &Keys) -> Result<Value, String> {
        if matches!(self.kind, Kind::Key) {
            return keys
                .get(n)
                .cloned()
                .map(Value::String)
                .ok_or_else(|| "missing output key".into());
        }
        self.check(n)?;
        match &self.kind {
            Kind::Boolean => Ok(Value::Bool(n.is_one())),
            Kind::Choice(names) => {
                let name = n
                    .to_usize()
                    .and_then(|i| names.get(i))
                    .ok_or("unknown output choice")?;
                Ok(Value::String(name.clone()))
            }
            Kind::Decimal(scale) => {
                let mut s = n.to_string();
                let pad = (scale + 1).saturating_sub(s.len());
                if pad > 0 {
                    let mut out = String::new();
                    out.try_reserve_exact(scale + 2)
                        .map_err(|_| "invalid decimal precision")?;
                    out.extend(std::iter::repeat_n('0', pad));
                    out.push_str(&s);
                    s = out;
                }
                s.insert(s.len() - scale, '.');
                Ok(Value::String(s))
            }
            _ => number(n),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn raw(s: &str) -> &RawValue {
        serde_json::from_str(s).unwrap()
    }
    #[test]
    fn exact_numerals() {
        for s in ["1.20", "120e-2", "0.120e1"] {
            assert_eq!(numeric(raw(s), 2).unwrap(), BigInt::from(120));
        }
        for s in ["1.2", "1.200", "120", "-1.20", "true", "{}", "1e100001"] {
            assert!(numeric(raw(s), 2).is_err());
        }
        let huge = "123456789012345678901234567890";
        assert_eq!(
            number(&natural(raw(huge)).unwrap()).unwrap().to_string(),
            huge
        );
        assert!(natural(raw("1.0")).is_err());
        assert_eq!(natural(raw("-0")).unwrap(), BigInt::zero());
    }

    fn domain(s: &str) -> Domain {
        serde_json::from_str::<Descriptor>(s)
            .unwrap()
            .bind()
            .unwrap()
    }

    #[test]
    fn boundary_types_round_trip_exactly() {
        let boolean = domain(r#"{"kind":"bool","lo":"0","hi":"1"}"#);
        let count = domain(r#"{"kind":"int","lo":"0","hi":"1"}"#);
        let instant = domain(r#"{"kind":"instant","lo":"0","hi":"9223372036854775807"}"#);
        let choice = domain(r#"{"kind":"choice","lo":"0","hi":"1","names":["Yes","No"]}"#);
        let money = domain(r#"{"kind":"decimal","lo":"1","hi":"500","scale":2}"#);
        let mut keys = Keys::new();
        for (ty, source, want) in [
            (&boolean, "true", "true"),
            (&boolean, "0", "false"),
            (&count, "1", "1"),
            (&instant, "9223372036854775807", "9223372036854775807"),
            (&choice, r#""Yes""#, r#""Yes""#),
            (&money, r#""000.01""#, r#""0.01""#),
            (&money, "50e-2", r#""0.50""#),
            (&money, "5.00", r#""5.00""#),
        ] {
            let n = ty.decode(raw(source), &mut keys).unwrap();
            assert_eq!(ty.encode(&n, &keys).unwrap().to_string(), want);
        }
        for (ty, source) in [
            (&count, "true"),
            (&instant, "9223372036854775808"),
            (&boolean, "2"),
            (&choice, r#""yes""#),
            (&choice, "0"),
            (&money, "0.00"),
            (&money, "5.01"),
            (&money, r#""1""#),
            (&money, r#""1.2""#),
            (&money, r#""1e-2""#),
            (&money, r#""1.20x""#),
            (&money, r#""-1.20""#),
            (&money, r#""1_1.20""#),
        ] {
            assert!(ty.decode(raw(source), &mut keys).is_err(), "{source}");
        }
    }

    #[test]
    fn key_value_uses_both_quotes_and_ascii_only() {
        let key = domain(r#"{"kind":"key"}"#);
        let mut keys = Keys::new();
        let id = key.decode(raw(r#""A""#), &mut keys).unwrap();
        assert_eq!(id, BigInt::from(((128 + 34) * 128 + 65) * 128 + 34));
        let escaped = key.decode(raw(r#""\u0041""#), &mut keys).unwrap();
        assert_eq!(escaped, id);
        assert_eq!(keys.len(), 1);
        assert_eq!(key.encode(&id, &keys).unwrap(), "A");
        assert!(key.encode(&id, &Keys::new()).is_err());
        for s in [r#""""#, r#""a b""#, r#""é""#, r#""a/b""#, r#""a\"b""#, "0"] {
            assert!(key.decode(raw(s), &mut keys).is_err(), "{s}");
        }
        assert!(key.decode(raw(r#""A_2.@-""#), &mut keys).is_ok());
    }

    #[test]
    fn reject_invalid_descriptors() {
        for desc in [
            r#"{"kind":"bool","lo":"0","hi":"2"}"#,
            r#"{"kind":"key","lo":"0"}"#,
            r#"{"kind":"choice","lo":"0","hi":"1","names":["Yes","Yes"]}"#,
            r#"{"kind":"choice","lo":"0","hi":"2","names":["Yes","No"]}"#,
            r#"{"kind":"decimal","lo":"0","hi":"500","scale":0}"#,
            r#"{"kind":"decimal","lo":"0","hi":"500","scale":100001}"#,
            r#"{"kind":"instant","lo":"0","hi":"9223372036854775808"}"#,
            r#"{"kind":"int","lo":"11","hi":"10"}"#,
        ] {
            let parsed = serde_json::from_str::<Descriptor>(desc).map_err(|e| e.to_string());
            assert!(parsed.and_then(Descriptor::bind).is_err(), "{desc}");
        }
    }
}
