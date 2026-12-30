//! Bind names and operators once, then evaluate Fox's arithmetic over integers.
use crate::{Fields, Values};
use num_bigint::{BigInt, Sign};
use num_traits::{One, Zero};
use serde_json::Value;

#[derive(Clone, Copy)]
enum Op {
    Add,
    Sub,
    Mul,
    Down,
    Up,
    HalfUp,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    Not,
}

impl Op {
    fn parse(name: &str) -> Result<Self, String> {
        Ok(match name {
            "+" => Self::Add,
            "-" => Self::Sub,
            "*" => Self::Mul,
            "round_down" => Self::Down,
            "round_up" => Self::Up,
            "round_half_up" => Self::HalfUp,
            "==" => Self::Eq,
            "!=" => Self::Ne,
            "<" => Self::Lt,
            "<=" => Self::Le,
            ">" => Self::Gt,
            ">=" => Self::Ge,
            "and" => Self::And,
            "or" => Self::Or,
            "not" => Self::Not,
            _ => return Err(format!("unknown operator {name}")),
        })
    }

    fn apply(self, a: BigInt, b: BigInt) -> Result<BigInt, String> {
        use Op::*;
        let bit = match self {
            Add => return Ok(a + b),
            Sub => return Ok(a - b),
            Mul => return Ok(a * b),
            Eq => a == b,
            Ne => a != b,
            Lt => a < b,
            Le => a <= b,
            Gt => a > b,
            Ge => a >= b,
            And => a.is_one() && b.is_one(),
            Or => a.is_one() || b.is_one(),
            Not => !a.is_one(),
            Down | Up | HalfUp => {
                if b.sign() != Sign::Plus {
                    return Err("nonpositive divisor".into());
                }
                // Rust's BigInt truncates towards zero. Round the magnitude
                // and restore the sign to match Fox.Decision.Rounding.
                let (sign, mut mag) = a.into_parts();
                let d = b.magnitude();
                match self {
                    Up => mag += d - 1u32,
                    HalfUp => mag += d / 2u32,
                    _ => {}
                }
                return Ok(BigInt::from_biguint(sign, mag / d));
            }
        };
        Ok(BigInt::from(bit))
    }
}

pub struct Expr(Node);

enum Node {
    Const(BigInt),
    State(String),
    Event(String),
    Choose(Box<[Expr; 3]>),
    Apply(Op, Box<[Expr; 2]>),
}

pub struct Scope<'a> {
    pub state: &'a Fields,
    pub event: &'a Fields,
}

impl Scope<'_> {
    pub fn bind(&self, raw: &Value) -> Result<Expr, String> {
        use Node::*;
        let items = raw.as_array().ok_or("expression array expected")?;
        let node = match items.as_slice() {
            [Value::String(op), Value::String(n)] if op == "i" => {
                if !n
                    .strip_prefix('-')
                    .unwrap_or(n)
                    .bytes()
                    .all(|d| d.is_ascii_digit())
                {
                    return Err("invalid integer constant".into());
                }
                Const(n.parse().map_err(|_| "invalid integer constant")?)
            }
            [Value::String(op), Value::Bool(b)] if op == "b" => Const(BigInt::from(*b)),
            [Value::String(op), Value::String(var)] if op == "v" => {
                if let Some(name) = var
                    .strip_prefix("state_")
                    .filter(|k| self.state.contains_key(*k))
                {
                    State(name.into())
                } else if let Some(name) = var
                    .strip_prefix("event_")
                    .filter(|k| self.event.contains_key(*k))
                {
                    Event(name.into())
                } else {
                    return Err(format!("unbound variable {var}"));
                }
            }
            [Value::String(op), test, left, right] if op == "?" => Choose(Box::new([
                self.bind(test)?,
                self.bind(left)?,
                self.bind(right)?,
            ])),
            [Value::String(op), a, b] => {
                Apply(Op::parse(op)?, Box::new([self.bind(a)?, self.bind(b)?]))
            }
            _ => return Err("malformed expression".into()),
        };
        Ok(Expr(node))
    }
}

impl Expr {
    pub fn eval(&self, state: &Values, event: &Values) -> Result<BigInt, String> {
        use Node::*;
        match &self.0 {
            Const(n) => Ok(n.clone()),
            State(k) => state
                .get(k)
                .cloned()
                .ok_or_else(|| format!("unknown state field {k}")),
            Event(k) => event
                .get(k)
                .cloned()
                .ok_or_else(|| format!("unknown event field {k}")),
            Choose(xs) => {
                let branch = if xs[0].holds(state, event)? { 1 } else { 2 };
                xs[branch].eval(state, event)
            }
            Apply(op, xs) => {
                let x = xs[0].eval(state, event)?;
                match op {
                    Op::And if !x.is_one() => Ok(BigInt::zero()),
                    Op::Or if x.is_one() => Ok(BigInt::one()),
                    Op::Not => Ok(BigInt::from(!x.is_one())),
                    _ => op.apply(x, xs[1].eval(state, event)?),
                }
            }
        }
    }

    pub fn holds(&self, state: &Values, event: &Values) -> Result<bool, String> {
        Ok(self.eval(state, event)?.is_one())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn rounding_is_signed_and_exact() {
        for (x, d, expected) in [
            (-21, 10, [-2, -3, -2]),
            (-25, 10, [-2, -3, -3]),
            (5, 2, [2, 3, 3]),
            (1, 3, [0, 1, 0]),
            (-2, 3, [0, -1, -1]),
            (0, 5, [0, 0, 0]),
            (6, 3, [2, 2, 2]),
        ] {
            for (op, want) in [Op::Down, Op::Up, Op::HalfUp].into_iter().zip(expected) {
                assert_eq!(op.apply(x.into(), d.into()).unwrap(), BigInt::from(want));
            }
        }
        assert!(Op::Down.apply(2.into(), 0.into()).is_err());
    }

    #[test]
    fn products_keep_all_digits() {
        let n: BigInt = BigInt::one() << 127;
        assert_eq!(Op::Mul.apply(n.clone(), n).unwrap(), BigInt::one() << 254);
    }

    #[test]
    fn comparisons_and_booleans_use_exactly_one_for_true() {
        let fields = Fields::default();
        let values = Values::new();
        let scope = Scope {
            state: &fields,
            event: &fields,
        };
        for (op, want) in [
            ("+", 3),
            ("-", 1),
            ("*", 2),
            ("==", 0),
            ("!=", 1),
            ("<", 0),
            ("<=", 0),
            (">", 1),
            (">=", 1),
            ("and", 0),
            ("or", 1),
            ("not", 1),
        ] {
            let expr = serde_json::json!([op, ["i", "2"], ["i", "1"]]);
            let got = scope.bind(&expr).unwrap().eval(&values, &values).unwrap();
            assert_eq!(got, BigInt::from(want), "{op}");
        }
        let expr = serde_json::json!(["?", ["i", "2"], ["i", "0"], ["i", "-5"]]);
        let got = scope.bind(&expr).unwrap().eval(&values, &values).unwrap();
        assert_eq!(got, BigInt::from(-5));
    }
}
