//! Run one already checked Vowfox turn policy over a stream of JSON lines.
mod expr;
mod plan;
mod scalar;
mod turn;
mod wire;

#[cfg(test)]
mod tests;

use num_bigint::BigInt;
use plan::Plan;
use serde_json::json;
use std::collections::BTreeMap;
use std::io::{self, BufRead, Write};
use std::process::ExitCode;
use wire::Unique;

type Fields = Unique<String>;
type Values = BTreeMap<String, BigInt>;

fn serve(plan: &Plan, input: impl BufRead, mut output: impl Write) -> io::Result<ExitCode> {
    let mut status = ExitCode::SUCCESS;
    for line in input.split(b'\n') {
        let reply = match turn::decide(plan, &line?) {
            Ok(reply) => reply,
            Err(error) => {
                status = ExitCode::FAILURE;
                json!({"error":error})
            }
        };
        serde_json::to_writer(&mut output, &reply)?;
        output.write_all(b"\n")?;
        output.flush()?;
    }
    Ok(status)
}

fn run() -> Result<ExitCode, String> {
    const USAGE: &str = "Usage: vowfox-run PLAN.turn\nRead one JSON turn from stdin per line.";
    let mut args = std::env::args_os().skip(1);
    let path = args.next().ok_or(USAGE)?;
    if args.next().is_some() {
        return Err(USAGE.into());
    }
    if path == "--version" || path == "--help" {
        let mut out = io::stdout().lock();
        if path == "--version" {
            writeln!(
                out,
                "vowfox-run {} ({})",
                env!("CARGO_PKG_VERSION"),
                plan::FORMAT
            )
        } else {
            writeln!(out, "{USAGE}")
        }
        .and_then(|_| out.flush())
        .map_err(|e| e.to_string())?;
        return Ok(ExitCode::SUCCESS);
    }
    let bytes = std::fs::read(path).map_err(|e| format!("cannot read plan: {e}"))?;
    let plan = Plan::parse(&bytes).map_err(|e| format!("invalid plan: {e}"))?;
    drop(bytes);
    serve(&plan, io::stdin().lock(), io::stdout().lock()).map_err(|e| e.to_string())
}

fn main() -> ExitCode {
    match run() {
        Ok(status) => status,
        Err(e) => {
            let _ = writeln!(io::stderr().lock(), "vowfox-run: {e}");
            ExitCode::from(2)
        }
    }
}
