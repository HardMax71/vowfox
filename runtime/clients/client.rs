use std::io::{self, BufRead, Write};
use std::path::PathBuf;
use vowfox::Vowfox;

fn main() -> io::Result<()> {
    let paths: Vec<_> = std::env::args_os().skip(1).map(PathBuf::from).collect();
    let mut policy = match paths.as_slice() {
        [exe, bundle] => Vowfox::open(exe, bundle)?,
        [exe, bundle, proof] => Vowfox::open_verified(exe, bundle, proof)?,
        _ => return Err(io::Error::other("expected executable bundle [proof]")),
    };
    let mut out = io::stdout().lock();
    for request in io::stdin().lock().lines() {
        let reply = policy.decide(&request?)?;
        writeln!(out, "{reply}")?;
        out.flush()?;
    }
    Ok(())
}
