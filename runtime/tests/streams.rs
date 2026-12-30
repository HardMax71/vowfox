//! A broken output channel must not unwind or abort the host command.
#[cfg(target_os = "linux")]
#[test]
fn report_io_errors_without_panicking() {
    use std::{fs::File, process::Command};
    for arg in ["--version", "--help", "--invalid"] {
        let sink = || File::options().write(true).open("/dev/full").unwrap();
        let status = Command::new(env!("CARGO_BIN_EXE_vowfox-run"))
            .arg(arg)
            .stdout(sink())
            .stderr(sink())
            .status()
            .unwrap();
        assert_eq!(status.code(), Some(2), "{arg}");
    }
}
