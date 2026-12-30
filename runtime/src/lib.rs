//! A persistent connection to the bundled Lean evaluator. Only framing lives here.
use std::ffi::{CStr, CString, c_char};
use std::io::{self, BufRead, BufReader, Write};
use std::os::fd::OwnedFd;
use std::os::unix::net::UnixStream;
use std::path::Path;
use std::process::{Child, ChildStdout, Command, Stdio};
use std::ptr;

pub struct Vowfox {
    child: Child,
    input: UnixStream,
    output: BufReader<ChildStdout>,
    failed: bool,
    reply: CString,
}

impl Vowfox {
    /// Start a local worker and wait until it has loaded the bundle.
    pub fn open(executable: &Path, bundle: &Path) -> io::Result<Self> {
        // An embedding C process may terminate on SIGPIPE. UnixStream
        // suppresses it per write without changing host signal handlers.
        let (input, reader) = UnixStream::pair()?;
        let mut child = Command::new(executable)
            .args(["run", "--ready"])
            .arg(bundle)
            .stdin(OwnedFd::from(reader))
            .stdout(Stdio::piped())
            .spawn()?;
        let mut worker = Self {
            input,
            output: BufReader::new(child.stdout.take().expect("piped stdout")),
            child,
            failed: false,
            reply: CString::default(),
        };
        if worker.receive()? != r#"{"ready":true}"# {
            return Err(io::Error::other("unexpected Vowfox greeting"));
        }
        Ok(worker)
    }

    fn receive(&mut self) -> io::Result<String> {
        let mut line = String::new();
        self.output.read_line(&mut line)?;
        if line.pop() != Some('\n') {
            return Err(io::Error::new(
                io::ErrorKind::UnexpectedEof,
                "incomplete Vowfox response",
            ));
        }
        Ok(line)
    }

    /// One UTF-8 JSON line in, one reply out. A protocol error is a JSON reply.
    /// After transport failure reopen the worker. Requests are never retried.
    pub fn decide(&mut self, request: &str) -> io::Result<String> {
        if self.failed {
            return Err(io::Error::new(
                io::ErrorKind::BrokenPipe,
                "Vowfox worker lost",
            ));
        }
        if request.contains(['\r', '\n', '\0']) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "expected one JSON line",
            ));
        }
        self.failed = true;
        self.input.write_all(request.as_bytes())?;
        self.input.write_all(b"\n")?;
        self.input.flush()?;
        let result = self.receive()?;
        self.failed = false;
        Ok(result)
    }
}

impl Drop for Vowfox {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// # Safety
/// Both paths must point to valid NUL-terminated UTF-8 strings or be null.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vowfox_open(exe: *const c_char, bundle: *const c_char) -> *mut Vowfox {
    if exe.is_null() || bundle.is_null() {
        return ptr::null_mut();
    }
    let (Ok(exe), Ok(bundle)) = (
        unsafe { CStr::from_ptr(exe) }.to_str(),
        unsafe { CStr::from_ptr(bundle) }.to_str(),
    ) else {
        return ptr::null_mut();
    };
    match Vowfox::open(Path::new(exe), Path::new(bundle)) {
        Ok(worker) => Box::into_raw(Box::new(worker)),
        Err(_) => ptr::null_mut(),
    }
}

/// # Safety
/// The caller must exclusively own the live handle and provide a valid
/// NUL-terminated input string independent of the handle. Copy the borrowed
/// reply before the next call or close. Null arguments return null.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vowfox_decide(
    worker: *mut Vowfox,
    request: *const c_char,
) -> *const c_char {
    if request.is_null() {
        return ptr::null();
    }
    let Some(worker) = (unsafe { worker.as_mut() }) else {
        return ptr::null();
    };
    let Ok(request) = (unsafe { CStr::from_ptr(request) }).to_str() else {
        return ptr::null();
    };
    let Ok(result) = worker.decide(request) else {
        return ptr::null();
    };
    let Ok(reply) = CString::new(result) else {
        return ptr::null();
    };
    worker.reply = reply;
    worker.reply.as_ptr()
}

/// # Safety
/// The pointer must be null or an exclusively held handle from vowfox_open.
/// A non-null handle becomes invalid immediately.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vowfox_close(worker: *mut Vowfox) {
    if !worker.is_null() {
        drop(unsafe { Box::from_raw(worker) });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn missing_executable() {
        assert!(Vowfox::open(Path::new("/no/such/vowfox"), Path::new("x")).is_err());
    }
    #[test]
    fn null_handles() {
        unsafe {
            assert!(vowfox_open(ptr::null(), c"/plan".as_ptr()).is_null());
            assert!(vowfox_decide(ptr::null_mut(), c"{}".as_ptr()).is_null());
            vowfox_close(ptr::null_mut());
        }
    }
}
