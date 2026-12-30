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

// Darwin can raise SIGPIPE on a disconnected socket pair despite the
// per-write flag. Set the option on our endpoint before spawning a child.
#[cfg(target_os = "macos")]
fn suppress_sigpipe(socket: &UnixStream) -> io::Result<()> {
    use std::os::fd::AsRawFd;
    let enabled: libc::c_int = 1;
    // SAFETY: socket remains live, and the option value is a C int with
    // the correct byte length for SO_NOSIGPIPE.
    let result = unsafe {
        libc::setsockopt(
            socket.as_raw_fd(),
            libc::SOL_SOCKET,
            libc::SO_NOSIGPIPE,
            (&raw const enabled).cast(),
            std::mem::size_of_val(&enabled) as libc::socklen_t,
        )
    };
    if result != 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}

impl Vowfox {
    /// Start a local worker and wait until it has loaded the bundle.
    pub fn open(executable: &Path, bundle: &Path) -> io::Result<Self> {
        Self::start(executable, bundle, None)
    }

    /// Check the exact bundle and its source certificate with Lean before
    /// serving. A failed proof or an ordinary greeting yields no handle.
    pub fn open_verified(executable: &Path, bundle: &Path, proof: &Path) -> io::Result<Self> {
        Self::start(executable, bundle, Some(proof))
    }

    fn start(executable: &Path, bundle: &Path, proof: Option<&Path>) -> io::Result<Self> {
        // Keep the host's signal handlers intact. Linux UnixStream writes
        // use MSG_NOSIGNAL. macOS also needs a socket option.
        let (input, reader) = UnixStream::pair()?;
        #[cfg(target_os = "macos")]
        suppress_sigpipe(&input)?;
        let mut command = Command::new(executable);
        command.args(["run", "--ready"]);
        let greeting = if let Some(cert) = proof {
            command.arg("--proof").arg(cert);
            r#"{"ready":true,"sourceCertified":true}"#
        } else {
            r#"{"ready":true}"#
        };
        let mut child = command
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
        if worker.receive()? != greeting {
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
    unsafe { open_paths(exe, bundle, None) }
}

/// # Safety
/// All three paths must point to valid NUL-terminated UTF-8 strings or be null.
/// A null certificate fails. It never requests an unchecked worker.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vowfox_open_verified(
    exe: *const c_char,
    bundle: *const c_char,
    proof: *const c_char,
) -> *mut Vowfox {
    unsafe { open_paths(exe, bundle, Some(proof)) }
}

unsafe fn open_paths(
    exe: *const c_char,
    bundle: *const c_char,
    proof: Option<*const c_char>,
) -> *mut Vowfox {
    let path = |p: *const c_char| {
        if p.is_null() {
            return None;
        }
        // SAFETY: the exported entry points require live NUL-terminated strings.
        unsafe { CStr::from_ptr(p) }.to_str().ok().map(Path::new)
    };
    let (Some(exe), Some(bundle)) = (path(exe), path(bundle)) else {
        return ptr::null_mut();
    };
    let proof = match proof {
        None => None,
        Some(p) => match path(p) {
            Some(p) => Some(p),
            None => return ptr::null_mut(),
        },
    };
    match Vowfox::start(exe, bundle, proof) {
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
/// The pointer must be null or an exclusively held handle from either opener.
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
            assert!(
                vowfox_open_verified(c"/exe".as_ptr(), c"/plan".as_ptr(), ptr::null()).is_null()
            );
            assert!(vowfox_decide(ptr::null_mut(), c"{}".as_ptr()).is_null());
            vowfox_close(ptr::null_mut());
        }
    }
}
