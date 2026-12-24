import json
import os
import re
import shutil
import signal
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import BoundedSemaphore

from werkzeug.exceptions import BadRequest
from werkzeug.exceptions import RequestEntityTooLarge
from werkzeug.wrappers import Request
from werkzeug.wrappers import Response

ROOT = Path(__file__).resolve().parents[1]
COMPILER = Path(os.getenv("VOW_BIN", ROOT / ".lake/build/bin/playground")).resolve()
SLOTS = BoundedSemaphore(2)
MAX_OUTPUT = 1024 * 1024
TIMEOUT = 15


def reply(status, message, files=None):
    return Response(
        json.dumps({"output": message, "files": files or {}}),
        status=status,
        mimetype="application/json",
        headers={"Cache-Control": "no-store", "X-Content-Type-Options": "nosniff"},
    )


def compile_source(folder, action, name, source):
    (folder / name).write_text(source, encoding="utf-8")
    args = [COMPILER, action, name]
    # Limit the native checker and its solver children on the Linux host.
    if shutil.which("prlimit"):
        args = ["prlimit", "--as=469762048", f"--fsize={MAX_OUTPUT+1}", "--core=0", "--", *args]
    env = {"LANG": "C.UTF-8", "HOME": str(folder), "PATH": os.defpath}
    with (folder / "log").open("w+b") as log:
        process = subprocess.Popen(
            args,
            cwd=folder,
            env=env,
            stdin=subprocess.DEVNULL,
            stdout=log,
            stderr=subprocess.STDOUT,
            start_new_session=True,
        )
        try:
            process.wait(timeout=TIMEOUT)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            process.wait()
            return reply(
                504, "The check exceeded 15 seconds. Try a smaller example or use the CLI."
            )
        log.seek(0)
        data = log.read(MAX_OUTPUT + 1)
    paths = sorted((folder / "out").glob("*.lean")) if process.returncode == 0 else []
    if len(data) + sum(path.stat().st_size for path in paths) > MAX_OUTPUT:
        return reply(413, "Output exceeds 1 MiB. Build this file locally.")
    output = data.decode("utf-8", errors="replace").replace(str(folder), ".")
    if process.returncode and not (
        (process.returncode == 1 and output.startswith("error["))
        or (process.returncode == 3 and output.startswith("inconclusive["))
    ):
        return reply(500, "The compiler stopped unexpectedly. Try a smaller file or use the CLI.")
    files = {path.name: path.read_text(encoding="utf-8") for path in paths}
    return reply(422 if process.returncode else 200, output, files)


def handle(request):
    if request.path == "/api/health":
        return (
            reply(200, "Ready")
            if os.access(COMPILER, os.X_OK) and shutil.which("z3", path=os.defpath)
            else reply(503, "Compiler unavailable.")
        )
    # Fly terminates HTTPS before forwarding the request to the app.
    origin = request.headers.get("Origin")
    if origin not in (None, request.host_url.rstrip("/"), "https://" + request.host):
        return reply(403, "Use the Vowfox playground to check this file.")
    if request.method != "POST" or request.mimetype != "application/json":
        return reply(400, "Send a JSON POST request.")
    request.max_content_length = 96 * 1024
    try:
        body = request.get_json()
    except RequestEntityTooLarge:
        return reply(413, "Request too large.")
    except (BadRequest, RecursionError):
        return reply(400, "Invalid JSON.")
    if not isinstance(body, dict) or body.get("action") not in ("check", "preview"):
        return reply(400, "Choose check or preview.")
    source = body.get("source")
    name = body.get("name", "example.vow")
    if not isinstance(name, str) or not re.fullmatch(r"[a-zA-Z][a-zA-Z0-9_-]{0,62}\.vow", name):
        return reply(400, "Use a simple .vow filename.")
    if not isinstance(source, str) or not source.strip() or re.search(r"[\ud800-\udfff]", source):
        return reply(400, "Enter a Fox process first.")
    if len(source.encode()) > 32768:
        return reply(413, "Source exceeds 32 KiB. Try a smaller example or use the CLI.")
    if not SLOTS.acquire(blocking=False):
        return reply(429, "Both compiler slots are busy. Try again in a few seconds.")
    try:
        with TemporaryDirectory(prefix="vow-") as directory:
            return compile_source(Path(directory), body["action"], name, source)
    except OSError:
        return reply(503, "Cannot start the compiler. Check the server's VOW_BIN setting.")
    finally:
        SLOTS.release()


def with_api(fallback):
    def application(environ, start_response):
        request = Request(environ)
        if request.path in ("/api/compile", "/api/health"):
            return handle(request)(environ, start_response)
        return fallback(environ, start_response)

    return application
