"""A single caller per handle. Each decision takes and returns one UTF-8 JSON string."""
from contextlib import contextmanager
import ctypes as c
import os
import sys


@contextmanager
def policy(library, executable, bundle, proof=None):
    lib = c.CDLL(library)
    if proof is None:
        start, paths = lib.vowfox_open, (executable, bundle)
    else:
        start, paths = lib.vowfox_open_verified, (executable, bundle, proof)
    start.argtypes = [c.c_char_p] * len(paths)
    start.restype = c.c_void_p
    lib.vowfox_decide.argtypes = [c.c_void_p, c.c_char_p]
    lib.vowfox_decide.restype = c.c_char_p  # Copy the borrowed reply.
    lib.vowfox_close.argtypes = [c.c_void_p]
    lib.vowfox_close.restype = None
    encoded = [os.fsencode(p) for p in paths]
    if any(b"\0" in p for p in encoded):
        raise ValueError("NUL in a path")
    worker = start(*encoded)
    if not worker:
        raise OSError("Vowfox did not open the policy")

    def decide(request: str) -> str:
        if "\0" in request:
            raise ValueError("NUL in a C string")
        result = lib.vowfox_decide(worker, request.encode("utf-8"))
        if result is None:
            raise OSError("Vowfox call failed")
        return result.decode("utf-8")

    try:
        yield decide
    finally:
        lib.vowfox_close(worker)
        worker = None


if __name__ == "__main__":
    with policy(*sys.argv[1:]) as decide:
        for line in sys.stdin.buffer:
            request = line.decode("utf-8").removesuffix("\n").removesuffix("\r")
            sys.stdout.buffer.write((decide(request) + "\n").encode("utf-8"))
            sys.stdout.buffer.flush()
