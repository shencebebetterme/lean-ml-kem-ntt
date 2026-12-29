#!/usr/bin/env python3
"""Record local Linux pwritev/preadv calls on two archived public byte strings."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PUBLIC_RECORDS = {
    "encoding2.json": "6a82abe54be0ab4ed2909fc01130bc9b503ea7fbe8cd64a60ba91304cdd2339c",
    "encoding3.json": "370bbbe158588176858ec45c94f5e20acd21d315e60997ef880ee1af0adaaadd",
}


def public(name):
    raw = (ROOT / "examples" / name).read_bytes()
    if hashlib.sha256(raw).hexdigest() != PUBLIC_RECORDS[name]:
        raise ValueError(f"unexpected source file: {name}")
    return bytes.fromhex(json.loads(raw)["public"])


def observe(offset, count, buffers):
    return dict(offset=offset, count=count, buffers=[v.hex() for v in buffers])


def short_write(fd, buffers, cut):
    # Limit this single-threaded capture process for one syscall on an empty
    # temporary file. Never raise the inherited limit or change the hard limit.
    before = resource.getrlimit(resource.RLIMIT_FSIZE)
    if before[0] != resource.RLIM_INFINITY and before[0] < sum(map(len, buffers)):
        raise RuntimeError("inherited file size limit is too small")
    try:
        resource.setrlimit(resource.RLIMIT_FSIZE, (cut, before[1]))
        count = os.pwritev(fd, buffers, 0)
    finally:
        resource.setrlimit(resource.RLIMIT_FSIZE, before)
    if count != cut or os.fstat(fd).st_size != cut:
        raise RuntimeError("expected a short write at the file size limit")
    return count


def resume(buffers, transferred, faulty):
    for i, view in enumerate(buffers):
        if transferred < len(view):
            # Inject an application error before the retry. Rebase the
            # remaining view one byte too early, preserving its length.
            shift = int(faulty)
            if transferred < shift:
                raise RuntimeError("retry must start inside a vector")
            return [view[transferred - shift:len(view) - shift], *buffers[i + 1:]]
        transferred -= len(view)
    raise RuntimeError("first call consumed all vectors")


def read_back(fd, size):
    offset, calls = 0, []
    while True:
        # Include empty vectors and an explicit EOF probe. Record the entire
        # destination, including bytes past each returned count.
        widths = (0, 1) if not offset else (0, 5) if offset == size else (127, 0, 192, 87, 4)
        buffers = [bytearray([0xa5]) * n for n in widths]
        count = os.preadv(fd, buffers, offset)
        calls.append(observe(offset, count, buffers))
        if count != min(sum(widths), size - offset):
            raise RuntimeError("unexpected regular-file read length")
        if not count:
            return calls
        offset += count


def record(payload, cut, faulty=False):
    data = memoryview(payload)
    header = len(data).to_bytes(2, "big")
    vectors = [header, data[:256], data[256:256], data[256:512], data[512:-32], data[-32:]]
    with tempfile.TemporaryFile() as tmp:
        fd = tmp.fileno()
        count = short_write(fd, vectors, cut)
        retry = resume(vectors, count, faulty)
        copied = os.pwritev(fd, retry, count)
        writes = [observe(0, count, vectors), observe(count, copied, retry)]
        size = os.fstat(fd).st_size
        if size != len(header) + len(payload) or count + copied != size:
            raise RuntimeError("unexpected file size after retry")
        stored = os.pread(fd, size + 1, 0)
        reads = read_back(fd, size)
    if len(stored) != size or (stored == header + payload) == faulty:
        raise RuntimeError("unexpected file contents")
    return dict(schema="vectored-v1", payload=payload.hex(), writes=writes, file=stored.hex(), reads=reads)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("out", type=Path, help="new or empty recording directory")
    out = cli.parse_args().out
    out.mkdir(parents=True, exist_ok=True)
    if out.is_symlink() or any(out.iterdir()):
        cli.error("expected a new or empty recording directory")
    short, long = map(public, PUBLIC_RECORDS)
    observations = {
        "body": record(short, 743),
        "header": record(long, 1),
        "retry": record(short, 743, faulty=True),
    }
    for name, trace in observations.items():
        with (out / f"{name}.json").open("x", encoding="ascii", newline="\n") as fp:
            print(json.dumps(trace, sort_keys=True, indent=2), file=fp)


if __name__ == "__main__":
    main()
