#!/usr/bin/env python3
"""Kernel-check a bounded public-byte vectored file recording."""
import argparse
import hashlib
from itertools import zip_longest
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LIMIT = 65536


def unique(pairs):
    data = dict(pairs)
    if len(data) != len(pairs):
        raise ValueError("duplicate field")
    return data


def only_int(_):
    raise ValueError("expected an integer")


def fields(value, expected):
    if not isinstance(value, dict) or value.keys() != expected:
        raise ValueError(f"expected fields {sorted(expected)}")


def octets(text, limit):
    if (not isinstance(text, str) or len(text) > 2 * limit
            or len(text) % 2 or not re.fullmatch("[0-9a-fA-F]*", text)):
        raise ValueError(f"expected at most {limit} hex bytes")
    return bytes.fromhex(text)


def decode(raw):
    if len(raw) > LIMIT:
        raise ValueError("record exceeds 64 KiB")
    t = json.loads(raw.decode("utf-8"), object_pairs_hook=unique,
                   parse_float=only_int, parse_constant=only_int)
    fields(t, {"schema", "payload", "file", "writes", "reads"})
    if t["schema"] != "vectored-v1":
        raise ValueError("expected vectored-v1")
    t["payload"] = octets(t["payload"], 2048)
    t["file"] = octets(t["file"], 4096)
    for phase in ("writes", "reads"):
        calls = t[phase]
        if not isinstance(calls, list) or len(calls) > 16:
            raise ValueError(f"expected at most 16 {phase}")
        size = 0
        for call in calls:
            fields(call, {"offset", "count", "buffers"})
            for key in ("offset", "count"):
                if type(call[key]) is not int or not 0 <= call[key] < 65536:
                    raise ValueError(f"expected unsigned 16-bit {key}")
            vectors = call["buffers"]
            if not isinstance(vectors, list) or not 1 <= len(vectors) <= 16:
                raise ValueError("expected 1 to 16 buffers per call")
            call["buffers"] = [octets(v, 4096) for v in vectors]
            size += sum(map(len, call["buffers"]))
        if size > 6144:
            raise ValueError(f"{phase} exceed 6144 vector bytes")
    return t


def image(call):
    return b"".join(call["buffers"])


def gathered(calls):
    return b"".join(image(c)[:c["count"]] for c in calls)


def diagnose(t, frame):
    """Propose the first bad stage. The kernel separately decides the full check."""
    for phase, source in (("write", frame), ("read", t["file"])):
        moved = bytearray()
        for i, call in enumerate(t[phase + "s"]):
            offset, count, data = call["offset"], call["count"], image(call)
            if offset != len(moved):
                return dict(reason=phase + "_offset", call=i)
            if phase == "write":
                if not 0 < count <= len(data):
                    return dict(reason="write_count", call=i)
                if data != source[offset:offset + len(data)]:
                    return dict(reason="write_bytes", call=i)
            else:
                if not data or count != min(len(data), len(source) - offset):
                    return dict(reason="read_count", call=i)
                if data[:count] != source[offset:offset + count]:
                    return dict(reason="read_bytes", call=i)
                if data[count:] != b"\xa5" * (len(data) - count):
                    return dict(reason="read_tail", call=i)
            moved += data[:count]
        if len(moved) != len(source):
            return dict(reason=phase + "_incomplete")
        if phase == "write" and moved != t["file"]:
            return dict(reason="file_bytes")
    return dict(reason="ok")


def measure(t):
    frame = len(t["payload"]).to_bytes(2, "big") + t["payload"]
    changed = [(i, a, b) for i, (a, b) in enumerate(zip_longest(frame, t["file"])) if a != b]
    result = diagnose(t, frame)
    result.update(accepted=result["reason"] == "ok", payloadBytes=len(t["payload"]), fileBytes=len(t["file"]),
                  writeCounts=[c["count"] for c in t["writes"]], readCounts=[c["count"] for c in t["reads"]],
                  unusedReadBytes=sum(max(0, len(image(c)) - c["count"]) for c in t["reads"]),
                  fileDifferences=len(changed))
    if changed:
        result["firstFileDifference"], result["expectedByte"], result["actualByte"] = changed[0]
    return result


def literal(data, indent=4):
    if len(data) <= 16:
        return str(list(data))
    pad = "\n" + " " * indent
    rows = [str(list(data[i:i+16])) for i in range(0, len(data), 16)]
    return "List.flatten [" + pad + ("," + pad).join(rows) + "]"


def events(calls):
    records = []
    for call in calls:
        buffers = ",\n      ".join(literal(b, 8) for b in call["buffers"])
        records.append(f"⟨{call['offset']}, {call['count']}, [\n      {buffers}]⟩")
    return "[\n    " + ",\n    ".join(records) + "]" if records else "[]"


def option(octet):
    return "none" if octet is None else f"some {octet}"


def render(raw):
    t = decode(raw)
    m = measure(t)
    # Only validated integers, bytes and a fixed-width digest enter Lean source.
    source = f"""import MlKem.Vectored
-- input-sha256 {hashlib.sha256(raw).hexdigest()}
namespace VectoredReplay
open MlKem.Vectored
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

def sample : Trace := {{
  payload := {literal(t['payload'])}
  file := {literal(t['file'])}
  writes := {events(t['writes'])}
  reads := {events(t['reads'])}
}}

theorem measurements :
    sample.payload.length = {m['payloadBytes']} ∧ sample.file.length = {m['fileBytes']} ∧
    sample.writes.map Call.count = {m['writeCounts']} ∧ sample.reads.map Call.count = {m['readCounts']} ∧
    (sample.reads.map (fun c => c.image.length - c.count)).sum = {m['unusedReadBytes']} ∧
    differences (frame sample.payload) sample.file = {m['fileDifferences']} := by decide +kernel

"""
    if m["accepted"]:
        source += """theorem checked : check sample = true := by decide +kernel
theorem result : Lossless sample := MlKem.Vectored.sound checked
"""
    else:
        source += """theorem rejected : check sample = false := by decide +kernel
theorem refusal : ¬Lossless sample := by
  intro h
  have pass := MlKem.Vectored.complete h
  rw [rejected] at pass
  contradiction
"""
        if "call" in m:
            write = m["reason"].startswith("write_")
            direction = "write" if write else "read"
            origin = "(frame sample.payload)" if write else "sample.file"
            source += f"""
theorem failedCall :
    let offset := moved (sample.{direction}s.take {m['call']})
    sample.{direction}s[{m['call']}]!.allowed .{direction} offset ({origin}.drop offset) = false := by
  decide +kernel
"""
        if "firstFileDifference" in m:
            i = m["firstFileDifference"]
            source += f"""
theorem first :
    (frame sample.payload).take {i} = sample.file.take {i} ∧
    (frame sample.payload)[{i}]? = {option(m['expectedByte'])} ∧
    sample.file[{i}]? = {option(m['actualByte'])} := by decide +kernel
"""
            if gathered(t["writes"]) == t["file"] == gathered(t["reads"]):
                source += f"""
theorem sameCopies :
    gather sample.writes = sample.file ∧ gather sample.reads = sample.file := by decide +kernel

theorem changedRead :
    (gather sample.reads)[{i}]? ≠ (frame sample.payload)[{i}]? := by
  rw [sameCopies.2, first.2.1, first.2.2]
  decide
"""
    return (source + "end VectoredReplay\n").encode(), m


def main():
    cli = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    cli.add_argument("input", type=Path)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--write", type=Path, help="create a new replay certificate")
    mode.add_argument("--verify", type=Path, help="compare with a supplied certificate and recheck")
    args = cli.parse_args()
    try:
        with args.input.open("rb") as fp:
            source, metrics = render(fp.read(LIMIT + 1))
        if args.verify:
            with args.verify.open("rb") as fp:
                if fp.read(len(source) + 1) != source:
                    raise ValueError("certificate mismatch")
        subprocess.run(["lake", "env", "lean", "--trust=0", "-s64000", "-DwarningAsError=true", "--stdin"],
                       cwd=ROOT, input=source, check=True, stdout=sys.stderr,
                       env=dict(os.environ, LEAN_NUM_THREADS="4"))
        if args.write:
            with args.write.open("xb") as fp:
                fp.write(source)
        print(json.dumps(metrics, sort_keys=True))
        return int(not metrics["accepted"])
    except (OSError, ValueError, RecursionError, subprocess.CalledProcessError) as exc:
        print(exc, file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
