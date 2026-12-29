"""Regenerate public packing records after scripts/keys.py builds both clients."""
import json
import subprocess
from keys import LEAN, RUST, ROOT, compare, record, require, run, sample, short_set, unpack


def capture(c):
    rho, polys = sample(c)
    result = subprocess.check_output([LEAN, "--public-rows"], cwd=ROOT,
                                     input=record(c, rho, polys), text=True)
    case, data = result.split()
    words = list(map(int, data.split(",")))
    require(case == str(c.tc) and len(words) == c.k * 256 and all(0 <= x < 3329 for x in words),
            "unexpected pre-serialization rows")
    line, = run(RUST, f"{c.tc} {c.k} {(c.d+c.z).hex()}\n")
    public = unpack(line, c.tc, True)
    compare(public, c, "RustCrypto")
    return dict(case=c.tc, rows=[words[i:i+256] for i in range(0, len(words), 256)],
                rho=rho.hex(), public=public.hex())


def main():
    for c in short_set():
        result = capture(c)
        path = ROOT / "examples" / f"encoding{c.k}.json"
        require(path.read_bytes() == (json.dumps(result) + "\n").encode(), "stale " + str(path))
        print(f"tcId {c.tc}: matched {c.k} rows and {len(c.ek)} public bytes")


if __name__ == "__main__":
    main()
