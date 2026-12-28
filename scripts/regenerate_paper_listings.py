#!/usr/bin/env python3
"""Compile the installed `.qec` stages of three audits to fresh `.sysprog` listings.

  python scripts/regenerate_paper_listings.py [--out DIR] [--papers GE2021,Gidney2025,CainXu2026]
                                              [--exe PATH] [--dump]

The staged compiler (docs/design/QEC_TO_SYS_PASSES.md) runs on each stage with the machine, system
contracts, parameter point and options of PAPERS below, which are those of the installed listing.  All
checks of the compiler run inside the compile, and a refusal fails that paper.  Each paper writes into
DIR/<paper>/:
  - `<paper>.sysprog`, the listing, as one file;
  - `out.txt` and `err.txt`, the checker report and the phase timings;
  - with `--dump`, `<paper>.dump`, the input of `compiler/tools/sysc_listing_replay`.

A fresh listing is a candidate, not a result: nothing is installed, and a figure is quoted only from a
listing that the resource VM has validated.  A program stage is written as a folder through
`scripts/program_sources.py`.

The compiler runs with SYSC_CLEAN_MEMO=1, a cache of exact simplifications that changes no byte of the
output.  On Windows it runs as a copy with a 4 GiB stack reserve, because the LP24 encoder of CainXu2026
exceeds the default of 32 MB.
"""
from __future__ import annotations

import argparse
import os
import shutil
import struct
import subprocess
import sys
import time
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
DEFAULT_EXE = REPO / "compiler" / "_build" / "default" / "bin" / "qec_sys_staged.exe"

# The options shared by GE2021 and CainXu2026.
GE_OPTS = ("pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,"
           "trip-clocks,round-major,peel-first,actual-services,layered-rounds,pack-loops,late-items")

AUDIT = "FormalRV/Audit/"

# `spec` gives authored system contracts; a recipe with the option `derive-contracts` has none.
PAPERS = {
    "GE2021": {
        "qec": AUDIT + "GidneyEkera2021/GE2021.qec",
        "machine": AUDIT + "GidneyEkera2021/Resource/Inputs/Standard/GE2021.machine",
        "maintenance": "background",
        "opts": GE_OPTS + ",adaptive-pitch,independent-trips,presence-split,dyadic-clocks,min-arms,reserve-maintenance,"
                "derive-decoders,local-rounds,derive-contracts,distance-loops,call-ranges",
        "point": AUDIT + "GidneyEkera2021/Resource/Inputs/RuntimeGap/execution.inputs",
    },
    "Gidney2025": {
        "qec": AUDIT + "Gidney2025/Resource/Inputs/Strict_q1054k_shares/Gidney2025.qec",
        "machine": AUDIT + "Gidney2025/Resource/Inputs/Standard/Gidney2025.machine",
        "maintenance": "background",
        "opts": ("pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,cat-checks,"
                 "route-rounds,trip-clocks,round-major,actual-services,layered-rounds,pack-loops,late-items,"
                 "min-arms,presence-split,dyadic-clocks,fan-ladders,derive-decoders,reserve-maintenance,"
                 "local-rounds,peel-first,program-room,stream-decodes,prompt-releases,frame-order,"
                 "heavy-route,cell-decode,late-prep,wide-loops,guard-windows,derive-contracts,"
                 "maintenance-routing=8000,maintenance-classical=20000"),
        "point": AUDIT + "Gidney2025/Resource/Inputs/Instance/rsa2048.inputs",
    },
    "CainXu2026": {
        "qec": AUDIT + "CainXu2026/CainXu2026.qec",
        "machine": AUDIT + "CainXu2026/Resource/System/Standard/CainXu2026.machine",
        "spec": AUDIT + "CainXu2026/Resource/System/Standard/CainXu2026.sysspec",
        "maintenance": "background",
        "opts": GE_OPTS + ",adaptive-pitch,independent-trips,fan-ladders,presence-split,dyadic-clocks,min-arms,"
                "reserve-maintenance,factory-holds,distance-loops,call-ranges",
        "point": AUDIT + "CainXu2026/Resource/System/Full/CainXu2026.paper_point.inputs",
    },
}


def big_stack_copy(src: Path, dst: Path) -> Path:
    """A copy of a PE32+ executable with a 4 GiB stack reserve (no code change)."""
    b = bytearray(src.read_bytes())
    pe = struct.unpack_from("<I", b, 0x3C)[0]
    opt = pe + 24
    if b[pe:pe + 4] != b"PE\0\0" or struct.unpack_from("<H", b, opt)[0] != 0x20B:
        shutil.copyfile(src, dst)
        return dst
    struct.pack_into("<Q", b, opt + 72, 4 * 1024 ** 3)
    dst.write_bytes(bytes(b))
    return dst


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--out", default=str(REPO / "compiler" / "_scratch" / f"paper-listings-{time.strftime('%Y%m%d')}"))
    ap.add_argument("--papers", default=",".join(PAPERS))
    ap.add_argument("--exe", default=str(DEFAULT_EXE))
    ap.add_argument("--dump", action="store_true", help="also write the listing dump for the replay tools")
    args = ap.parse_args()

    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    exe = Path(args.exe)
    if not exe.exists():
        print(f"no compiler at {exe}: build it with `dune build --root compiler bin/qec_sys_staged.exe`")
        return 2
    # a private copy: a rebuild of the shared tree must not replace the binary under a running compile
    run_exe = out / ("qec_sys_staged_bigstack.exe" if os.name == "nt" else "qec_sys_staged")
    if os.name == "nt":
        big_stack_copy(exe, run_exe)
    else:
        shutil.copyfile(exe, run_exe)
        run_exe.chmod(0o755)

    failed = []
    for name in [p for p in args.papers.split(",") if p]:
        cfg = PAPERS[name]
        d = out / name
        d.mkdir(exist_ok=True)
        cmd = [str(run_exe), cfg["qec"], "--machine", cfg["machine"]]
        if cfg.get("spec"):
            cmd += ["--system-spec", cfg["spec"]]
        cmd += ["-o", str(d / f"{name}.sysprog"), "--maintenance", cfg["maintenance"]]
        if cfg["opts"]:
            cmd += ["--opt", cfg["opts"]]
        # the point decides what a symbolic check leaves open, such as the data register's width
        cmd += ["--point", cfg["point"]]
        env = {**os.environ, "SYSC_CLEAN_MEMO": "1", "SYSC_PROFILE": "1"}
        if args.dump:
            env["SYSC_DUMP_LISTING"] = str(d / f"{name}.dump")
        print(f"{name}: compiling ({' '.join(cmd[1:])})", flush=True)
        t0 = time.time()
        with open(d / "out.txt", "w", encoding="utf-8") as fo, open(d / "err.txt", "w", encoding="utf-8") as fe:
            rc = subprocess.run(cmd, cwd=REPO, env=env, stdout=fo, stderr=fe).returncode
        dt = time.time() - t0
        last = (d / "err.txt").read_text(encoding="utf-8", errors="replace").strip().splitlines()[-1:]
        if rc == 0:
            print(f"{name}: done in {dt:.0f} s -> {d / (name + '.sysprog')}", flush=True)
        else:
            failed.append(name)
            print(f"{name}: REFUSED or failed (exit {rc}) after {dt:.0f} s: {last[0] if last else '?'}", flush=True)
    if failed:
        print("failed: " + ", ".join(failed))
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
