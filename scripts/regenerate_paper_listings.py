#!/usr/bin/env python3
"""regenerate_paper_listings.py: one command that regenerates the three paper `.sysprog`
listings with the staged `.qec -> .sysprog` compiler (docs/design/QEC_TO_SYS_PASSES.md).

  python scripts/regenerate_paper_listings.py [--out DIR] [--papers GE2021,Gidney2025,CainXu2026]
                                              [--exe PATH] [--dump]

Each paper's installed `.qec` stage folder is compiled with the machine, system spec,
maintenance mode and optional passes listed in PAPERS below. Every check of the chain runs inside
the compile, and a refusal fails that paper: C2, C4, K4-K6, C6 capacity, and the listing checks
L1-L3. Each paper writes into DIR/<paper>/:
  - `<paper>.sysprog`, the listing, as one file;
  - `out.txt` and `err.txt`, the checker report and the phase timings;
  - with `--dump`, `<paper>.dump` for `compiler/tools/sysc_listing_replay` (the C6 dependence and
    span checks and the mutation controls run from it).

Nothing is installed. Replacing an artifact under FormalRV/Audit needs the owner's agreement, and a
program stage is written as a folder through `scripts/program_sources.py`, never by this script.

The compiler runs with SYSC_CLEAN_MEMO=1. That memo of exact simplification is byte-identical on
the corpus and on the GE2021 listing, and makes Gidney2025's P6 about four times faster.
On Windows the compiler is copied with a 4 GiB stack reserve: CainXu2026's LP24 encoder exceeds
the default 32 MB, and Windows offers no other knob for a native stack.

The inputs and options are the lanes' current choices (2026-10-02); change PAPERS when a lane changes
them, so the command stays the one that produced the reported figures.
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

GE_OPTS = ("pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,"
           "trip-clocks,round-major,peel-first,actual-services,layered-rounds,pack-loops,late-items")

PAPERS = {
    "GE2021": {
        "qec": "FormalRV/Audit/GidneyEkera2021/GE2021.qec",
        # the paper point (Resource/Reports/PaperPoint, owner decisions 2026-10-07 and 2026-10-15): the
        # title-estimate machine, contracts derived from it (no system spec), the 23 options of the gap
        # study plus distance-loops and call-ranges (F74, F81), without which the VM cannot walk the
        # inverse QFT; the listing at the paper root is this recipe's (md5 recorded in PaperPoint)
        # the machine of the seven-audit standard (owner, 2026-11-10): the title-estimate machine with the
        # standard's decoder latency (Resource/Inputs/Standard/README.md)
        "machine": "FormalRV/Audit/GidneyEkera2021/Resource/Inputs/Standard/GE2021.machine",
        "maintenance": "background",
        # reserve-maintenance (F42): user decision 2026-10-05; min-arms: F41; derive-decoders: F44, needs
        # decoder_window_rounds in the machine file (user decision 2026-10-06: 10)
        "opts": GE_OPTS + ",adaptive-pitch,independent-trips,presence-split,dyadic-clocks,min-arms,reserve-maintenance,"
                "derive-decoders,local-rounds,derive-contracts,distance-loops,call-ranges",
        "point": "FormalRV/Audit/GidneyEkera2021/Resource/Inputs/RuntimeGap/execution.inputs",
    },
    "Gidney2025": {
        "qec": "FormalRV/Audit/Gidney2025/Gidney2025.qec",
        "machine": "FormalRV/Audit/Gidney2025/Resource/Inputs/Paper/paper.machine",
        "spec": "FormalRV/Audit/Gidney2025/Resource/Inputs/Paper/gadgets.sysspec",
        "maintenance": "background",
        "opts": "pack-calls,unroll-small,pipeline-loops,peel-first,presence-split,dyadic-clocks,min-arms,fan-ladders,derive-decoders,reserve-maintenance,local-rounds",  # local-rounds: the Gidney2025 owner's user decision 2026-10-06 (Python VM exemption and Lean judgement open); reserve-maintenance (F42, F57): the Gidney2025 owner's user decision 2026-10-06; S3 passes, min-arms (F41), fan-ladders: user decisions 2026-10-05; derive-decoders (F44): 2026-10-06, window 10
    },
    "CainXu2026": {
        "qec": "FormalRV/Audit/CainXu2026/CainXu2026.qec",
        # the machine and system contracts of the seven-audit standard (owner, 2026-11-10;
        # Resource/System/Standard/README.md); System/Full holds those before it
        "machine": "FormalRV/Audit/CainXu2026/Resource/System/Standard/CainXu2026.machine",
        "spec": "FormalRV/Audit/CainXu2026/Resource/System/Standard/CainXu2026.sysspec",
        "maintenance": "background",
        # owner decisions: GE2021's optional pass set (2026-10-03), plus the two scheduler
        # passes GE2021 now uses (2026-10-04)
        # fan-ladders: S4; presence-split, dyadic-clocks: S3; min-arms: F41 (all 2026-10-05)
        "opts": GE_OPTS + ",adaptive-pitch,independent-trips,fan-ladders,presence-split,dyadic-clocks,min-arms,reserve-maintenance,factory-holds,distance-loops,call-ranges",  # reserve-maintenance (F42, F57): user decision 2026-10-06; distance-loops, call-ranges: the inverse transform by distance and its caller's loop as ranges (2026-10-12)
        "point": "FormalRV/Audit/CainXu2026/Resource/System/Full/CainXu2026.paper_point.inputs",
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
        if cfg.get("spec"):  # a recipe with `derive-contracts` has none
            cmd += ["--system-spec", cfg["spec"]]
        cmd += ["-o", str(d / f"{name}.sysprog"), "--maintenance", cfg["maintenance"]]
        if cfg["opts"]:
            cmd += ["--opt", cfg["opts"]]
        # the paper point: decides what a symbolic check leaves open (the data register
        # against the machine's qubits, F31); Gidney2025 has no inputs file yet
        if cfg.get("point"):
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
