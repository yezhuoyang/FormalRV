#!/usr/bin/env python3
"""regenerate_canonical.py — regenerate `.qec`/`.sysprog` listings with canonical spelling, under
the contract of `docs/design/SYMBOLIC_ARITHMETIC_PLAN.md` §2.8.

  THE RULE.  A listing is regenerated only when
    (1) it is derived from a `.qppm` sibling by the compiler (hand-written listings are left alone),
    (2) no Lean module binds it (per `scripts/surveys/inventory_artifact_bindings.py`, whose JSON report
        this script reads), or the caller passes `--include-bound` after rebuilding the lanes, and
    (3) the compiler reproduces the shipped bytes with the flag OFF, so the only change is the
        canonical spelling that `canon_eval` covers (a listing the compiler no longer reproduces
        would import unrelated compiler changes, which no theorem of the plan covers).
  Everything else is reported, never guessed.

  USAGE.  python scripts/rewriters/regenerate_canonical.py [--apply] [--include-bound] [--only NAME ...]
          [--bindings compiler/_scratch/expr_sizes/bindings_<date>.json]
  Without `--apply` it only reports what it would do.  Requires the compiler built
  (`compiler/_build/default/bin/main.exe`) and `lake build nexpr_canon`.
"""
from __future__ import annotations

import argparse
import glob
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))  # scripts/, home of program_sources
from program_sources import is_stage_folder, iter_programs, read_program_bytes, write_program

REPO = Path(__file__).resolve().parent.parent.parent
QPPMC = REPO / "compiler" / "_build" / "default" / "bin" / "main.exe"
ROOT = REPO / "FormalRV" / "Examples"


TIMEOUT = 600
PROGRESSIVE = True


def _row(rows, rel, status, note):
    rows.append((rel, status, note))
    if PROGRESSIVE:
        print(f"{status:18s} {rel}  ({note})", flush=True)


def run(args: list[str]) -> subprocess.CompletedProcess | None:
    try:
        return subprocess.run(args, cwd=REPO, capture_output=True, text=True, encoding="utf-8",
                              errors="replace", timeout=TIMEOUT)
    except subprocess.TimeoutExpired:
        return None


def lower(kind: str, qppm: Path, out: Path, canon: bool) -> bool:
    cmd = [str(QPPMC), kind, qppm.relative_to(REPO).as_posix()]
    # The pass is always on (2026-09-24: the `--no-canon` switch is gone); `canon` is kept in
    # the signature for the callers and ignored.
    cmd += ["-o", out.relative_to(REPO).as_posix() if out.is_relative_to(REPO) else str(out)]
    r = run(cmd)
    return r is not None and r.returncode == 0 and out.exists()


def write_with_retry(p: Path, data: bytes, tries: int = 6) -> bool:
    """Windows: a file another process reads (a Lean build, an IDE) refuses the write with
    EINVAL/EACCES; wait and retry a few times, then report instead of crashing the pass."""
    import time
    for i in range(tries):
        try:
            if is_stage_folder(p):  # keep the folder form: re-split and swap in (program_sources.py)
                write_program(p, data.decode('utf-8'), newline='')
            else:
                p.write_bytes(data)
            return True
        except OSError:
            time.sleep(5 * (i + 1))
    return False


def longest_line(p: Path) -> int:
    best = 0
    for line in read_program_bytes(p).split(b"\n"):
        best = max(best, len(line.rstrip(b"\r\n")))
    return best


def stage_size(p: Path) -> int:
    """Bytes of a program stage: a stage folder's joined text, or the file's size."""
    return len(read_program_bytes(p)) if is_stage_folder(p) else p.stat().st_size


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--apply", action="store_true")
    ap.add_argument("--include-bound", action="store_true")
    ap.add_argument("--only", nargs="*", default=None, help="qppm basenames to consider")
    ap.add_argument("--bindings", default=None)
    ap.add_argument("--max-bytes", type=int, default=60_000_000, help="skip shipped listings larger than this")
    ap.add_argument("--kinds", nargs="*", default=["qec", "sys"], help="which listings: qec, sys")
    ap.add_argument("--timeout", type=int, default=600, help="seconds per lowering; a unit past it is reported, not guessed")
    ap.add_argument("--skip-sys-over", type=int, default=20_000_000,
                    help="skip a unit whose shipped .sysprog exceeds this size: its lowering (R1 and R2 run together) is too slow")
    args = ap.parse_args()
    global TIMEOUT
    TIMEOUT = args.timeout

    bpath = Path(args.bindings) if args.bindings else max(glob.glob(str(REPO / "compiler" / "_scratch" / "expr_sizes" / "bindings_*.json")))
    inv = json.load(open(bpath, encoding="utf-8"))
    bound = {r["artifact"]: r["bindings"] for r in inv["artifacts"]}

    rows = []
    for qppm in iter_programs(ROOT, "*.qppm"):
        if args.only and qppm.name not in args.only:
            continue
        if "Bad" in qppm.name:
            continue
        sib = qppm.with_suffix(".sysprog")
        if sib.exists() and stage_size(sib) > args.skip_sys_over:
            _row(rows, qppm.relative_to(REPO).as_posix(), "skipped", f"sibling .sysprog {stage_size(sib):,} bytes: lowering too slow")
            continue
        for kind, ext in (("qec", ".qec"), ("sys", ".sysprog")):
            if kind not in args.kinds:
                continue
            shipped = qppm.with_suffix(ext)
            rel = shipped.relative_to(REPO).as_posix()
            if not shipped.exists():
                continue
            nb = bound.get(rel, 0)
            if nb and not args.include_bound:
                _row(rows, rel, "bound", f"{nb} binding lines; rebuild the lane and pass --include-bound")
                continue
            if stage_size(shipped) > args.max_bytes:
                _row(rows, rel, "skipped", f"{stage_size(shipped):,} bytes over --max-bytes")
                continue
            with tempfile.TemporaryDirectory() as td:
                tmp = Path(td) / shipped.name
                if not lower(kind, qppm, tmp, canon=False):
                    _row(rows, rel, "refused", "the compiler refused the unit")
                    continue
                if tmp.read_bytes() != read_program_bytes(shipped):
                    _row(rows, rel, "not reproducible", "flag-off output differs from the shipped bytes")
                    continue
                before = longest_line(shipped)
                if not args.apply:
                    _row(rows, rel, "would regenerate", f"longest line {before:,}")
                    continue
                tmpc = Path(td) / ("canon_" + shipped.name)
                if not lower(kind, qppm, tmpc, canon=True):
                    _row(rows, rel, "refused", "the compiler refused the unit under --canon")
                    continue
                new_bytes = tmpc.read_bytes()
                if new_bytes == read_program_bytes(shipped):
                    _row(rows, rel, "already canonical", f"longest line {before:,}")
                    continue
                if not write_with_retry(shipped, new_bytes):
                    _row(rows, rel, "locked", "another process holds the file; rerun --only on it")
                    continue
                _row(rows, rel, "regenerated", f"longest line {before:,} -> {longest_line(shipped):,}")

    if not PROGRESSIVE:
        for rel, status, note in rows:
            print(f"{status:18s} {rel}  ({note})", flush=True)
    from collections import Counter
    c = Counter(s for _, s, _ in rows)
    print("summary: " + ", ".join(f"{k} {v}" for k, v in sorted(c.items())))
    return 0


if __name__ == "__main__":
    sys.exit(main())
