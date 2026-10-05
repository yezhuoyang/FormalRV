#!/usr/bin/env python3
"""measure_expr_sizes.py — the SIZE BASELINE for the symbolic-arithmetic plan.

  WHY THIS EXISTS.  `docs/design/SYMBOLIC_ARITHMETIC_PLAN.md` Phase 0 requires that every
  claim about artifact size be measured, before and after each emitter change, and never
  quoted from memory: the 2026-09-04 note "worst line 17,120, corpus 29 MB" was stale by
  2026-09-19 (a 2,599,742-character line had appeared).  This script is the measurement.

  WHAT IT MEASURES, per program artifact (`.prog`, `.qppm`, `.qec`, `.sysprog`):
    bytes, lines, the longest line (length, number, first 100 characters), how many lines
    exceed 1,000 characters, and the number of `+` characters on the longest line — a cheap
    proxy for the term count of the worst expression, which is what a normaliser changes.

  OUTPUT.  A JSON report under `compiler/_scratch/expr_sizes/` (disposable, per AGENTS.md)
  and a Markdown table of the worst artifacts on stdout.  Nothing under `FormalRV/` is written.

  USAGE.  python scripts/surveys/measure_expr_sizes.py [--roots DIR ...] [--top N] [--json PATH]
"""
from __future__ import annotations

import argparse
import datetime as _dt
import io
import json
import os
import sys
from pathlib import Path

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))  # scripts/, home of program_sources
from program_sources import is_stage_folder, read_program_bytes

REPO = Path(__file__).resolve().parent.parent.parent
DEFAULT_ROOTS = ["FormalRV/Audit", "FormalRV/Examples", "compiler/examples"]
EXTENSIONS = {".prog", ".qppm", ".qec", ".sysprog"}
LONG_LINE = 1000


def measure(path: Path) -> dict:
    data = read_program_bytes(path) if is_stage_folder(path) else None
    size = len(data) if data is not None else path.stat().st_size
    lines = 0
    longest = 0
    longest_no = 0
    longest_head = ""
    longest_plus = 0
    over = 0
    with (io.BytesIO(data) if data is not None else path.open("rb")) as fh:
        for no, raw in enumerate(fh, 1):
            line = raw.rstrip(b"\r\n")
            n = len(line)
            lines += 1
            if n > LONG_LINE:
                over += 1
            if n > longest:
                longest = n
                longest_no = no
                longest_head = line[:100].decode("utf-8", "replace")
                longest_plus = line.count(b"+")
    return {
        "path": path.relative_to(REPO).as_posix(),
        "layer": path.suffix.lstrip("."),
        "bytes": size,
        "lines": lines,
        "longest_line": longest,
        "longest_line_no": longest_no,
        "longest_line_plus": longest_plus,
        "longest_line_head": longest_head,
        "lines_over_1000": over,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--roots", nargs="*", default=DEFAULT_ROOTS)
    ap.add_argument("--top", type=int, default=25)
    ap.add_argument("--json", default=None, help="report path (default: compiler/_scratch/expr_sizes/<date>.json)")
    args = ap.parse_args()

    rows = []
    for root in args.roots:
        base = REPO / root
        if not base.exists():
            print(f"warning: root {root} does not exist", file=sys.stderr)
            continue
        for dirpath, dirnames, filenames in os.walk(base):
            dirnames[:] = [d for d in dirnames if not d.startswith("_build") and d != "_scratch"]
            stages = [d for d in dirnames if is_stage_folder(Path(dirpath) / d)]
            dirnames[:] = [d for d in dirnames if d not in stages]
            for fn in filenames + stages:
                p = Path(dirpath) / fn
                if p.suffix in EXTENSIONS:
                    rows.append(measure(p))

    rows.sort(key=lambda r: r["longest_line"], reverse=True)
    by_layer: dict[str, dict] = {}
    for r in rows:
        agg = by_layer.setdefault(r["layer"], {"files": 0, "bytes": 0, "lines_over_1000": 0, "worst": 0})
        agg["files"] += 1
        agg["bytes"] += r["bytes"]
        agg["lines_over_1000"] += r["lines_over_1000"]
        agg["worst"] = max(agg["worst"], r["longest_line"])

    stamp = _dt.date.today().isoformat()
    out = Path(args.json) if args.json else REPO / "compiler" / "_scratch" / "expr_sizes" / f"{stamp}.json"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps({"date": stamp, "roots": args.roots, "by_layer": by_layer, "files": rows}, indent=1), encoding="utf-8")

    print(f"# Expression size baseline, {stamp}\n")
    print("| layer | files | bytes | lines > 1000 chars | worst line |")
    print("|---|---:|---:|---:|---:|")
    for layer in ("prog", "qppm", "qec", "sysprog"):
        if layer in by_layer:
            a = by_layer[layer]
            print(f"| .{layer} | {a['files']} | {a['bytes']:,} | {a['lines_over_1000']:,} | {a['worst']:,} |")
    print(f"\n## Worst {args.top} artifacts by longest line\n")
    print("| longest line | `+` on it | bytes | artifact:line |")
    print("|---:|---:|---:|---|")
    for r in rows[: args.top]:
        print(f"| {r['longest_line']:,} | {r['longest_line_plus']:,} | {r['bytes']:,} | `{r['path']}:{r['longest_line_no']}` |")
    print(f"\nreport: {out.relative_to(REPO).as_posix()}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
