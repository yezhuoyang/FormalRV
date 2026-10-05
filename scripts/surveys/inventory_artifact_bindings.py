#!/usr/bin/env python3
"""inventory_artifact_bindings.py — WHO READS WHICH ARTIFACT, so a regeneration can be scoped.

  WHY THIS EXISTS.  `docs/design/SYMBOLIC_ARITHMETIC_PLAN.md` §2.8 (G2, G7) forbids
  regenerating an artifact that a proof binds to unless that lane is rebuilt green in the same
  change and its owner is told.  This script is the list of those bindings.  It is regenerated,
  never hand-maintained, because a hand-kept list rots on the first rename.

  WHAT IT FINDS.  Every `from "<path>.prog|.qppm|.qec|.sysprog"` in a Lean file under
  `FormalRV/` and `scripts/`, with the binder command on that line (`prog_def`, `prog_env`,
  `qppm_def`, …), grouped by artifact.  For each binding module it also records which
  text-pinning commands the module uses (`qppm_kernel_rfl`, `#sys_roundtrip`, `native_decide`,
  `#guard`), because those are the proofs a re-spelling can break even when values are kept.

  OUTPUT.  JSON under `compiler/_scratch/expr_sizes/` and a Markdown summary on stdout:
  artifacts with no binding (safe to regenerate first), and the most-bound artifacts.

  USAGE.  python scripts/surveys/inventory_artifact_bindings.py [--json PATH] [--top N]
"""
from __future__ import annotations

import argparse
import datetime as _dt
import json
import os
import re
import sys
from pathlib import Path

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))  # scripts/, home of program_sources
from program_sources import is_stage_folder

REPO = Path(__file__).resolve().parent.parent.parent
LEAN_ROOTS = ["FormalRV", "scripts"]
ARTIFACT_ROOTS = ["FormalRV/Audit", "FormalRV/Examples"]
EXTENSIONS = {".prog", ".qppm", ".qec", ".sysprog"}
FROM_RE = re.compile(r'from\s+"([^"]+\.(?:prog|qppm|qec|sysprog))"')
BINDER_RE = re.compile(r"^\s*([A-Za-z_#][A-Za-z0-9_'.#]*)")
PIN_TOKENS = ["qppm_kernel_rfl", "#sys_roundtrip", "#qec_roundtrip", "native_decide", "#guard", "#verify_clean"]


def lean_files():
    for root in LEAN_ROOTS:
        base = REPO / root
        for dirpath, dirnames, filenames in os.walk(base):
            dirnames[:] = [d for d in dirnames if not d.startswith(".") and d != "_build"]
            for fn in filenames:
                if fn.endswith(".lean"):
                    yield Path(dirpath) / fn


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--json", default=None)
    ap.add_argument("--top", type=int, default=20)
    args = ap.parse_args()

    bindings: dict[str, list[dict]] = {}
    module_pins: dict[str, list[str]] = {}
    for lf in lean_files():
        try:
            text = lf.read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue
        rel = lf.relative_to(REPO).as_posix()
        pins = [t for t in PIN_TOKENS if t in text]
        hit = False
        for no, line in enumerate(text.splitlines(), 1):
            for m in FROM_RE.finditer(line):
                hit = True
                art = m.group(1).replace("\\", "/")
                binder = BINDER_RE.match(line)
                bindings.setdefault(art, []).append({"module": rel, "line": no, "binder": binder.group(1) if binder else ""})
        if hit:
            module_pins[rel] = pins

    artifacts = []
    for root in ARTIFACT_ROOTS:
        base = REPO / root
        for dirpath, dirnames, filenames in os.walk(base):
            dirnames[:] = [d for d in dirnames if not d.startswith("_")]
            stages = [d for d in dirnames if is_stage_folder(Path(dirpath) / d)]
            dirnames[:] = [d for d in dirnames if d not in stages]
            for fn in filenames + stages:
                p = Path(dirpath) / fn
                if p.suffix in EXTENSIONS:
                    artifacts.append(p.relative_to(REPO).as_posix())
    artifacts.sort()

    rows = []
    for art in artifacts:
        bs = bindings.get(art, [])
        mods = sorted({b["module"] for b in bs})
        pinned = sorted({m for m in mods if module_pins.get(m)})
        rows.append({"artifact": art, "layer": Path(art).suffix.lstrip("."), "bindings": len(bs), "modules": mods, "pinned_modules": pinned})
    unknown = sorted(set(bindings) - set(artifacts))

    stamp = _dt.date.today().isoformat()
    out = Path(args.json) if args.json else REPO / "compiler" / "_scratch" / "expr_sizes" / f"bindings_{stamp}.json"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps({"date": stamp, "artifacts": rows, "bindings": bindings, "module_pins": module_pins, "bound_but_missing": unknown}, indent=1), encoding="utf-8")

    print(f"# Artifact binding inventory, {stamp}\n")
    print("| layer | artifacts | bound | unbound | binding lines | modules with text pins |")
    print("|---|---:|---:|---:|---:|---:|")
    for layer in ("prog", "qppm", "qec", "sysprog"):
        rs = [r for r in rows if r["layer"] == layer]
        if not rs:
            continue
        bound = [r for r in rs if r["bindings"]]
        print(f"| .{layer} | {len(rs)} | {len(bound)} | {len(rs) - len(bound)} | {sum(r['bindings'] for r in rs):,} | {len({m for r in rs for m in r['pinned_modules']})} |")
    print(f"\nbindings whose artifact path does not exist under the artifact roots: {len(unknown)}")
    for u in unknown[:10]:
        print(f"  - {u}")
    print(f"\n## Most-bound artifacts (top {args.top})\n")
    print("| binding lines | modules | pinned modules | artifact |")
    print("|---:|---:|---:|---|")
    for r in sorted(rows, key=lambda r: r["bindings"], reverse=True)[: args.top]:
        if r["bindings"]:
            print(f"| {r['bindings']} | {len(r['modules'])} | {len(r['pinned_modules'])} | `{r['artifact']}` |")
    print(f"\nreport: {out.relative_to(REPO).as_posix()}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
