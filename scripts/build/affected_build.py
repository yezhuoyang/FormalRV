#!/usr/bin/env python3
"""affected_build.py — reverse-dependency-closure build helper (Phase 0 tooling).

Parses the project's own `import FormalRV.*` edges directly from source (NO build
required — keeps this usable in a zero-rebuild phase), inverts the graph, and:

  * `--affected  M [M ...]`  — print the transitive *dependents* of the changed
                               modules (what a full check must rebuild), always
                               including the headline/audit sentinels, and emit the
                               `lake build` command line. Warns if the affected
                               closure is effectively the whole project.
  * `--fanin     [M ...]`    — for each module, print |reverse-closure| and its % of
                               the library (defaults to the high-fan-in allowlist).
  * `--baseline`             — dump the fan-in of the R9 allowlist + library size.

Module name from path: FormalRV/Shor/CFS.lean -> FormalRV.Shor.CFS
Rationale + the R9 allowlist live in REFACTOR_PLAN_SPEC_DRIVEN.md (C1, C4).
"""
from __future__ import annotations
import re, sys, argparse
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent.parent
SRC = REPO / "FormalRV"
IMPORT_RE = re.compile(r"^import\s+(FormalRV\.[A-Za-z0-9_.]+)", re.M)

# The headline/audit sentinels an affected build must always include (plan C4).
SENTINELS = ["FormalRV.Audit.HEADLINES", "FormalRV.Verifier"]

# The R9 high-fan-in freeze allowlist (plan C1) — modules whose reverse-closure is
# a large fraction of the repo; micro-contract/adapter work must NOT edit these.
R9_ALLOWLIST = [
    "FormalRV.Core.QuantumGate", "FormalRV.Core.Gate",
    "FormalRV.Arithmetic.Cuccaro.Cuccaro", "FormalRV.Arithmetic.Adder",
    "FormalRV.Shor.VerifiedShor.VerifiedShorTheorem",
    "FormalRV.Shor.VerifiedShor.ModMul.SqirCuccaroFamily",
    "FormalRV.Shor.MainAlgorithm.ContinuedFractionBridge",
]


def module_of(path: Path) -> str:
    rel = path.relative_to(REPO).with_suffix("")
    return ".".join(rel.parts)


def load_forward() -> dict[str, set[str]]:
    """module -> set of FormalRV modules it imports (that exist on disk)."""
    fwd: dict[str, set[str]] = {}
    files = {module_of(p): p for p in SRC.rglob("*.lean")}
    known = set(files)
    for mod, path in files.items():
        text = path.read_text(encoding="utf-8", errors="replace")
        fwd[mod] = {m for m in IMPORT_RE.findall(text) if m in known}
    return fwd


def invert(fwd: dict[str, set[str]]) -> dict[str, set[str]]:
    rev: dict[str, set[str]] = {m: set() for m in fwd}
    for m, deps in fwd.items():
        for d in deps:
            rev.setdefault(d, set()).add(m)
    return rev


def closure(rev: dict[str, set[str]], seeds: list[str]) -> set[str]:
    seen: set[str] = set()
    stack = list(seeds)
    while stack:
        m = stack.pop()
        for c in rev.get(m, ()):  # consumers of m
            if c not in seen:
                seen.add(c)
                stack.append(c)
    return seen


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--affected", nargs="+", metavar="MODULE")
    ap.add_argument("--fanin", nargs="*", metavar="MODULE")
    ap.add_argument("--baseline", action="store_true")
    args = ap.parse_args()

    fwd = load_forward()
    rev = invert(fwd)
    total = len(fwd)

    if args.affected is not None:
        seeds = args.affected
        unknown = [m for m in seeds if m not in fwd]
        if unknown:
            print(f"# WARNING: unknown modules (typo?): {unknown}", file=sys.stderr)
        dependents = closure(rev, seeds)
        build_set = sorted(set(seeds) | dependents | set(SENTINELS))
        pct = 100.0 * len(dependents) / total if total else 0.0
        print(f"# affected: {len(dependents)}/{total} dependents ({pct:.1f}%) of {seeds}")
        if pct >= 60.0:
            print("# NOTE: affected closure is most of the repo — prefer a sharded/full checkpoint on a branch.")
        print("lake build " + " ".join(build_set))
        return 0

    if args.baseline or args.fanin is not None:
        mods = (args.fanin if args.fanin else R9_ALLOWLIST)
        print(f"# library size: {total} modules")
        for m in mods:
            if m not in fwd:
                print(f"  {m:55s}  MISSING")
                continue
            n = len(closure(rev, [m]))
            print(f"  {m:55s}  {n:5d}  {100.0*n/total:5.1f}%")
        return 0

    ap.print_help()
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
