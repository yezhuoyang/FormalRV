#!/usr/bin/env python3
"""The import graph of the library, read from the sources without a build.

`--affected MODULE [MODULE ...]` prints how many modules depend on the given ones, directly or not,
and the `lake build` command that builds exactly those.  Module names are paths:
FormalRV/Shor/CFS.lean is FormalRV.Shor.CFS.  `build_hoare.py` uses `load_forward` and `closure`.
"""
from __future__ import annotations
import argparse
import re
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent.parent
SRC = REPO / "FormalRV"
IMPORT_RE = re.compile(r"^import\s+(FormalRV\.[A-Za-z0-9_.]+)", re.M)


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
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--affected", nargs="+", metavar="MODULE", required=True)
    seeds = ap.parse_args().affected

    fwd = load_forward()
    unknown = [m for m in seeds if m not in fwd]
    if unknown:
        print(f"no such module: {', '.join(unknown)}", file=sys.stderr)
        return 1
    dependents = closure(invert(fwd), seeds)
    print(f"# {len(dependents)} of {len(fwd)} modules depend on {', '.join(seeds)}")
    print("lake build " + " ".join(sorted(set(seeds) | dependents)))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
