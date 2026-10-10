"""Find Lean modules whose build is older than a program file they read, and (with --delete) remove
their build files so that the next `lake build` re-elaborates them.

Modules that read a repository file while elaborating (`qparmspec_def … from "…"`, `prog_def`,
`prog_env`, `qppm_file_def`, `readText`, …) do not list that file as a Lake input: Lake keys a
module on its source and its imports' artifacts only. After an edit of the file, the module's old
`.olean` is replayed as up to date, so a proof about the old text can stay green and a consumer of
the new text can fail against it (docs/maintenance/SOUNDNESS_AUDIT_2026-10-10.md, S8). Removing the
reader's build files is enough: its importers are rebuilt through Lake's artifact hashes exactly when
its output changes.

A module reads every existing repository file or stage folder its source names in a string literal
(directory prefixes ending in `/` are ignored). A read file is newer than a build when its last
commit is, or, with uncommitted changes, when its modification time is.

usage (repository root):
  python scripts/checks/invalidate_stale_program_reads.py            list stale readers (exit 1 if any)
  python scripts/checks/invalidate_stale_program_reads.py --delete   remove their build files
"""
from __future__ import annotations

import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
LIB = ROOT / ".lake" / "build" / "lib" / "lean"
LITERAL = re.compile(r'"((?:FormalRV|Exercise|ftq_vm|compiler)/[^"\n]+)"')
BUILD_EXTS = (".olean", ".ilean", ".trace", ".olean.hash", ".ilean.hash", ".c", ".c.hash")


def git(*args: str) -> str:
    return subprocess.run(["git", "-C", str(ROOT), *args], capture_output=True, text=True).stdout


def changed_at(path: str, dirty: set[str], cache: dict[str, float]) -> float:
    """When `path` (a file or a stage folder) last changed: its last commit, or its newest
    modification time when it has uncommitted changes."""
    if path not in cache:
        stamp = git("log", "-1", "--format=%ct", "--", path).strip()
        t = float(stamp) if stamp else 0.0
        if any(d == path or d.startswith(path.rstrip("/") + "/") for d in dirty):
            p = ROOT / path
            members = [p] if p.is_file() else [q for q in p.rglob("*") if q.is_file()]
            t = max([t] + [q.stat().st_mtime for q in members])
        cache[path] = t
    return cache[path]


def main(argv: list[str]) -> int:
    delete = "--delete" in argv
    dirty = {line[3:].strip().strip('"') for line in git("status", "--porcelain").splitlines()}
    cache: dict[str, float] = {}
    stale = []
    for source in sorted((ROOT / "FormalRV").rglob("*.lean")):
        rel = source.relative_to(ROOT).as_posix()
        olean = LIB / Path(rel).with_suffix(".olean")
        if not olean.exists():
            continue
        text = source.read_text(encoding="utf-8", errors="replace")
        paths = {p for p in LITERAL.findall(text) if not p.endswith("/") and (ROOT / p).exists()}
        built = olean.stat().st_mtime
        newer = sorted(p for p in paths if changed_at(p, dirty, cache) > built)
        if newer:
            stale.append((rel, newer))
    for rel, newer in stale:
        print(f"stale: {rel} <- {', '.join(newer)}")
    print(f"{len(stale)} module(s) built before a program file they read changed")
    if delete:
        removed = 0
        for rel, _ in stale:
            base = LIB / Path(rel).with_suffix("")
            for ext in BUILD_EXTS:
                target = base.with_name(base.name + ext)
                if target.exists():
                    target.unlink()
                    removed += 1
        print(f"removed {removed} build file(s); the next lake build re-elaborates them")
        return 0
    return 1 if stale else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
