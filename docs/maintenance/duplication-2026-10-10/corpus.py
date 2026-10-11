"""Shared read-only helpers for the job3 inventory.

Loads every Lean file under FormalRV/ once (comments stripped), and opens the code-map index
read-only (never triggers a rebuild).  Nothing here writes inside the repository.
"""
from __future__ import annotations

import os
import re
import sqlite3

ROOT = "C:/Users/yezhu/GitRepos/FormalRV"
JOB = "D:/formalrv_work/soundness-20261010/job3"
DB = ROOT + "/compiler/_scratch/codemap/index.sqlite"


def strip_comments(s: str) -> str:
    out, i, n, depth = [], 0, len(s), 0
    while i < n:
        if depth == 0 and s.startswith("/-", i):
            depth = 1
            i += 2
            continue
        if depth > 0:
            if s.startswith("/-", i):
                depth += 1
                i += 2
                continue
            if s.startswith("-/", i):
                depth -= 1
                i += 2
                continue
            if s[i] == "\n":
                out.append("\n")
            i += 1
            continue
        if s.startswith("--", i):
            j = s.find("\n", i)
            if j < 0:
                break
            i = j
            continue
        out.append(s[i])
        i += 1
    return "".join(out)


_cache = {}


def lean_files(strip=True):
    """{relative path: text} for every .lean under FormalRV/."""
    key = ("lean", strip)
    if key in _cache:
        return _cache[key]
    out = {}
    for dp, dn, fn in os.walk(ROOT + "/FormalRV"):
        dn[:] = [d for d in dn if d not in (".lake", ".git", "__pycache__")]
        for f in fn:
            if f.endswith(".lean"):
                p = os.path.join(dp, f)
                rel = os.path.relpath(p, ROOT).replace("\\", "/")
                try:
                    t = open(p, encoding="utf-8", errors="replace").read()
                except OSError:
                    continue
                out[rel] = strip_comments(t) if strip else t
    _cache[key] = out
    return out


def other_texts():
    """{relative path: text} for scripts, OCaml, CI, docs, READMEs (not Lean, not scratch)."""
    if "other" in _cache:
        return _cache["other"]
    out = {}
    tops = ("docs", "scripts", ".github", "compiler/lib", "compiler/bin", "compiler/test", "ftq_vm",
            "FormalRV", "README.md", "AGENTS.md", "lakefile.toml", "MachineSpectable.md")
    exts = (".md", ".py", ".yml", ".yaml", ".ml", ".mli", ".sh", ".ps1", ".json", ".txt", ".toml", ".lean", "dune")
    for top in tops:
        p = ROOT + "/" + top
        if os.path.isfile(p):
            out[top] = open(p, encoding="utf-8", errors="replace").read()
            continue
        for dp, dn, fn in os.walk(p):
            dn[:] = [d for d in dn if d not in (".lake", ".git", "__pycache__", "_scratch", "_build", "node_modules")
                     and not d.startswith("_build")]
            for f in fn:
                if top == "FormalRV" and f.endswith(".lean"):
                    continue
                if f.endswith(exts):
                    fp = os.path.join(dp, f)
                    try:
                        if os.path.getsize(fp) > 3_000_000:
                            continue
                        out[os.path.relpath(fp, ROOT).replace("\\", "/")] = open(fp, encoding="utf-8", errors="replace").read()
                    except OSError:
                        pass
    _cache["other"] = out
    return out


def users(name: str, exclude=()):
    """Lean files (comments stripped) that mention `name` as a whole identifier component."""
    pat = re.compile(r"(?<![A-Za-z0-9_'])" + re.escape(name) + r"(?![A-Za-z0-9_'])")
    return sorted(p for p, t in lean_files().items() if p not in exclude and pat.search(t))


def db():
    c = sqlite3.connect("file:" + DB + "?mode=ro", uri=True)
    c.row_factory = sqlite3.Row
    return c


def module_of(rel: str) -> str:
    return rel[:-5].replace("/", ".")


def path_of(mod: str) -> str:
    return mod.replace(".", "/") + ".lean"


def modinfo(c, mod):
    r = c.execute("select * from modules where module=?", (mod,)).fetchone()
    return dict(r) if r else None


def importers(c, mod):
    return [r[0] for r in c.execute("select src from edges where dst=?", (mod,))]


def trans_importers(c, mod):
    seen, todo = set(), [mod]
    while todo:
        m = todo.pop()
        for s in importers(c, m):
            if s not in seen:
                seen.add(s)
                todo.append(s)
    return seen
