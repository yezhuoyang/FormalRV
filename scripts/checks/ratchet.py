"""Shared machinery of the duplication guards (`scripts/check_duplication.py` runs them all).

A duplication guard is a ratchet: it lists the definition sites of one kind that exist in the tree,
compares them with a recorded baseline, and fails on a site that is not in the baseline (a new copy)
and on a baseline entry that no longer exists (so the baseline can only shrink).  This module holds
what every such guard needs, so that no guard carries its own copy:

  * the Lean corpus: `lean_files`, `raw`, `code` (comments removed), `module_of`, `line_of`;
  * declaration headers: `DECL`, `split_header`, `split_arrows`, `binder_groups`, `takes`,
    `peel`, `namespace_at`;
  * the ratchet itself: `read_baseline`, `compare`, `report`, `summary`.

A site is written `<module>::<declaration>`, the form `FormalRV/QParam/SEMANTICS_ALLOWLIST.txt`
has always used.  A baseline file holds one site per line; `#` starts a comment and anything after
the first field is a note.

It is a library, not a check: it has no command line.
"""
from __future__ import annotations

import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
SKIP_DIRS = {".git", ".lake", ".claude", "__pycache__", "_scratch", "node_modules"}


def utf8_stdout() -> None:
    """Lean sources and the guards' messages are UTF-8; a Windows console is not."""
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(encoding="utf-8", errors="replace")


# ── the corpus ───────────────────────────────────────────────────────────────────────
def walk(top: str, suffixes: tuple[str, ...]):
    """(relative path, absolute path) of every file under `top` with one of `suffixes`, sorted."""
    base = os.path.join(ROOT, top)
    found = []
    for dirpath, dirnames, filenames in os.walk(base):
        dirnames[:] = [d for d in dirnames if d not in SKIP_DIRS and not d.startswith("_build")]
        for name in filenames:
            if name.endswith(suffixes):
                full = os.path.join(dirpath, name)
                found.append((os.path.relpath(full, ROOT).replace("\\", "/"), full))
    return sorted(found)


_files: dict[str, dict[str, str]] = {}
_raw: dict[str, str] = {}
_code: dict[str, str] = {}


def lean_files(top: str = "FormalRV") -> dict[str, str]:
    """{relative path: absolute path} of every Lean file under `top`."""
    if top not in _files:
        _files[top] = dict(walk(top, (".lean",)))
    return _files[top]


def raw(rel: str) -> str:
    """The text of a file, read once."""
    if rel not in _raw:
        try:
            with open(os.path.join(ROOT, rel), encoding="utf-8", errors="replace") as handle:
                _raw[rel] = handle.read()
        except OSError:
            _raw[rel] = ""
    return _raw[rel]


def code(rel: str) -> str:
    """The text of a Lean file with comments removed (line numbers kept), computed once."""
    if rel not in _code:
        _code[rel] = strip_comments(raw(rel))
    return _code[rel]


def module_of(rel: str) -> str:
    return rel[:-len(".lean")].replace("/", ".")


def line_of(text: str, pos: int) -> int:
    return text.count("\n", 0, pos) + 1


_OUTSIDE = re.compile(r"/-|--")
_INSIDE = re.compile(r"/-|-/|\n")


def strip_comments(s: str) -> str:
    """Remove `/- -/` (nesting) and `--` comments, preserving line numbering."""
    out, pos, depth = [], 0, 0
    while True:
        if depth == 0:
            m = _OUTSIDE.search(s, pos)
            if not m:
                out.append(s[pos:])
                break
            out.append(s[pos:m.start()])
            if m.group() == "/-":
                depth, pos = 1, m.end()
            else:
                pos = s.find("\n", m.start())
                if pos < 0:
                    break
        else:
            m = _INSIDE.search(s, pos)
            if not m:
                break
            token = m.group()
            if token == "/-":
                depth += 1
            elif token == "-/":
                depth -= 1
            else:
                out.append("\n")
            pos = m.end()
    return "".join(out)


# ── declaration headers ──────────────────────────────────────────────────────────────
OPEN, CLOSE = "([{⟨⦃", ")]}⟩⦄"
MODIFIERS = r"(?:(?:private|protected|noncomputable|partial|unsafe|scoped|local)\s+)*"
DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*" + MODIFIERS + r"(def|abbrev|instance)\s+([^\s(:{\[⦃]+)",
    re.M,
)
# Anything that makes a binder a PROPOSITION rather than data.
PROPISH = re.compile(r"[=↔∀∃∧∨¬≤≥∈]|\bProp\b|\bTrue\b|\bFalse\b|<|>")
# Peelable type constructors.
PEEL = re.compile(r"^\s*(?:Option|List|Array|Multiset|Finset|Set|Id|IO|StateM)\s+")


_HEADER_END = re.compile(
    r"\n\s*(\||where\b|@\[|def\b|theorem\b|lemma\b|abbrev\b|instance\b|end\b|namespace\b)")


def split_header(txt: str) -> tuple[str, str, str]:
    """Split a declaration header into (binders, type, body-start).

    Stops at the top-level `:=`, `where`, or a line beginning a `match`-alternative `|`
    or a new declaration -- the last is what makes pattern-matching definitions
    (`def f : A -> B\n  | .skip => ...`) parse correctly.
    """
    d, i, n, colon, end = 0, 0, len(txt), -1, len(txt)
    while i < n:
        c = txt[i]
        if c in OPEN:
            d += 1
        elif c in CLOSE:
            d -= 1
        elif d == 0 and txt.startswith(":=", i):
            end = i
            break
        elif d == 0 and c == ":":
            if colon < 0:
                colon = i
        elif d == 0 and c == "\n" and _HEADER_END.match(txt, i):
            end = i
            break
        i += 1
    head, body = txt[:end], txt[end:end + 200]
    if 0 <= colon < end:
        return head[:colon], head[colon + 1:end], body
    return head, "", body


def split_arrows(t: str) -> list[str]:
    parts, d, cur, i = [], 0, [], 0
    while i < len(t):
        c = t[i]
        if c in OPEN:
            d += 1
        elif c in CLOSE:
            d -= 1
        if d == 0 and (t.startswith("→", i) or t.startswith("->", i)):
            parts.append("".join(cur))
            cur = []
            i += 2 if t.startswith("->", i) else 1
            continue
        cur.append(c)
        i += 1
    parts.append("".join(cur))
    return [p.strip() for p in parts]


def binder_groups(binders: str) -> list[str]:
    """The bracketed binder groups of a declaration header."""
    groups, d, cur = [], 0, []
    for c in binders:
        if c in OPEN:
            d += 1
            if d == 1:
                cur = []
                continue
        elif c in CLOSE:
            d -= 1
            if d == 0:
                groups.append("".join(cur))
                continue
        if d >= 1:
            cur.append(c)
    return groups


def strip_parens(t: str) -> str:
    t = t.strip()
    while t.startswith("(") and t.endswith(")"):
        d, ok = 0, True
        for k, c in enumerate(t):
            if c == "(":
                d += 1
            elif c == ")":
                d -= 1
                if d == 0 and k != len(t) - 1:
                    ok = False
                    break
        if not ok:
            break
        t = t[1:-1].strip()
    return t


def takes(type_re: re.Pattern, binders: str, arg_segs: list[str]) -> bool:
    """Does this declaration take a value of the type AS DATA (not merely mention one in a hypothesis)?"""
    for g in binder_groups(binders):
        ty = g.split(":", 1)[1] if ":" in g else g
        if type_re.search(ty) and not PROPISH.search(ty):
            return True
    for seg in arg_segs:
        if type_re.search(seg) and not PROPISH.search(seg):
            return True
    return False


def peel(result: str, segment_patterns=()) -> str | None:
    """The head symbol of a result type, after peeling `Option`/`List`/... , parentheses and trailing
    arrows.  Returns None when one of `segment_patterns` matches a segment on the way (the caller
    treats that as a hit of its own)."""
    r = " ".join(result.split())
    for _ in range(8):
        r2 = strip_parens(r)
        segs = split_arrows(r2)
        if len(segs) > 1:
            r2 = segs[-1]
            for pat in segment_patterns:
                if pat.search(r2):
                    return None
        r2 = strip_parens(r2)
        m = PEEL.match(r2)
        if m:
            r2 = r2[m.end():]
        if r2 == r:
            break
        r = r2.strip()
    words = strip_parens(r).split()
    return words[0].rstrip(",").split(".")[-1] if words else ""


_NAMESPACE = re.compile(r"^(namespace|end)[ \t]+([A-Za-z0-9_.«»']+)", re.M)


def namespace_at(text: str):
    """A function from a position in `text` to the namespace open there (`""` at top level)."""
    marks, stack = [(0, "")], []
    for m in _NAMESPACE.finditer(text):
        if m.group(1) == "namespace":
            stack.append(m.group(2))
        elif stack and stack[-1] == m.group(2):       # `end X` also closes sections; only pop a namespace
            stack.pop()
        marks.append((m.end(), ".".join(stack)))

    def at(pos: int) -> str:
        lo, hi = 0, len(marks) - 1
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if marks[mid][0] <= pos:
                lo = mid
            else:
                hi = mid - 1
        return marks[lo][1]

    return at


# ── the ratchet ──────────────────────────────────────────────────────────────────────
def read_baseline(path: str) -> list[tuple[str, str]]:
    """[(site, note)] of a baseline file: first field of each line; `#` starts a comment.

    A MISSING BASELINE IS A BROKEN CHECK, NOT AN EMPTY BASELINE: with none, every site that exists
    would be reported as new and the failure would carry no information.  So this raises."""
    full = path if os.path.isabs(path) else os.path.join(ROOT, path)
    if not os.path.exists(full):
        raise SystemExit(f"baseline not found: {os.path.relpath(full, ROOT).replace(os.sep, '/')}\n"
                         "The check cannot run without it; if the file moved, update the path in the check.")
    entries = []
    with open(full, encoding="utf-8") as handle:
        for line in handle:
            body = line.split("#", 1)[0].strip()
            if body:
                fields = body.split(None, 1)
                entries.append((fields[0], fields[1] if len(fields) > 1 else ""))
    return entries


def compare(found, baseline) -> tuple[list[str], list[str]]:
    """(new, stale): sites found but not in the baseline, and baseline sites not found."""
    found, baseline = set(found), set(baseline)
    return sorted(found - baseline), sorted(baseline - found)


def report(what: str, new, stale, where=None, baseline_path: str = "", gone: str = "no longer in the tree") -> bool:
    """Print the two failures of a ratchet; True when there is none.

    `where` maps a site to `path:line` for the message; `gone` says what a stale entry means."""
    home = f" ({baseline_path})" if baseline_path else ""
    for site in new:
        at = f"  {where[site]}" if where and site in where else ""
        print(f"FAIL [{what}] NEW, not in the baseline: {site}{at}")
    if new:
        print(f"     {len(new)} new {what} site(s).  Reuse or extend the existing definition; adding a line to the")
        print(f"     baseline{home} is a design decision for the owner, not a fix.")
    for site in stale:
        print(f"FAIL [{what}] STALE baseline entry, {gone}: {site}")
    if stale:
        print(f"     {len(stale)} stale line(s): delete them from the baseline{home}, so that it shrinks.")
    return not new and not stale


SUMMARY = "[guard] "


def summary(category: str, ok: bool, detail: str) -> None:
    """The one line per category that `scripts/check_duplication.py` collects."""
    print(f"{SUMMARY}{category:<26} {'OK  ' if ok else 'FAIL'}  {detail}")
