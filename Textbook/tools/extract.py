#!/usr/bin/env python3
# ══════════════════════════════════════════════════════════════════════════════════════════
#  extract.py — pull every code listing in the textbook out of the FormalRV tree.
#
#  WHY THIS EXISTS.  A textbook about a formal development rots the instant its code samples
#  drift from the development.  The usual failure is silent: a definition is refactored, the
#  book still shows the old one, and every proof the book explains is now about a different
#  object.  This repository has a standing rule that documentation is a CLAIM, not a fact.
#  So the book quotes nothing by hand.  Instead:
#
#      snippets.json   — a manifest saying WHICH region of WHICH file each listing shows
#      extract.py      — resolves each entry against the live tree, writes snippets/<id>.lean
#                        and snippets/<id>.meta (the file:line provenance the box prints)
#      snippets.lock   — the SHA-256 of every extracted region, committed
#      extract.py --check
#                      — re-resolves and diffs against the lock; NONZERO EXIT on any drift
#
#  `make check` runs the last step.  If someone edits the Lean, the book fails to certify
#  until an author looks at the change.  A listing whose source file or declaration no longer
#  exists is a HARD ERROR, never a silent omission — that is what stops a hallucinated or
#  stale citation from reaching the page.
#
#  SELECTION MODES (per manifest entry):
#      "decl":  {"decl": "Circ.wires"}            find the declaration by name, take its body
#      "lines": {"lines": [120, 138]}             an explicit, inclusive 1-based range
#      "regex": {"from": "...", "to": "..."}      first line matching `from` through `to`
#      "whole": {"whole": true}                   the entire file (for short .prog files)
#
#  Usage:
#      python tools/extract.py            # extract, refresh snippets/ and snippets.lock
#      python tools/extract.py --check    # verify only; exit 1 on drift or missing source
#      python tools/extract.py --list     # show what is cited, grouped by source file
# ══════════════════════════════════════════════════════════════════════════════════════════

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
BOOK = HERE.parent                    # Textbook/
REPO = BOOK.parent                    # the FormalRV checkout
sys.path.append(str(REPO))
from scripts.program_sources import read_program  # a program stage may be a folder of sources
MANIFEST = BOOK / "snippets.json"
OUTDIR = BOOK / "snippets"
LOCK = BOOK / "snippets.lock"
GLYPHMAP = HERE / "glyphmap.json"
LITERATE = BOOK / "preamble" / "glyphmap.tex"   # GENERATED — do not edit by hand

# A Lean 4 declaration head at column 0.  Used to find where a declaration ends.
DECL_HEAD = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?"
    r"(?:private\s+|protected\s+|noncomputable\s+|partial\s+|unsafe\s+|scoped\s+|local\s+)*"
    r"(?:def|abbrev|theorem|lemma|example|instance|structure|inductive|class|"
    r"opaque|axiom|macro|notation|syntax|elab|declare_syntax_cat|"
    r"namespace|end|section|open|import|variable|universe|set_option|attribute|"
    r"#guard|#eval|#check|#print|#verify_clean)\b"
)

# The name-bearing part of a declaration head, e.g. `theorem Circ.wires_cons ...`.
DECL_NAME = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?"
    r"(?:private\s+|protected\s+|noncomputable\s+|partial\s+|unsafe\s+|scoped\s+|local\s+)*"
    r"(?:def|abbrev|theorem|lemma|instance|structure|inductive|class|opaque|axiom)\s+"
    r"(?P<name>[^\s:({\[]+)"
)


class ExtractError(Exception):
    pass


def read_lines(path: Path) -> list[str]:
    if not path.exists():
        raise ExtractError(f"source file does not exist: {path.relative_to(REPO)}")
    # newline='' preserves the file's own line endings inside each element; we normalise below.
    text = read_program(path)
    return text.splitlines()


def code_mask(lines: list[str]) -> list[bool]:
    """True for lines that are real code — i.e. not inside a `/- ... -/` block.

    WHY THIS EXISTS.  Without it, prose inside a docstring is scanned for declaration heads,
    and Lean docstrings in this repository are full of English sentences that begin with the
    words `theorem`, `def`, `structure`, `end` and `open`.  A concrete failure: the docstring

        /-- A specification whose precondition excludes everything cannot be built.  Recorded as a
        theorem so the guarantee is machine-checked rather than a claim about the structure. -/

    has a second line starting `theorem so ...`, which the head regex happily read as a
    declaration named `so` — truncating the extracted snippet to the docstring alone, with no
    error and no warning.  Comment-awareness is not a nicety here; it is the difference between
    quoting a theorem and quoting the sentence above it.

    Lean block comments nest, so this counts depth rather than matching a single pair.
    """
    mask, depth = [], 0
    for ln in lines:
        starts_in_code = depth == 0
        i, n = 0, len(ln)
        while i < n - 1:
            two = ln[i:i + 2]
            if depth == 0 and two == "--":
                break                      # line comment: nothing after it can open a block
            if two == "/-":
                depth += 1
                i += 2
                continue
            if two == "-/":
                depth = max(0, depth - 1)
                i += 2
                continue
            i += 1
        mask.append(starts_in_code)
    return mask


def find_decl(lines: list[str], name: str, include_doc: bool = True) -> tuple[int, int]:
    """Return the inclusive 1-based line range of the declaration called `name`.

    Matching is on the declaration head.  A name may be given fully qualified
    (`Circ.wires`) or bare (`wires`); we try exact first, then a suffix match, so a
    manifest entry keeps working when a `namespace` is added or removed around it.
    """
    code = code_mask(lines)

    start = None
    for i, ln in enumerate(lines):
        if not code[i]:
            continue
        m = DECL_NAME.match(ln)
        if not m:
            continue
        found = m.group("name")
        if found == name or found.endswith("." + name) or name.endswith("." + found):
            start = i
            break
    if start is None:
        raise ExtractError(f"declaration not found: {name!r}")
    head = start

    # Walk backwards over an attached docstring / comment block, so the reader sees the
    # author's own explanation alongside the code.
    if include_doc:
        j = start - 1
        # attributes immediately above
        while j >= 0 and lines[j].lstrip().startswith("@["):
            j -= 1
        if j >= 0 and lines[j].rstrip().endswith("-/"):
            k = j
            while k >= 0 and not (lines[k].lstrip().startswith("/-")):
                k -= 1
            if k >= 0:
                j = k - 1
        while j >= 0 and lines[j].lstrip().startswith("--"):
            j -= 1
        start = j + 1

    # The declaration ends just before whatever begins the NEXT one.  That is either a
    # column-0 declaration head, or the docstring/section comment attached to it — stopping
    # only at the head would swallow the next declaration's documentation into this snippet.
    end = len(lines)
    for i in range(head + 1, len(lines)):
        if code[i] and DECL_HEAD.match(lines[i]):
            end = i
            break
        if lines[i].startswith("/--") or lines[i].startswith("/-!"):
            end = i
            break
    # trim trailing blank lines
    while end > start and not lines[end - 1].strip():
        end -= 1
    return start + 1, end


def find_regex(lines: list[str], pat_from: str, pat_to: str | None, count: int | None) -> tuple[int, int]:
    rx_from = re.compile(pat_from)
    start = None
    for i, ln in enumerate(lines):
        if rx_from.search(ln):
            start = i
            break
    if start is None:
        raise ExtractError(f"start pattern never matches: {pat_from!r}")
    if count is not None:
        return start + 1, min(start + count, len(lines))
    if pat_to is None:
        raise ExtractError("regex mode needs either 'to' or 'count'")
    rx_to = re.compile(pat_to)
    for i in range(start + 1, len(lines)):
        if rx_to.search(lines[i]):
            return start + 1, i + 1
    raise ExtractError(f"end pattern never matches after line {start + 1}: {pat_to!r}")


def dedent(block: list[str]) -> list[str]:
    indents = [len(l) - len(l.lstrip()) for l in block if l.strip()]
    n = min(indents) if indents else 0
    return [l[n:] if l.strip() else "" for l in block]


def resolve(entry: dict) -> tuple[str, int, int, str]:
    """-> (repo-relative path, start line, end line, extracted text)"""
    rel = entry["file"]
    path = REPO / rel
    lines = read_lines(path)

    if entry.get("whole"):
        lo, hi = 1, len(lines)
    elif "decl" in entry:
        lo, hi = find_decl(lines, entry["decl"], entry.get("doc", True))
    elif "lines" in entry:
        lo, hi = entry["lines"]
        if lo < 1 or hi > len(lines) or lo > hi:
            raise ExtractError(f"range {lo}-{hi} out of bounds (file has {len(lines)} lines)")
    elif "from" in entry:
        lo, hi = find_regex(lines, entry["from"], entry.get("to"), entry.get("count"))
    else:
        raise ExtractError("entry has no selection mode (decl / lines / from / whole)")

    block = lines[lo - 1: hi]

    # Optional post-processing, all recorded in the manifest so it is reviewable.
    if entry.get("drop_blank_runs", True):
        out, blank = [], 0
        for l in block:
            if l.strip():
                blank = 0
                out.append(l)
            else:
                blank += 1
                if blank <= 1:
                    out.append(l)
        block = out
    if entry.get("dedent", True):
        block = dedent(block)
    if entry.get("elide"):
        # {"elide": [[a, b], ...]} — 1-based, RELATIVE to the extracted block.  Replaced by an
        # explicit ellipsis so the reader always knows something was cut.
        marker = entry.get("elide_marker", "  ⋯")
        for a, b in sorted(entry["elide"], reverse=True):
            block[a - 1: b] = [marker]

    return rel, lo, hi, "\n".join(block).rstrip() + "\n"


def tex_escape_path(p: str) -> str:
    return p.replace("\\", "/").replace("_", r"\_").replace("#", r"\#").replace("%", r"\%")


# ── The glyph map: characters the code face cannot set ────────────────────────────────────
#  See tools/glyphmap.json for the full rationale and the measurement behind it.  In short:
#  no monospaced font in a TeX distribution covers this repository's 164-codepoint Unicode
#  inventory, luaotfload's fallback chain does not work, and listings' `literate` cannot match
#  a codepoint above U+00FF — but it CAN match a multi-character ASCII sequence.  So we
#  substitute here, and generate the inverse table for LaTeX from the same file.

def load_glyphmap() -> dict:
    if not GLYPHMAP.exists():
        raise ExtractError(f"missing glyph map: {GLYPHMAP}")
    return json.loads(GLYPHMAP.read_text(encoding="utf-8"))["map"]


def apply_glyphmap(text: str, gmap: dict) -> tuple[str, dict[str, int]]:
    used: dict[str, int] = {}
    for ch, spec in gmap.items():
        n = text.count(ch)
        if n:
            used[ch] = n
            text = text.replace(ch, spec["escape"])
    return text, used


def write_glyph_table(gmap: dict) -> None:
    """Generate the reader-facing substitution table for the Notation appendix.

    The book tells the reader that certain characters are rendered by substitution; that promise
    is only honest if the table shown is the table actually applied.  So it comes from the same
    file as the substitution itself.
    """
    rows = []
    for ch, spec in gmap.items():
        # The character itself cannot be typeset (that is why it is here), so show the codepoint
        # and the name, next to the glyph the reader will actually see.
        rows.append(
            r"\texttt{U+%04X} & %s & %s \\"
            % (ord(ch), spec["latex"], spec.get("name", "").split("—")[0].strip())
        )
    body = (
        "% GENERATED by tools/extract.py from tools/glyphmap.json — do not edit.\n"
        "\\begin{longtable}{@{}lll@{}}\n"
        "\\toprule\n"
        "codepoint & rendered as & Unicode name \\\\\n"
        "\\midrule\n\\endhead\n"
        + "\n".join(rows)
        + "\n\\bottomrule\n\\end{longtable}\n"
    )
    (BOOK / "back" / "glyphtable.tex").write_text(body, encoding="utf-8", newline="\n")


def write_literate(gmap: dict) -> None:
    """Generate preamble/glyphmap.tex — the listings `literate` table, inverse to the above."""
    # ⚠ NO `%` COMMENTS INSIDE THE literate VALUE.
    #  An earlier version appended "  % <char>  <name>" to each entry.  TeX strips a comment to
    #  end of line, which swallowed the trailing comma that TERMINATES the literate key — so
    #  listings kept scanning past the closing brace and every document loading lean.sty died
    #  with "! Improper alphabetic constant", reported nowhere near the real cause.
    #  The legend goes ABOVE the style, where a comment is harmless.
    legend = [
        "%%   %-11s -> %-22s (%s)" % (spec["escape"], spec["latex"], spec.get("name", "").split("—")[0].strip())
        for spec in gmap.values()
    ]
    rows = [
        "  {%s}{{%s}}%d" % (spec["escape"], spec["latex"], int(spec.get("width", 1)))
        for spec in gmap.values()
    ]
    body = (
        "% ═══════════════════════════════════════════════════════════════════════════════════\n"
        "%  GENERATED FILE — do not edit.  Regenerate with:  python tools/extract.py\n"
        "%  Source of truth: tools/glyphmap.json (which also drives the substitution that\n"
        "%  extract.py applies when writing snippets/*.lean).  Editing this file by hand would\n"
        "%  desynchronise the two halves, which is the one failure this arrangement prevents.\n"
        "%\n"
        + "\n".join(legend) + "\n"
        "% ═══════════════════════════════════════════════════════════════════════════════════\n"
        "\\lstdefinestyle{glyphmap}{%\n"
        "  literate =\n"
        + "\n".join(rows)
        + ",%\n}\n"
    )
    LITERATE.write_text(body, encoding="utf-8", newline="\n")


def main() -> int:
    # This tool reports on Unicode characters by construction, and the default Windows console
    # encoding (cp1252) cannot encode them — printing the summary would crash the extraction
    # AFTER it had already written every file.  Force UTF-8 on the streams we own.
    for stream in (sys.stdout, sys.stderr):
        try:
            stream.reconfigure(encoding="utf-8", errors="replace")
        except (AttributeError, ValueError):
            pass

    ap = argparse.ArgumentParser(description="Extract textbook code listings from the FormalRV tree.")
    ap.add_argument("--check", action="store_true", help="verify against snippets.lock; do not write")
    ap.add_argument("--list", action="store_true", help="list citations grouped by source file")
    args = ap.parse_args()

    if not MANIFEST.exists():
        print(f"error: no manifest at {MANIFEST}", file=sys.stderr)
        return 2
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    entries = manifest["snippets"]

    if args.list:
        by_file: dict[str, list[str]] = {}
        for e in entries:
            by_file.setdefault(e["file"], []).append(e["id"])
        for f in sorted(by_file):
            print(f"{f}")
            for i in sorted(by_file[f]):
                print(f"    {i}")
        print(f"\n{len(entries)} listings from {len(by_file)} files")
        return 0

    OUTDIR.mkdir(exist_ok=True)
    try:
        gmap = load_glyphmap()
    except ExtractError as ex:
        print(f"error: {ex}", file=sys.stderr)
        return 2
    if not args.check:
        write_literate(gmap)
        write_glyph_table(gmap)

    old = json.loads(LOCK.read_text(encoding="utf-8")) if LOCK.exists() else {}
    new: dict[str, dict] = {}
    errors: list[str] = []
    drift: list[str] = []
    substituted: dict[str, int] = {}

    seen_ids: set[str] = set()
    for e in entries:
        sid = e["id"]
        if sid in seen_ids:
            errors.append(f"{sid}: duplicate snippet id")
            continue
        seen_ids.add(sid)
        try:
            rel, lo, hi, text = resolve(e)
        except ExtractError as ex:
            errors.append(f"{sid}: {ex}")
            continue

        # The integrity hash is over the ORIGINAL bytes, BEFORE any rendering substitution, so
        # `--check` compares the book against what the Lean file actually says.
        digest = hashlib.sha256(text.encode("utf-8")).hexdigest()[:16]
        new[sid] = {"file": rel, "from": lo, "to": hi, "sha": digest}

        text, used = apply_glyphmap(text, gmap)
        for ch, n in used.items():
            substituted[ch] = substituted.get(ch, 0) + n

        prev = old.get(sid)
        if prev and prev["sha"] != digest:
            drift.append(
                f"{sid}: content changed  ({prev['file']}:{prev['from']}-{prev['to']}"
                f"  ->  {rel}:{lo}-{hi})"
            )
        elif prev and (prev["from"], prev["to"]) != (lo, hi):
            # Same text, moved.  Not drift — the book's line citations just need refreshing.
            drift.append(f"{sid}: moved {prev['from']}-{prev['to']} -> {lo}-{hi} (text identical)")

        if not args.check:
            (OUTDIR / f"{sid}.lean").write_text(text, encoding="utf-8", newline="\n")
            (OUTDIR / f"{sid}.meta").write_text(
                "\\setsnipmeta{%s}{%d}{%d}%%\n" % (tex_escape_path(rel), lo, hi),
                encoding="utf-8", newline="\n",
            )

    for sid in old:
        if sid not in new and sid not in {e["id"] for e in entries}:
            drift.append(f"{sid}: removed from manifest")

    if errors:
        print("EXTRACTION FAILED — these citations do not resolve against the tree:\n", file=sys.stderr)
        for e in errors:
            print(f"  ✗ {e}", file=sys.stderr)
        print(
            "\nA listing that cannot be extracted must not be typeset.  Fix the manifest entry\n"
            "(the file may have been refactored) or remove the listing from the chapter.",
            file=sys.stderr,
        )
        return 1

    if args.check:
        if drift:
            print("STALE — the tree moved under the book:\n", file=sys.stderr)
            for d in drift:
                print(f"  ! {d}", file=sys.stderr)
            print(
                "\nReview each change, then run `python tools/extract.py` to accept it and\n"
                "refresh snippets.lock.  Do not accept blindly: if a definition changed, the\n"
                "surrounding prose probably needs to change too.",
                file=sys.stderr,
            )
            return 1
        print(f"ok — {len(new)} listings match snippets.lock")
        return 0

    LOCK.write_text(json.dumps(new, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
    files = len({v["file"] for v in new.values()})
    print(f"extracted {len(new)} listings from {files} files -> {OUTDIR.relative_to(REPO)}/")
    print(f"wrote {LITERATE.relative_to(REPO)} ({len(gmap)} glyph substitutions available)")
    if substituted:
        shown = ", ".join(
            f"{ch} (U+{ord(ch):04X}) x{n}"
            for ch, n in sorted(substituted.items(), key=lambda kv: -kv[1])
        )
        print(f"substituted for typesetting: {shown}")
    if drift:
        print(f"\n{len(drift)} changed since the last lock:")
        for d in drift:
            print(f"  ~ {d}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
