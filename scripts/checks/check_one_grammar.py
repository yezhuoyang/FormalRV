#!/usr/bin/env python3
"""
ONE GRAMMAR.  `FormalRV/QParamSpec/Parser.lean` is the ONLY concrete syntax for `Circ`, and the legacy
dialect it replaced has no production left.  This script refuses a reintroduction.

WHY A SCRIPT AND NOT A THEOREM.  Two of the three things it checks are statements ABOUT THE SOURCE
TEXT, and no Lean theorem can express them: "no `.prog` file contains the token `..<`" and "no
second parser module exists" are both propositions about files, not about terms.  A second parser
would simply be a second constant, and nothing inside the logic objects to that.  Same reasoning as
`scripts/checks/check_semantics_rails.py` and `scripts/checks/check_prog_sole_source.py`.

WHAT IS CHECKED, and each is a thing that has actually gone wrong in this repo:

  1. NO LEGACY SPELLING in `Exercise/programs/*.prog`.  The old grammar was the inverse of the
     FROZEN debug printer `Circ.render`, which is why the surface never modernised.
  2. NO `.qprog` FILE SURVIVES.  A stale file left beside the live one is how a reader ends up
     reviewing the wrong program.
  3. EXACTLY ONE PARSER and EXACTLY ONE PRINTER under `FormalRV/QParamSpec/`.  A second `String -> Circ` or
     `Circ -> String` is a second grammar even if it is never called.

EXIT 0 = one grammar.  EXIT 1 = a legacy spelling, a stale file, or a second parser.

SELF-TEST FIRST: a detector that silently matches nothing is worse than no detector, so the
patterns are proved to FIRE on a synthetic sample before the real tree is allowed to pass.
"""
import re
import sys
from pathlib import Path

import os
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))  # scripts/, home of program_sources
from program_sources import read_program

ROOT = Path(__file__).resolve().parent.parent.parent
PROGRAMS = ROOT / "Exercise" / "programs"
EXERCISE = ROOT / "FormalRV" / "QParamSpec"

# (pattern, what it is, what to write instead)
LEGACY = [
    (r"\.\.<",                       "`..<` range",            "`for lo <= v < hi:`"),
    (r"\bat offset\b",               "`at offset`",            "`@ shift(e):`"),
    (r"\bforH\b",                    "`forH`",                 "`for lo <= v < hi headfirst:`"),
    (r"down to 0",                   "`for v = hi-1 down to 0`", "`for hi > v >= 0:`"),
    (r"controlled by qubit",         "`controlled by qubit`",  "`ctrl q:`"),
    (r"^\s*reverse\s*:",             "`reverse:`",             "`inv:`"),
    (r"^\s*unless\b",                "`unless p:`",            "`if not p:`"),
    (r"\bif c\[",                    "`if c[q]:`",             "`when q:`"),
    (r"→\s*c\[",                     "`measure(q) -> c[k]`",   "`measure q`"),
    (r"^\s*prims\b",                 "the `prims` header",     "nothing — `prim` is deleted"),
    (r"^\s*calls\b",                 "the `calls` header",     "nothing — calls resolve against the file's own gadgets"),
    (r"-π/2\^",                      "`Rz(q, -π/2^k)`",        "`Rz(q, k)`"),
    (r"^program\s*$",                "the bare `program` header", "`program:`"),
]


def scan_text(text, path):
    """Return a list of (lineno, line, description, replacement)."""
    hits = []
    for i, line in enumerate(text.splitlines(), 1):
        if line.lstrip().startswith("#"):        # comments may DISCUSS the old spelling
            continue
        for pat, what, instead in LEGACY:
            if re.search(pat, line, re.MULTILINE):
                hits.append((i, line.rstrip(), what, instead))
    return hits


def self_test():
    """The detector must FIRE before it is allowed to pass."""
    sample = "\n".join([
        "for i in 0 ..< n do",
        "at offset m:",
        "forH k in 0 ..< bits do",
        "for k = n-1 down to 0 do",
        "controlled by qubit 3:",
        "  reverse:",
        "  unless bit i of s:",
        "  if c[2]:",
        "measure(2) → c[2]",
        "prims npar_H",
        "calls djOracle",
        "Rz(1, -π/2^0)",
        "program",
    ])
    hits = scan_text(sample, "<self-test>")
    found = {h[2] for h in hits}
    missing = {what for _, what, _ in LEGACY} - found
    if missing:
        print("SELF-TEST FAILED — these detectors matched nothing on the synthetic sample:")
        for m in sorted(missing):
            print(f"    {m}")
        sys.exit(1)
    print(f"self-test OK: {len(LEGACY)} detector(s), all fired on the synthetic sample")


def main():
    self_test()
    failed = False

    # 1. no legacy spelling in the live program files
    progs = sorted(PROGRAMS.glob("*.prog"))
    if not progs:
        print(f"FAIL: no .prog files under {PROGRAMS}")
        sys.exit(1)
    for p in progs:
        hits = scan_text(read_program(p), p)
        for lineno, line, what, instead in hits:
            print(f"FAIL {p.relative_to(ROOT)}:{lineno}: {what} — write {instead}")
            print(f"     {line}")
            failed = True

    # 2. no stale .qprog beside the live files
    for p in sorted(ROOT.rglob("*.qprog")):
        print(f"FAIL: stale legacy file {p.relative_to(ROOT)} — the grammar it is written in "
              f"no longer exists; delete it")
        failed = True

    # 3. exactly one parser and one printer under FormalRV/QParamSpec/
    parsers, printers = [], []
    for p in sorted(EXERCISE.rglob("*.lean")):
        text = p.read_text(encoding="utf-8")
        if re.search(r"def\s+\w*[Pp]arseFile\b", text):
            parsers.append(p)
        if re.search(r"def\s+render\s*\(", text) or re.search(r"def\s+renderFile\b", text):
            printers.append(p)
    allowed_parser = EXERCISE / "Parser.lean"
    allowed_printer = EXERCISE / "Show.lean"
    for p in parsers:
        if p != allowed_parser:
            print(f"FAIL: second parser in {p.relative_to(ROOT)} — one grammar means one "
                  f"`parseFile`, in FormalRV/QParamSpec/Parser.lean")
            failed = True
    for p in printers:
        if p != allowed_printer:
            print(f"FAIL: second printer in {p.relative_to(ROOT)} — one grammar means one "
                  f"renderer, in FormalRV/QParamSpec/Show.lean")
            failed = True

    if failed:
        print("\nEXIT 1 — the legacy grammar is creeping back in.")
        sys.exit(1)

    print(f"OK: {len(progs)} .prog file(s), 0 legacy spellings, 0 stale .qprog, "
          f"1 parser, 1 printer.")
    sys.exit(0)


if __name__ == "__main__":
    main()
