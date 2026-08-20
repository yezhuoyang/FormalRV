#!/usr/bin/env python3
r"""Convert \(...\) produced by fix_prose_unicode.py into \ensuremath{...}.

WHY.  \( and \) are FRAGILE: in a moving argument — a \section title, which LaTeX writes to
the .toc and reads back — they cause

    ./part1/ch10_resources.tex:56: ==> Fatal error occurred, no output PDF file produced!

The skeleton chapters carry section titles generated from the survey, several of which contain
Lean's Unicode, so the substitution landed inside titles.  \ensuremath is robust and works
identically in body text.
"""
import io
import re
import sys
from pathlib import Path

BOOK = Path(__file__).resolve().parent.parent
DIRS = ("front", "part1", "part2", "part3", "back")

# only the simple single-command forms this project's substitution emits
PAT = re.compile(r"\\\((\\[A-Za-z]+|\\mathbb\{[A-Z]\}|_[0-9nk]|\^[0-9n]|\^\{\\dagger\})\\\)")


def main() -> int:
    write = "--write" in sys.argv
    total, touched = 0, []
    for d in DIRS:
        for f in sorted((BOOK / d).glob("*.tex")):
            s = io.open(f, encoding="utf-8", newline="\n").read()
            new, n = PAT.subn(lambda m: "\\ensuremath{%s}" % m.group(1), s)
            if n:
                total += n
                touched.append((f.relative_to(BOOK).as_posix(), n))
                if write:
                    io.open(f, "w", encoding="utf-8", newline="\n").write(new)
    for name, n in touched:
        print(f"  {name}: {n}")
    print(f"{'converted' if write else 'would convert'} {total} in {len(touched)} files")
    return 0


if __name__ == "__main__":
    sys.exit(main())
