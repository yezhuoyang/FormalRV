#!/usr/bin/env python3
r"""Wrap maths in section titles with \texorpdfstring.

WHY.  hyperref builds a PDF bookmark from every section title, and a bookmark is plain text —
it cannot contain maths.  Feeding it \ensuremath makes hyperref try arithmetic on the title:

    ./part1/ch10_resources.tex:56: Improper alphabetic constant.
    ./part1/ch10_resources.tex:56: Missing = inserted for \ifnum.
    ==> Fatal error occurred, no output PDF file produced!

\texorpdfstring{<for the page>}{<for the bookmark>} gives hyperref an ASCII fallback.  This is
the same family as the earlier \li-in-a-moving-argument bug: a section title is not ordinary
text, and this book's generated titles are full of Lean notation.
"""
import io
import re
import sys
from pathlib import Path

BOOK = Path(__file__).resolve().parent.parent
DIRS = ("front", "part1", "part2", "part3", "back")

# ASCII rendering for the bookmark, per command that actually occurs in a title here.
ASCII = {
    r"\Sigma": "Sigma", r"\lceil": "ceil(", r"\rceil": ")",
    r"\ell": "l", r"\rho": "rho", r"\cdot": ".", r"\geq": ">=",
    r"\mathbb{N}": "N", r"^6": "^6",
}

SECTION = re.compile(r"(\\(?:sub)*section\*?\{)(.+)(\})\s*$")
ENSURE = re.compile(r"\\ensuremath\{([^{}]*(?:\{[^{}]*\}[^{}]*)*)\}")


def main() -> int:
    for st in (sys.stdout, sys.stderr):
        try: st.reconfigure(encoding='utf-8', errors='replace')
        except (AttributeError, ValueError): pass

    write = "--write" in sys.argv
    n = 0
    for d in DIRS:
        for f in sorted((BOOK / d).glob("*.tex")):
            lines = io.open(f, encoding="utf-8", newline="\n").readlines()
            out, changed = [], False
            for ln in lines:
                m = SECTION.match(ln)
                if not m or "\\ensuremath" not in ln:
                    out.append(ln)
                    continue
                head, title, tail = m.groups()
                plain = ENSURE.sub(lambda mm: ASCII.get(mm.group(1), mm.group(1).lstrip("\\")), title)
                # the bookmark string must be pure text
                plain = plain.replace("\\^{}", "^").replace("\\", "")
                out.append(f"{head}\\texorpdfstring{{{title}}}{{{plain}}}{tail}\n")
                changed = True
                n += 1
                print(f"  {f.relative_to(BOOK).as_posix()}: {plain[:70]}")
            if changed and write:
                io.open(f, "w", encoding="utf-8", newline="\n").writelines(out)
    print(f"{'wrapped' if write else 'would wrap'} {n} section titles")
    return 0


if __name__ == "__main__":
    sys.exit(main())
