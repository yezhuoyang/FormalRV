#!/usr/bin/env python3
r"""Refuse non-ASCII inside \li{...} (inline \lstinline).

WHY.  A display listing goes through extract.py, which substitutes the codepoints the code
face cannot set (see tools/glyphmap.json).  Hand-written INLINE Lean does not: whatever you
type reaches listings directly.  With the glyphmap literate table active, a non-ASCII
character inside \lstinline makes lualatex die with

    ! Improper alphabetic constant.

reported at the END of the file — so the whole chapter looks broken.  Chapter 1 and the Lean
appendix both hit this.

Use maths instead (\(\exists c,\ \mathit{Pre}\ c\)) or \id{...} for a plain monospace name.
"""
import io
import re
import sys
from pathlib import Path

BOOK = Path(__file__).resolve().parent.parent
PAT = re.compile(r"\\li\{([^}]*)\}")
DIRS = ("front", "part1", "part2", "part3", "back")


def main() -> int:
    # This tool prints the very characters it is complaining about, and the default Windows
    # console encoding (cp1252) cannot encode them.
    for stream in (sys.stdout, sys.stderr):
        try:
            stream.reconfigure(encoding="utf-8", errors="replace")
        except (AttributeError, ValueError):
            pass

    bad = []
    for d in DIRS:
        for f in sorted((BOOK / d).glob("*.tex")):
            for i, line in enumerate(io.open(f, encoding="utf-8", errors="replace"), 1):
                for m in PAT.finditer(line):
                    offenders = {c for c in m.group(1) if ord(c) > 127}
                    if offenders:
                        bad.append((f.relative_to(BOOK).as_posix(), i, m.group(0), offenders))

    if bad:
        print("LINT FAILED — non-ASCII inside \\li{...} (inline listings).")
        print("This makes lualatex die with '! Improper alphabetic constant' at end of file.")
        print("Use maths, or \\id{...} for a plain monospace name.\n")
        for f, i, snippet, chars in bad:
            shown = " ".join(f"{c} (U+{ord(c):04X})" for c in sorted(chars))
            print(f"  {f}:{i}")
            print(f"      {snippet}")
            print(f"      offending: {shown}")
        return 1

    print("lint ok — no non-ASCII inside inline listings")
    return 0


if __name__ == "__main__":
    sys.exit(main())
