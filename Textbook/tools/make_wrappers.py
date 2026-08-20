#!/usr/bin/env python3
"""Generate a standalone wrapper .tex per chapter, with a LITERAL \\input path.

    python tools/make_wrappers.py          # writes wrap/<name>.tex for every chapter

WHY LITERAL AND NOT A MACRO.  The obvious harness is one file plus
`lualatex "\\def\\CHAPTER{part1/ch01}\\input{onechapter}"`.  That fails:

    ! Improper alphabetic constant.
    <to be read again> \\@expl@@@filehook@file@pop@assign@@nnnn
    l.48 \\input{\\CHAPTER}

reported at END of the chapter, after it has been read in full — so every chapter looks
broken and the fault is in the harness.  LaTeX's file hooks do arithmetic on the file NAME,
and a macro-valued name breaks them; \\expandafter does not rescue it either.  Writing the
path literally, exactly as book.tex does, sidesteps the whole class.
"""
from pathlib import Path

BOOK = Path(__file__).resolve().parent.parent
WRAP = BOOK / "wrap"

TEMPLATE = """\\documentclass[11pt,openany]{book}
%s\\input{preamble/common}
\\begin{document}
\\mainmatter
\\input{%s}
\\end{document}
"""

# Loading tikz+quantikz is the single most expensive thing in the preamble — measured at over
# 400s on a contended machine, with the document still on page 0.  Most chapters draw nothing,
# so their wrapper asks circuits.sty to skip it.  book.tex never does, so the whole-book build
# always has the full machinery.
LIGHT = "\\def\\LIGHTCIRCUITS{}\n"
DRAWS = ("quantikz", "circfig", "tikzpicture", "tikzcd")


def main() -> None:
    WRAP.mkdir(exist_ok=True)
    files = []
    for d in ("front", "part1", "part2", "part3", "back"):
        for p in sorted((BOOK / d).glob("*.tex")):
            files.append(f"{d}/{p.stem}")

    heavy = []
    for stem in files:
        name = stem.split("/")[-1]
        body = (BOOK / f"{stem}.tex").read_text(encoding="utf-8", errors="replace")
        draws = any(k in body for k in DRAWS)
        if draws:
            heavy.append(name)
        (WRAP / f"{name}.tex").write_text(
            TEMPLATE % ("" if draws else LIGHT, stem), encoding="utf-8", newline="\n")

    print(f"wrote {len(files)} wrappers to wrap/")
    print(f"  {len(heavy)} load tikz/quantikz: {', '.join(heavy) if heavy else '(none)'}")
    print(f"  {len(files) - len(heavy)} build in light mode (no circuit machinery)")


if __name__ == "__main__":
    main()
