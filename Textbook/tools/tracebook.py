#!/usr/bin/env python3
r"""Instrument the whole book so a looping build names the file it died in.

The book's .log is buffered.  When lualatex loops, the log stops growing and its last entry is
whatever happened to be flushed — which can be many files earlier than TeX's real position.
Reading the log tail as "where it hung" is how a whole debugging session goes sideways.

`\immediate\write` to a private stream is flushed at once, so trace.txt's final line is the
file TeX actually reached.

    python tools/tracebook.py          # writes tracebook.tex + chapters_traced.tex
    lualatex -interaction=nonstopmode tracebook.tex
    tail -3 trace.txt
"""
import re
from pathlib import Path

BOOK = Path(__file__).resolve().parent.parent


def marker(name: str) -> str:
    return "\\immediate\\write\\tracefile{ENTER %s}%%\n" % name


def main() -> None:
    chapters = (BOOK / "chapters.tex").read_text(encoding="utf-8")
    chapters = re.sub(
        r"\\include\{([^}]+)\}",
        lambda m: marker(m.group(1)) + "\\include{%s}" % m.group(1),
        chapters,
    )
    (BOOK / "chapters_traced.tex").write_text(chapters, encoding="utf-8", newline="\n")

    book = (BOOK / "book.tex").read_text(encoding="utf-8")
    book = book.replace(
        "\\begin{document}",
        "\\newwrite\\tracefile\n\\immediate\\openout\\tracefile=trace.txt\n\\begin{document}",
        1,
    )
    for f in ["front/title", "front/preface", "front/howtoread",
              "back/appendix_lean", "back/appendix_notation", "back/appendix_map"]:
        book = book.replace("\\include{%s}" % f, marker(f) + "\\include{%s}" % f)
    book = book.replace("\\tableofcontents", marker("tableofcontents") + "\\tableofcontents")
    book = book.replace("\\input{chapters}", "\\input{chapters_traced}")
    book = book.replace("\\printindex", marker("printindex") + "\\printindex")
    book = book.replace(
        "\\end{document}",
        "\\immediate\\write\\tracefile{REACHED END}\\immediate\\closeout\\tracefile\n"
        "\\end{document}",
    )
    (BOOK / "tracebook.tex").write_text(book, encoding="utf-8", newline="\n")
    print("wrote tracebook.tex and chapters_traced.tex")


if __name__ == "__main__":
    main()
