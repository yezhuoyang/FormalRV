#!/usr/bin/env python3
# ══════════════════════════════════════════════════════════════════════════════════════════
#  gen_skeleton.py — turn the surveyed chapter outline into buildable chapter stubs.
#
#  Run once to lay out the book; it NEVER overwrites a chapter that already has prose in it
#  (it checks for the STUB marker), so it is safe to re-run after the outline changes.
#
#      python tools/gen_skeleton.py path/to/survey.json
#
#  Each generated chapter carries its learning objectives, its section headings, the Lean
#  sources it is to be written from, its figure slots and its exercises — everything an
#  author (or a reviewer deciding whether the plan is right) needs, before a word of prose
#  exists.
# ══════════════════════════════════════════════════════════════════════════════════════════

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

BOOK = Path(__file__).resolve().parent.parent
STUB = "% ==== GENERATED CHAPTER STUB"

DIFF = {"easy": "", "medium": r"\diffA", "hard": r"\diffB", "research": r"\diffC"}


def tex(s: str) -> str:
    """Escape prose coming from the outline for LaTeX."""
    s = s.replace("\\", "/").replace("&", r"\&").replace("%", r"\%")
    s = s.replace("#", r"\#").replace("_", r"\_").replace("^", r"\^{}")
    s = s.replace("~", r"\textasciitilde{}")
    s = s.replace("→", r"$\to$").replace("⇒", r"$\Rightarrow$")
    return s


# Slugs are FIXED HERE rather than derived from titles.  A derived slug changes whenever the
# title is reworded, which renames the file and silently breaks every \Cref to that chapter.
# These also become the \label{ch:...} anchors, so they are part of the book's stable API.
SLUGS = {
    1: "overview",        2: "first_program",   3: "syntax",         4: "elaboration",
    5: "semantics",       6: "proving",         7: "measurement",    8: "specnorm",
    9: "vacuity",        10: "resources",      11: "shor_math",     12: "arithmetic",
   13: "qft",            14: "ge2021",         15: "windowed",      16: "gidney2025",
   17: "endtoend",       18: "ppm",            19: "lattice",       20: "ftresources",
   21: "vm",             22: "syscalls",       23: "descent",
}

PART_TITLES = {
    1: "The Logical Level: Syntax, Semantics, Proof",
    2: "Shor's Algorithm and the Optimized Gadgets",
    3: "Compilation, Fault Tolerance and Systems",
}


def slug(n: int) -> str:
    return SLUGS[n]


def render(ch: dict, partdir: str) -> str:
    n = ch["number"]
    L = []
    a = L.append
    a(STUB + " — replace the body with prose; keep the label. ====")
    a(r"\chapter{%s}" % tex(ch["title"]))
    a(r"\label{ch:%s}" % slug(n))
    a("")
    a(r"\begin{tcolorbox}[breakable,enhanced,colback=black!2,colframe=black!25,boxrule=0.4pt,"
      r"arc=1pt,left=8pt,right=6pt,top=5pt,bottom=5pt,"
      r"fonttitle=\sffamily\bfseries\small,coltitle=black!70,colbacktitle=black!5,"
      r"title={WHAT THIS CHAPTER TEACHES}]")
    a(r"\begin{itemize}[leftmargin=1.2em,itemsep=2pt]")
    for o in ch.get("objectives", []):
        a(r"  \item %s" % tex(o))
    a(r"\end{itemize}")
    a(r"\end{tcolorbox}")
    a("")
    for sec in ch.get("sections", []):
        # outline sections arrive as "3.2 GExpr: ...."; strip the number, LaTeX supplies it
        title = re.sub(r"^\d+(\.\d+)*\s*", "", sec)
        a(r"\section{%s}" % tex(title))
        a("")
        a(r"%% TODO")
        a("")
    if ch.get("lean_sources"):
        a(r"\begin{inthetree}[sources this chapter is written from]")
        a(r"\begin{itemize}[leftmargin=1.2em,itemsep=1pt]")
        for s in ch["lean_sources"]:
            a(r"  \item \file{%s}" % tex(s))
        a(r"\end{itemize}")
        a(r"\end{inthetree}")
        a("")
    if ch.get("diagrams"):
        a(r"%% FIGURE SLOTS: " + ", ".join(tex(d) for d in ch["diagrams"]))
        a("")
    if ch.get("exercises"):
        a(r"\section*{Exercises}")
        a(r"\addcontentsline{toc}{section}{Exercises}")
        a("")
        for ex in ch["exercises"]:
            d = DIFF.get(str(ex.get("difficulty", "")).lower(), "")
            a(r"\begin{exercise}%s" % (("[%s]" % d) if d else ""))
            a(tex(ex["prompt"]))
            a(r"\end{exercise}")
            a("")
    return "\n".join(L) + "\n"


def main() -> int:
    survey = json.loads(Path(sys.argv[1]).read_text(encoding="utf-8"))
    outline = survey["outline"]

    plan, wrote, kept = [], 0, 0
    for pi, part in enumerate(outline["parts"], start=1):
        partdir = f"part{min(pi, 3)}"
        for ch in part["chapters"]:
            n = ch["number"]
            path = BOOK / partdir / f"ch{n:02d}_{slug(n)}.tex"
            plan.append((pi, part["part"], path.relative_to(BOOK).as_posix()))
            path.parent.mkdir(parents=True, exist_ok=True)
            if path.exists() and STUB not in path.read_text(encoding="utf-8"):
                kept += 1                      # has real prose — never clobber
                continue
            path.write_text(render(ch, partdir), encoding="utf-8", newline="\n")
            wrote += 1

    # book.tex's \include list, regenerated so the two cannot drift
    lines = []
    lastpart = None
    for pi, pname, rel in plan:
        if pi != lastpart:
            lines.append("")
            lines.append("% " + "=" * 88)
            lines.append(r"\part{%s}" % PART_TITLES[min(pi, 3)])
            lines.append("% " + "=" * 88)
            lastpart = pi
        lines.append(r"\include{%s}" % rel[:-4])
    (BOOK / "chapters.tex").write_text(
        "% GENERATED by tools/gen_skeleton.py — the book's chapter list.\n"
        "% Edit the outline and regenerate; do not hand-edit.\n"
        + "\n".join(lines).lstrip("\n") + "\n",
        encoding="utf-8", newline="\n")

    print(f"{wrote} stubs written, {kept} chapters with prose left untouched")
    print(f"chapters.tex lists {len(plan)} chapters")
    return 0


if __name__ == "__main__":
    sys.exit(main())
