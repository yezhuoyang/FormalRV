#!/usr/bin/env python3
"""Insert flushing trace markers into a chapter, so a looping build reveals its last good line.

The book's log is buffered: when lualatex loops, the log simply stops growing and the last
entry is tens of lines before the real position.  `\\immediate\\write` to a separate stream is
flushed by TeX at once, so the trace file's final line is the last paragraph TeX actually got
through.

    python tools/tracepoints.py front/preface.tex > /tmp/traced.tex
    lualatex ... '\\input{/tmp/traced}'
    tail -1 trace.txt        # -> the last line number TeX passed
"""
import sys
from pathlib import Path

src = Path(sys.argv[1])
lines = src.read_text(encoding="utf-8").splitlines()

# NOTE: \typeout, NOT \immediate\write to a file.  TeX's file writes did not flush on this
# platform (trace.txt stayed 0 bytes through an entire run), and the .log is buffered in
# 84 KiB chunks.  \typeout goes to STDOUT, which survives redirection to a file unbuffered —
# so the last marker you see really is the last line TeX got through.
out = [r"\newcommand{\TP}[1]{\typeout{PASSED line #1}}"]

depth = 0
for i, ln in enumerate(lines, start=1):
    s = ln.strip()
    # Only place a marker at paragraph boundaries outside environments — a \write inside a
    # tabular cell, a listing, or a maths display would itself be an error.
    if s.startswith(r"\begin{"):
        depth += 1
    out.append(ln)
    if s.startswith(r"\end{"):
        depth = max(0, depth - 1)
    if depth == 0 and s == "":
        out.append(r"\TP{%d}" % i)

out.append(r"\typeout{REACHED END}")

# Write to the destination as UTF-8 explicitly.  The chapters contain Unicode maths, and the
# default Windows console encoding (cp1252) cannot encode it — piping to stdout dies with
# UnicodeEncodeError after doing all the work.
if len(sys.argv) > 2:
    Path(sys.argv[2]).write_text("\n".join(out) + "\n", encoding="utf-8", newline="\n")
    raise SystemExit(0)
try:
    sys.stdout.reconfigure(encoding="utf-8")
except AttributeError:
    pass
sys.stdout.write("\n".join(out) + "\n")
