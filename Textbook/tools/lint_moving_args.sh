#!/bin/bash
# Refuse \li (= \lstinline) anywhere LaTeX re-scans or writes out its argument.
#
# WHY THIS EXISTS.  \lstinline reads its argument verbatim by changing catcodes, which is
# impossible in an argument LaTeX writes to an auxiliary file and reads back (\section ->
# .toc, \caption -> .lof) or expands twice (a tcolorbox `title=`, i.e. our box environments'
# optional argument).
#
# The failure mode is the worst kind: no error, no warning, no timeout.  lualatex spins at
# 100% CPU forever, and because the .log is buffered in 84 KiB chunks it simply STOPS GROWING
# — so the last log entry names an innocent file tens of pages before the real culprit.  Nine
# such sites (five \subsection titles, three box titles, one \circfig caption) cost hours of
# debugging here, with the log pointing at the preface the whole time.
#
# Use \id{...} in these positions: plain monospace, no listings machinery, safe anywhere.
# \texorpdfstring does NOT help — the TeX branch still holds \lstinline and is still what gets
# written to the .toc.
set -u
cd "$(dirname "$0")/.." || exit 1

PAT='\(section\|subsection\|subsubsection\|paragraph\|chapter\|caption\|circfig\)[*]\?{[^}]*\\li{'
BOXPAT='begin{[a-z]*}\[[^]]*\\li{'

hits=$(grep -rn "$PAT" front part1 part2 part3 back --include='*.tex' 2>/dev/null)
hits="$hits
$(grep -rn "$BOXPAT" front part1 part2 part3 back --include='*.tex' 2>/dev/null)"
hits=$(echo "$hits" | grep -v '^$')

if [ -n "$hits" ]; then
  echo "LINT FAILED — \\li inside a moving or re-scanned argument."
  echo "This will make lualatex spin forever with no error. Use \\id{...} instead."
  echo
  echo "$hits"
  exit 1
fi
echo "lint ok — no \\li in section titles, captions or box titles"
