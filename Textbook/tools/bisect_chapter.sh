#!/bin/bash
# Find the first line of a chapter that makes the real book preamble loop.
#
#   bash tools/bisect_chapter.sh part1/ch01_overview.tex [timeout_seconds]
#
# Truncation bisect, not tracing: TeX's \immediate\write to a file does not reliably flush on
# this platform, and the .log is buffered in 84 KiB chunks — so neither tells you where TeX is.
# Compiling a prefix of the file does.
set -u
cd "$(dirname "$0")/.." || exit 1
SRC="$1"
TMO="${2:-300}"
TOTAL=$(wc -l < "$SRC")
echo "bisecting $SRC ($TOTAL lines, timeout ${TMO}s)"

mk() {
  head -n "$1" "$SRC" > frag_body.tex
  {
    sed -n '1,/^\\begin{document}/p' tracerun.tex | sed 's/^\\begin{document}$//'
    echo '\begin{document}'
    echo '\mainmatter'
    echo '\input{frag_body}'
    echo '\end{document}'
  } > frag.tex
  timeout "$TMO" lualatex -interaction=nonstopmode -jobname=frag frag.tex >/dev/null 2>&1
  return $?
}

mk "$TOTAL"; rc=$?
if [ $rc -ne 124 ]; then echo "WHOLE FILE COMPILES (exit $rc) — the loop is elsewhere"; exit 0; fi
echo "  full file -> LOOPS, bisecting"

lo=1; hi=$TOTAL
while [ $((hi - lo)) -gt 1 ]; do
  mid=$(( (lo + hi) / 2 ))
  mk "$mid"; rc=$?
  if [ $rc -eq 124 ]; then hi=$mid; else lo=$mid; fi
  echo "  <=$mid : $([ $rc -eq 124 ] && echo LOOP || echo ok)   [lo=$lo hi=$hi]"
done
echo
echo "FIRST LOOPING LINE: $hi"
sed -n "$((hi>4?hi-4:1)),$((hi+2))p" "$SRC" | cat -n
