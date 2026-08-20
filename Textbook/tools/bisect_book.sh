#!/bin/bash
# Binary-search the book over CHAPTERS to find the one that loops.
#
#   bash tools/bisect_book.sh [timeout_seconds] > bisect_book.out 2>&1
#
# Why chapters and not lines, and why truncation and not tracing:
#   * The .log is buffered in 84 KiB chunks, so its last entry is NOT where TeX is.  Reading
#     the log tail as the hang site sent this investigation to the wrong file twice.
#   * TeX's \immediate\write to a file does not reliably flush on this platform either
#     (trace.txt stayed 0 bytes through a whole run).
#   Compiling a prefix of the book is the only signal that does not lie.
set -u
cd "$(dirname "$0")/.." || exit 1
TMO="${1:-240}"

mapfile -t INC < <(grep -oP '^\\include\{\K[^}]+' chapters.tex)
N=${#INC[@]}
echo "book has $N chapters"

mk() {  # $1 = how many chapters to include
  : > chapters_cut.tex
  for ((i=0; i<$1; i++)); do echo "\\include{${INC[$i]}}" >> chapters_cut.tex; done
  sed 's/\\input{chapters}/\\input{chapters_cut}/' book.tex > bookcut.tex
  rm -f bookcut.aux bookcut.log bookcut.pdf
  timeout "$TMO" lualatex -interaction=nonstopmode -jobname=bookcut bookcut.tex >/dev/null 2>&1
  return $?
}

echo "--- control: 0 chapters (front matter + TOC + appendices only) ---"
mk 0; rc=$?
echo "0 chapters -> $([ $rc -eq 124 ] && echo LOOP || echo "ok (exit $rc)")"
if [ $rc -eq 124 ]; then echo "LOOP IS IN THE FRONT/BACK MATTER, not a chapter"; exit 0; fi

mk "$N"; rc=$?
if [ $rc -ne 124 ]; then echo "ALL $N CHAPTERS COMPILE (exit $rc) — no loop reproduced"; exit 0; fi
echo "all $N -> LOOP; bisecting"

lo=0; hi=$N
while [ $((hi - lo)) -gt 1 ]; do
  mid=$(( (lo + hi) / 2 ))
  mk "$mid"; rc=$?
  echo "  first $mid chapters : $([ $rc -eq 124 ] && echo LOOP || echo ok)   [lo=$lo hi=$hi]"
  if [ $rc -eq 124 ]; then hi=$mid; else lo=$mid; fi
done
echo
echo "FIRST LOOPING CHAPTER: ${INC[$((hi-1))]}"
