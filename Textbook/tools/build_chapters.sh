#!/bin/bash
# Compile every chapter, front-matter file and appendix INDIVIDUALLY, and print a PASS/FAIL
# table.  Results are appended line-by-line to chapters.status as they finish, so progress is
# visible immediately (a redirected bash loop is block-buffered otherwise).
#
#     bash tools/build_chapters.sh            # everything
#     bash tools/build_chapters.sh part1      # just Part I
#
# PASS means the standalone PDF ends in %%EOF.  Anything else is FAIL, and the per-chapter
# .log is left in build/ for inspection.
#
# WHY: a whole-book pass takes minutes and yields nothing at all when one chapter deadlocks —
# no error, no page, no indication which file.  Per-chapter builds turn that into a table.
set -u
cd "$(dirname "$0")/.." || exit 1

FILTER="${1:-}"
TMO="${CHAPTER_TIMEOUT:-180}"
OUT=build
mkdir -p "$OUT"
: > chapters.status

FILES=$(ls front/title.tex front/preface.tex front/howtoread.tex \
           part1/ch*.tex part2/ch*.tex part3/ch*.tex \
           back/appendix_*.tex 2>/dev/null)
[ -n "$FILTER" ] && FILES=$(echo "$FILES" | grep "$FILTER")

pass=0; fail=0
for f in $FILES; do
  base=$(basename "$f" .tex)
  stem=${f%.tex}
  rm -f "$OUT/$base.pdf" "$OUT/$base.log" "$OUT/$base.aux"
  start=$(date +%s)
  timeout "$TMO" lualatex -interaction=nonstopmode --disable-installer -halt-on-error \
      -output-directory="$OUT" -jobname="$base" \
      "\\def\\CHAPTER{$stem}\\input{onechapter}" >/dev/null 2>&1
  rc=$?
  secs=$(( $(date +%s) - start ))
  trailer=$(tail -c 30 "$OUT/$base.pdf" 2>/dev/null | strings | tail -1)
  pages=$(grep -oaP 'Output written on .*\(\K[0-9]+' "$OUT/$base.log" 2>/dev/null | tail -1)
  if [ "$trailer" = "%%EOF" ]; then
    printf 'PASS  %-28s %4ss  %sp\n' "$base" "$secs" "${pages:-?}" | tee -a chapters.status
    pass=$((pass+1))
  else
    why="rc=$rc"
    [ "$rc" = "124" ] && why="DEADLOCK (timed out at ${TMO}s)"
    grep -aq 'LaTeX Error' "$OUT/$base.log" 2>/dev/null && \
      why="error: $(grep -a 'LaTeX Error' "$OUT/$base.log" | head -1 | cut -c1-70)"
    printf 'FAIL  %-28s %4ss  %s\n' "$base" "$secs" "$why" | tee -a chapters.status
    fail=$((fail+1))
  fi
done

printf '\n%d passed, %d failed\n' "$pass" "$fail" | tee -a chapters.status
[ "$fail" -eq 0 ]
