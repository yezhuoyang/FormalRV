# ═══════════════════════════════════════════════════════════════════════════════════════════
#  Textbook build.
#
#    make            extract listings from the Lean tree, then build the PDF
#    make pdf        build the PDF only (assumes snippets/ is current)
#    make extract    re-extract listings and refresh snippets.lock
#    make check      FAIL if the Lean tree has moved under the book  (run this in CI)
#    make list       show every citation, grouped by source file
#    make clean      remove build artefacts (keeps the PDF)
#    make distclean  remove everything generated, including snippets/
#
#  The `check` target is the point of the whole arrangement: it makes staleness a build
#  failure instead of a reader's problem.  See tools/extract.py.
# ═══════════════════════════════════════════════════════════════════════════════════════════

PYTHON  ?= python
LATEXMK ?= latexmk
MAIN     = book

.PHONY: all pdf extract check list clean distclean watch logcheck lint chapters chapter

all: lint extract pdf logcheck

pdf:
	$(LATEXMK) -lualatex -e '$$lualatex=q/lualatex %O --disable-installer %S/' -interaction=nonstopmode -file-line-error $(MAIN).tex

# ── BUILD CHAPTER BY CHAPTER.  Do this first when something is wrong. ───────────────────────
#  A whole-book pass takes minutes and, if any one chapter deadlocks, produces NOTHING — no
#  error, no page, no indication which file is at fault (see the README's deadlock section).
#  Per-chapter builds turn that into a PASS/FAIL table in comparable wall-clock time, and give
#  readable per-chapter PDFs in build/ regardless of whether the whole book links up.
#
#      make chapters                       # all 29 files -> chapters.status
#      make chapters FILTER=part2          # just Part II
#      make chapter CH=part1/ch03_syntax   # one file -> build/ch03_syntax.pdf
#
#  Cross-references to other chapters resolve to `??' in a single-chapter build. That is
#  expected; only the whole-book build resolves them.
FILTER ?=
chapters:
	@bash tools/build_chapters.sh $(FILTER)

CH ?= part1/ch01_overview
chapter:
	@mkdir -p build
	lualatex -interaction=nonstopmode --disable-installer -halt-on-error -output-directory=build \
	  -jobname=$(notdir $(CH)) "\def\CHAPTER{$(CH)}\input{onechapter}"
	@echo "--- $(notdir $(CH)) ---"
	@test "$$(tail -c 30 build/$(notdir $(CH)).pdf | strings | tail -1)" = "%%EOF" \
	  && echo "complete: build/$(notdir $(CH)).pdf" \
	  || (echo "INCOMPLETE (no %%EOF) — deadlock or fatal error"; exit 1)

# ── Read the log properly. ─────────────────────────────────────────────────────────────────
#  latexmk in nonstopmode returns 0 on a document that emitted real LaTeX errors, and MiKTeX
#  prefixes each error with an ABSOLUTE PATH — so the habitual `grep -E "^(\./|!)" book.log`
#  matches nothing and the build looks clean.  A `\backepsilon already defined' cascade hid
#  behind exactly that for most of a session.  Grep for the message text instead, and fail.
logcheck:
	@echo "--- log check ---"
	@! grep -aE "LaTeX Error|Undefined control sequence|Missing character" $(MAIN).log \
	  || (echo "^^ FIX THESE"; exit 1)
	@echo "no LaTeX errors, no undefined macros, no missing glyphs"
	@grep -ac "Overfull" $(MAIN).log | sed 's/^/overfull boxes: /'
	@grep -a "LaTeX Warning: Reference" $(MAIN).log | sort -u | head -20 || true

lint:
	@bash tools/lint_moving_args.sh
	@$(PYTHON) tools/lint_inline_unicode.py

extract:
	$(PYTHON) tools/extract.py

check:
	$(PYTHON) tools/extract.py --check

list:
	$(PYTHON) tools/extract.py --list

watch:
	$(LATEXMK) -lualatex -pvc -interaction=nonstopmode $(MAIN).tex

clean:
	$(LATEXMK) -c $(MAIN).tex
	-rm -f $(MAIN).bbl $(MAIN).run.xml $(MAIN).idx $(MAIN).ind $(MAIN).ilg

distclean: clean
	$(LATEXMK) -C $(MAIN).tex
	-rm -rf snippets
