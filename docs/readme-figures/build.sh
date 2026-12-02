#!/bin/sh
# Renders the figures of the root README from src/ into this folder:
#   design.svg, results.svg, layer-1-prog.svg .. layer-4-sysprog.svg   latex + dvisvgm
#   pipeline.gif                                                        pdflatex + Ghostscript + ImageMagick
# Needs a TeX Live with dvisvgm, Ghostscript (gs) and ImageMagick 7 (magick). Run from anywhere.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/readme-figures.XXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$here/src"

fail() { grep -n '^!' -A6 "$work/$1.log" >&2 || tail -20 "$work/$1.log" >&2; exit 1; }

# svg NAME: every page of src/NAME.tex as $work/NAME-<page>.svg, glyphs drawn as paths
svg() {
  latex -interaction=nonstopmode -halt-on-error -output-directory="$work" "$1.tex" >/dev/null || fail "$1"
  dvisvgm --no-fonts --exact-bbox -p 1- "$work/$1.dvi" -o "$work/$1-%p.svg" >/dev/null 2>&1
}

svg design;  cp "$work/design-1.svg"  "$here/design.svg"
svg results; cp "$work/results-1.svg" "$here/results.svg"
svg layers
cp "$work/layers-1.svg" "$here/layer-1-prog.svg"
cp "$work/layers-2.svg" "$here/layer-2-qppm.svg"
cp "$work/layers-3.svg" "$here/layer-3-qec.svg"
cp "$work/layers-4.svg" "$here/layer-4-sysprog.svg"

# The animation: one PDF page per frame, held for the given hundredths of a second.
pdflatex -interaction=nonstopmode -halt-on-error -output-directory="$work" pipeline.tex >/dev/null || fail pipeline
gs -q -sDEVICE=png16m -r160 -dTextAlphaBits=4 -dGraphicsAlphaBits=4 -o "$work/frame-%02d.png" "$work/pipeline.pdf"
set --
i=1
for hold in 350 450 300 500 500 500 500 450 650; do
  set -- "$@" -delay "$hold" "$work/frame-$(printf %02d "$i").png"
  i=$((i + 1))
done
magick -loop 0 "$@" -resize 1100x -colors 128 -layers Optimize "$here/pipeline.gif"

ls -l "$here"/*.svg "$here"/pipeline.gif
