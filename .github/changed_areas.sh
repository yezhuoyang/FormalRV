#!/bin/sh
# changed_areas.sh BASE: which areas the change from BASE to HEAD touches, as `area=true|false` lines.
# Every area is touched where BASE is unknown, and by a change of this file or of an action.
set -eu
base="${1:-}"
if git rev-parse --quiet --verify "$base^{commit}" > /dev/null; then
  files=$(git diff --name-only "$base...HEAD")
else
  files=.github/actions
fi

touches() {
  if printf '%s\n' "$files" | grep -qE "^(\.github/(actions|workflows/ci\.yml|changed_areas\.sh)|$2)"; then
    echo "$1=true"
  else
    echo "$1=false"
  fi
}

programs='compiler/|ftq_vm/ocaml/|lean-toolchain|FormalRV/Tools/NExprCanon\.lean|FormalRV/Core/Symbolic/'
touches compiler "$programs|\.github/workflows/compiler\.yml|FormalRV/.*\.(prog|qppm|qec)"
touches vm "$programs|ftq_vm/|FormalRV/Examples/|\.github/workflows/vm\.yml"
touches python "$programs|python/|\.github/workflows/python\.yml"
touches docs "$programs|python/|docs/|FormalRVChallenge/|(.*/)?[A-Za-z]+\.md$|\.github/workflows/docs\.yml"
# A page of the library changes no proof, and a Lean build takes hours.
files=$(printf '%s\n' "$files" | grep -v '\.md$' || true)
touches lean "FormalRV|lakefile\.toml|lake-manifest\.json|lean-toolchain|scripts/lean_checks/|\.github/workflows/lean\.yml"
