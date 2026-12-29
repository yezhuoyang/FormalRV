#!/usr/bin/env bash
# The API documentation of the core library (`FormalRV.lean`), written by doc-gen4 from the compiled
# library:
#
#   lake build && bash scripts/build/api_docs.sh OUT
#
# OUT/doc is the site; serve it over HTTP (`python3 -m http.server` in OUT/doc).  Only the modules of
# FormalRV are documented: a name from Mathlib or from Lean appears without a link.  One process loads
# the library once; 1,800 modules take about six minutes and 120 MB.
#
# DOC_GEN4   a checkout of doc-gen4; without it, the tag of `lean-toolchain` is cloned into .lake/doc-gen4.
#            Its build needs a C compiler named `cc`.
# SOURCES    where the "source" links point; the default is the public repository's main branch.
set -euo pipefail

[ $# -eq 1 ] || { echo "usage: api_docs.sh OUT" >&2; exit 2; }
# checked before the long step: the last one needs Python
python3 -c 'import sqlite3' || { echo "api_docs.sh: python3 with sqlite3 is required" >&2; exit 1; }
root=$(cd "$(dirname "$0")/../.." && pwd)
mkdir -p "$1/doc-data"
out=$(cd "$1" && pwd)
sources=${SOURCES:-https://github.com/yezhuoyang/FormalRV/blob/main}
version=$(sed 's/.*://' "$root/lean-toolchain" | tr -d '[:space:]')
checkout=${DOC_GEN4:-$root/.lake/doc-gen4}

[ -d "$checkout" ] || git clone --quiet --depth 1 --branch "$version" https://github.com/leanprover/doc-gen4 "$checkout"
(cd "$checkout" && lake build doc-gen4)
tool=$(cd "$checkout" && pwd)/.lake/build/bin/doc-gen4

cd "$root"
rm -f "$out/api-docs.db"
lake env "$tool" bibPrepass --build "$out" --none
lake env "$tool" genCore --build "$out" FormalRV api-docs.db
# `genCore` records no source address, because it is made for Lean's own modules.
python3 - "$out/api-docs.db" "$sources" <<'PY'
import sqlite3, sys
with sqlite3.connect(sys.argv[1]) as db:
    db.execute("UPDATE modules SET source_url = ? || '/' || replace(name, '.', '/') || '.lean'", (sys.argv[2],))
PY
lake env "$tool" fromDb --build "$out" "$out/api-docs.db"
