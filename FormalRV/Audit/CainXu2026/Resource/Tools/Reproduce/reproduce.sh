#!/bin/bash
# Reproduce the Cain-Xu program's lower stages, its compiled listing and the resource VM's verdict at the
# paper point from a clone.  Run from the repository root after building (OCaml 5.3 with zarith, Lean's lake):
#   lake build nexpr_canon
#   dune build --root compiler bin/prog_passes.exe bin/prepare_qec.exe bin/qec_sys_staged.exe
#   dune build --root ftq_vm/ocaml ./resource_vm.exe
# usage: FormalRV/Audit/CainXu2026/Resource/Tools/Reproduce/reproduce.sh OUT_DIR [stages|listing|vm|all]
#   stages   .prog -> .qppm (prog_passes) -> .qec (prepare_qec, LP24), compared with the installed stages
#   listing  .qec -> .sysprog (the staged compiler, scripts/regenerate_paper_listings.py), compared with the
#            installed CainXu2026.sysprog/ (Git LFS: run `git lfs pull` first); about 15 min and 11 GB
#   vm       the resource VM on the installed listing at the paper point, by the program's pieces
#            (../Sensitivity/cx_plan.py), one VM process per piece; about 2 h in sequence, 4.5 GB a piece
# A step stops at the first difference.  Every comparison is of the text without carriage returns.
set -u
OUT=${1:?usage: reproduce.sh OUT_DIR [stages|listing|vm|all]}; STEP=${2:-all}
PY=${PYTHON:-python}
Q=FormalRV/Audit/CainXu2026
K=$Q/Resource/System/Full
B=compiler/_build/default/bin
VM=ftq_vm/ocaml/_build/default/resource_vm.exe
[ -f lakefile.toml ] && [ -d $Q ] || { echo "run from the repository root"; exit 2; }
mkdir -p "$OUT"
digest() { tr -d '\r' < "$1" | md5sum | cut -c1-32; }
joined() { $PY -I scripts/program_sources.py join "$1" "$2" > /dev/null || exit 1; }
same() {
  local a b; a=$(digest "$1"); b=$(digest "$2")
  if [ "$a" = "$b" ]; then echo "  same text ($a): $2"; else echo "  DIFFERS: $1 ($a) and $2 ($b)"; exit 1; fi
}
run() { [ "$STEP" = "$1" ] || [ "$STEP" = all ]; }

if run stages; then
  echo "== stages"
  S=$OUT/stages; mkdir -p "$S"
  $B/prog_passes.exe out "$S" CainXu2026 || exit 1
  $B/prepare_qec.exe "$S/CainXu2026.qppm" --code LP24 --distance 24 \
    --codes-from FormalRV/Audit/Resource/PaperInputs/components/CainXu2026Codes/LP24/extraction.qec --requires \
    --opt synth-rotations --opt grid-layers --opt fuse-cx --opt fuse-cz --opt fuse-ccz --opt fuse-toffoli \
    --opt dead-port-read --opt fuse-cx-pair --opt reset-read --opt fuse-hcxh --opt autoccz --opt fuse-fanout \
    -o "$S/CainXu2026.qec" > "$S/prepare_qec.log" 2>&1 || { tail -5 "$S/prepare_qec.log"; exit 1; }
  joined $Q/CainXu2026.qppm "$S/installed.qppm"; joined $Q/CainXu2026.qec "$S/installed.qec"
  same "$S/CainXu2026.qppm" "$S/installed.qppm"
  same "$S/CainXu2026.qec" "$S/installed.qec"
fi

if run listing || run vm; then
  if head -c 200 $Q/CainXu2026.sysprog/sources | grep -q 'git-lfs'; then
    echo "CainXu2026.sysprog/ holds Git LFS pointers: run \`git lfs install && git lfs pull\` first"; exit 2
  fi
fi

if run listing; then
  echo "== listing (the staged compiler; FORMALRV_HEAP_BUDGET_MB=${FORMALRV_HEAP_BUDGET_MB:-8500}, SYSC_C5=${SYSC_C5:-off})"
  FORMALRV_HEAP_BUDGET_MB=${FORMALRV_HEAP_BUDGET_MB:-8500} SYSC_C5=${SYSC_C5:-off} OCAMLRUNPARAM=${OCAMLRUNPARAM:-s=8M} \
    $PY scripts/regenerate_paper_listings.py --papers CainXu2026 --out "$OUT/listing" || exit 1
  joined $Q/CainXu2026.sysprog "$OUT/listing/installed.sysprog"
  same "$OUT/listing/CainXu2026/CainXu2026.sysprog" "$OUT/listing/installed.sysprog"
fi

if run vm; then
  echo "== vm (the installed listing, the paper point, by pieces)"
  P=$OUT/pieces; mkdir -p "$P"
  joined $Q/CainXu2026.sysprog "$P/listing.sysprog"
  for pm in $($PY -I $Q/Resource/Tools/Sensitivity/cx_plan.py "$P/listing.sysprog"); do
    p=${pm%:*}; id=${p/./i}
    case $p in *.*) args="--statement ${p%%.*} --inner ${p##*.}" ;; *) args="--statement $p" ;; esac
    OCAMLRUNPARAM=s=8M,o=30 FORMALRV_VM_ACTUAL_SERVICES=1 FORMALRV_VM_STRUCTURE_LIMIT=4000000000 \
      $VM "$P/listing.sysprog" --json --validate-resources --provenance --inputs $K/CainXu2026.paper_point.inputs \
      $args > "$P/$id.json" 2> "$P/$id.err"
    echo "  piece $p: $(grep -o '"status": *"[A-Z_]*"' "$P/$id.json" | head -1)" \
      "$(grep -o '"runtime_upper_bound_ns": *[0-9]*' "$P/$id.json" | head -1)" \
      "$(grep -o '"peak_qubits_upper_bound": *[0-9]*' "$P/$id.json" | head -1)"
    grep -q '"RESOURCE_VALIDATED"' "$P/$id.json" || { echo "  piece $p is not validated: $P/$id.json"; exit 1; }
  done
  echo "  every piece RESOURCE_VALIDATED; the program's runtime bound is the last top-level statement's"
fi
