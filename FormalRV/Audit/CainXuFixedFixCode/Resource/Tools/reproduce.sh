#!/bin/bash
# Reproduce the CainXuFixedFixCode study from a clone.  Run from the repository root after building:
#   lake build nexpr_canon
#   dune build --root compiler bin/lp_canonical.exe bin/lp_surgery.exe bin/prepare_qec.exe bin/qec_sys_staged.exe \
#     analysis/system_sensitivity/prepare_mapped_qppm.exe
#   dune build --root ftq_vm/ocaml ./resource_vm.exe
# usage: FormalRV/Audit/CainXuFixedFixCode/Resource/Tools/reproduce.sh OUT_DIR [code|relation|stages|listing|vm|windows|layer|layer-listing|all]
#   code      LP24 with its canonical basis from the seed (lp_canonical), compared with Resource/Inputs/LP24c.qec
#   relation  the canonical basis against the baseline's declared LP24 labels, compared with Resource/Code/relation.json
#   stages    .prog -> .qppm (prepare_mapped_qppm --ccx-open) -> .qec (prepare_qec, LP24c), compared with the installed stages
#   listing   .qec -> .sysprog (the staged compiler), compared with the installed listing; about 7 min, 8 GB
#   vm        the resource VM on the installed listing at the paper point, by the program's 18 pieces (about 2 h)
#   windows   a whole column of canonical labels in one window, and a product with a port block: built, certified,
#             compiled, run through the VM.  The VM's walk of the column window takes about 40 cpu-minutes and more
#             than 17 GB; this study has no verdict for the second window (its walk was stopped at 9 GB)
#   layer     the Toffoli layer qclaInitG(12, 0, 12, 1, 23): lowered serially and with windows; the windowed stage's
#             statements and systems by the certificate and every window's obligations (about 15 min, 15 GB); the
#             serial stage compiled and run through the VM
#   layer-listing  after `layer`: the windowed stage compiled and run through the VM.  Not part of `all`: in this
#             study the compile was stopped unfinished after 47 minutes at 7 GB
# Every comparison is of the text without carriage returns.  A step stops at the first difference.
set -u
OUT=${1:?usage: reproduce.sh OUT_DIR [code|relation|stages|listing|vm|windows|layer|layer-listing|all]}; STEP=${2:-all}
PY=${PYTHON:-python3}
Q=FormalRV/Audit/CainXuFixedFixCode
N=CainXuFixedFixCode
I=$Q/Resource/Inputs
BASE=FormalRV/Audit/CainXu2026/Resource/System/Full
POINT=$BASE/CainXu2026.paper_point.inputs
MACHINE=$BASE/CainXu2026.machine
SPEC=$BASE/CainXu2026.sysspec
LP24=FormalRV/Audit/Resource/PaperInputs/components/CainXu2026Codes/LP24/extraction.qec
B=compiler/_build/default/bin
VM=ftq_vm/ocaml/_build/default/resource_vm.exe
SEED="LP24 --name LP24c --d 24 --pivots 0,3,6"
[ -f lakefile.toml ] && [ -d $Q ] || { echo "run from the repository root"; exit 2; }
mkdir -p "$OUT"
digest() { tr -d '\r' < "$1" | md5sum 2>/dev/null | cut -c1-32 || tr -d '\r' < "$1" | md5 -q; }
joined() { $PY -I scripts/program_sources.py join "$1" "$2" > /dev/null || exit 1; }
same() {
  local a b; a=$(digest "$1"); b=$(digest "$2")
  if [ "$a" = "$b" ]; then echo "  same text ($a): $2"; else echo "  DIFFERS: $1 ($a) and $2 ($b)"; exit 1; fi
}
run() { [ "$STEP" = "$1" ] || [ "$STEP" = all ]; }
R1="--opt synth-rotations --opt grid-layers --opt fuse-cx --opt fuse-cz --opt fuse-ccz --opt fuse-toffoli --opt dead-port-read --opt fuse-cx-pair --opt reset-read --opt fuse-hcxh --opt autoccz --opt fuse-fanout"
WIN="--opt surgery-windows --opt lp-windows --opt lp-idle-residual --opt uniform-fixups --opt split-residues --opt window-copies"
SYS="pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,trip-clocks,round-major,peel-first,actual-services,layered-rounds,pack-loops,late-items,adaptive-pitch,independent-trips,fan-ladders,presence-split,dyadic-clocks,min-arms,reserve-maintenance,factory-holds"
verdict() { echo "  $1: $(grep -o '"status": *"[A-Z_]*"' "$2" | head -1) $(grep -o '"runtime_upper_bound_ns": *[0-9]*' "$2" | head -1) $(grep -o '"peak_qubits_upper_bound": *[0-9]*' "$2" | head -1)"; }
# a permissive contract line for every gadget of a .qec, as the baseline's system contracts state them
contracts() {
  local line='  resource { qubits: 1000000000000 total, runtime: 4000000000000000000 ns, gates: 1000000000000 total, factories: 1160 total, decoders: 1000000000000 total, classical_data_bandwidth: 1000000 bits/us, qubit_routing_bandwidth: 1000000 qubits/us, ancilla_bandwidth: 1000000 qubits/us }'
  for g in $(grep -o '^gadget [A-Za-z0-9_]*' "$1" | awk '{print $2}' | sort -u); do echo "spec $g:"; echo "$line"; done
  echo "spec program:"; echo "  resource { qubits: 1000000000000 total, runtime: 4000000000000000000 ns }"
}
# compile a .qec on the baseline's machine and run the VM on the listing: $1 the .qec without its suffix
compile_vm() {
  local stem=$1
  contracts "$stem.qec" > "$stem.sysspec"
  SYSC_CLEAN_MEMO=1 $B/qec_sys_staged.exe "$stem.qec" --machine $MACHINE --system-spec "$stem.sysspec" -o "$stem.sysprog" \
    --maintenance background --opt $SYS,layered-windows > "$stem.out" 2> "$stem.err" || { tail -3 "$stem.err"; exit 1; }
  FORMALRV_VM_ACTUAL_SERVICES=1 $VM "$stem.sysprog" --json --validate-resources --provenance > "$stem.vm.json" 2> "$stem.vm.err"
  verdict "$(basename "$stem")" "$stem.vm.json"
  grep -q '"RESOURCE_VALIDATED"' "$stem.vm.json" || { echo "  not validated: $stem.vm.json"; exit 1; }
}

if run code; then
  echo "== code"
  $B/lp_canonical.exe report $SEED > "$OUT/LP24c.report.json" || exit 1
  $B/lp_canonical.exe emit $SEED -o "$OUT/LP24c.qec" || exit 1
  joined $I/LP24c.qec "$OUT/installed.LP24c.qec"; same "$OUT/LP24c.qec" "$OUT/installed.LP24c.qec"
  same "$OUT/LP24c.report.json" $Q/Resource/Code/LP24c.report.json
fi

if run relation; then
  echo "== relation"
  $B/lp_canonical.exe relate $SEED --against $LP24 --code LP24 > "$OUT/relation.json" || { echo "  the two declarations differ in their checks, or the change of basis is not symplectic"; exit 1; }
  same "$OUT/relation.json" $Q/Resource/Code/relation.json
fi

if run stages; then
  echo "== stages"
  S=$OUT/stages; mkdir -p "$S"
  compiler/_build/default/analysis/system_sensitivity/prepare_mapped_qppm.exe $Q/$N.prog --ccx-open -o "$S/$N.qppm" > "$S/prepare_qppm.log" 2>&1 || { tail -5 "$S/prepare_qppm.log"; exit 1; }
  $B/prepare_qec.exe "$S/$N.qppm" --code LP24c --distance 24 --codes-from $I/LP24c.qec --requires $R1 -o "$S/$N.qec" > "$S/prepare_qec.log" 2>&1 || { tail -5 "$S/prepare_qec.log"; exit 1; }
  joined $Q/$N.qppm "$S/installed.qppm"; joined $Q/$N.qec "$S/installed.qec"
  joined FormalRV/Audit/CainXu2026/CainXu2026.qppm "$S/baseline.qppm"
  same "$S/$N.qppm" "$S/installed.qppm"; same "$S/$N.qppm" "$S/baseline.qppm"; same "$S/$N.qec" "$S/installed.qec"
fi

if run listing; then
  echo "== listing"
  L=$OUT/listing; mkdir -p "$L"
  joined $Q/$N.qec "$L/$N.qec"
  SYSC_CLEAN_MEMO=1 SYSC_C5=off FORMALRV_HEAP_BUDGET_MB=8500 OCAMLRUNPARAM=${OCAMLRUNPARAM:-s=8M} $B/qec_sys_staged.exe "$L/$N.qec" --machine $MACHINE --system-spec $SPEC \
    -o "$L/$N.sysprog" --maintenance background --opt $SYS,distance-loops,call-ranges --point $POINT > "$L/out.txt" 2> "$L/err.txt" || { tail -3 "$L/err.txt"; exit 1; }
  joined $Q/$N.sysprog "$L/installed.sysprog"; same "$L/$N.sysprog" "$L/installed.sysprog"
fi

if run vm; then
  echo "== vm (the installed listing, the paper point, by pieces)"
  P=$OUT/pieces; mkdir -p "$P"
  joined $Q/$N.sysprog "$P/listing.sysprog"
  for p in ${PIECES:-1 2 3 4 5 6.1 6.2 6.3 6.4 6.5 6.6 6.7 6.8 6.9 6.10 6.11 7 8}; do
    id=${p/./i}
    case $p in *.*) args="--statement ${p%%.*} --inner ${p##*.}" ;; *) args="--statement $p" ;; esac
    OCAMLRUNPARAM=s=8M,o=30 FORMALRV_VM_ACTUAL_SERVICES=1 FORMALRV_VM_STRUCTURE_LIMIT=4000000000 \
      $VM "$P/listing.sysprog" --json --validate-resources --provenance --inputs $POINT $args > "$P/$id.json" 2> "$P/$id.err"
    verdict "piece $p" "$P/$id.json"
    grep -q '"RESOURCE_VALIDATED"' "$P/$id.json" || { echo "  piece $p is not validated: $P/$id.json"; exit 1; }
  done
fi

if run windows; then
  echo "== windows"
  W=$OUT/windows; mkdir -p "$W"
  win() { local name=$1; shift
    $B/lp_surgery.exe "$@" -o "$W/$name.qec" > "$W/$name.report.json" || { echo "  $name: the certificate or an obligation fails"; exit 1; }
    compile_vm "$W/$name"; }
  win column0 window $SEED --layers 12 --copies 1 --preset column-z --column 0
  win star1   star   $SEED --layers 12 --copies 2 --products "Z0*Z0"
fi

if run layer; then
  echo "== layer"
  D=$OUT/layer; mkdir -p "$D"
  joined $Q/$N.qppm "$D/full.qppm"
  awk '/^gadget /{ if (done) exit; on = 1; if (index($0, "gadget qclaInitG(") == 1) done = 1 } on' "$D/full.qppm" > "$D/initG12.qppm"
  printf 'program[q: 36, c: 1]:\n  qclaInitG(12, 0, 12, 1, 23) @ id()\n' >> "$D/initG12.qppm"; rm -f "$D/full.qppm"
  printf 'n=1\n' > "$D/literal.inputs"
  $B/prepare_qec.exe "$D/initG12.qppm" --code LP24c --distance 24 --codes-from $I/LP24c.qec $R1 -o "$D/initG12.serial.qec" > "$D/initG12.serial.log" 2>&1 || { tail -3 "$D/initG12.serial.log"; exit 1; }
  FORMALRV_WINDOW_LOG=1 FORMALRV_LP_LAYERS=12 FORMALRV_LP_COPIES=2 $B/prepare_qec.exe "$D/initG12.qppm" --code LP24c --distance 24 --codes-from $I/LP24c.qec $R1 $WIN \
    --point "$D/literal.inputs" -o "$D/initG12.windowed.qec" > "$D/initG12.windowed.log" 2>&1 || { tail -3 "$D/initG12.windowed.log"; exit 1; }
  grep 'surgery-windows: [0-9]' "$D/initG12.windowed.log" | sed 's/^/  /'
  $B/lp_surgery.exe certify $SEED "$D/initG12.windowed.qec" --systems > "$D/initG12.windowed.obligations.json" \
    || { echo "  a window system is refused or an obligation fails: $D/initG12.windowed.obligations.json"; exit 1; }
  echo "  statements $(grep -o '"statements_certificate": "[^"]*"' "$D/initG12.windowed.obligations.json" | cut -d'"' -f4); $(grep -c '"admission_certificate": "admitted"' "$D/initG12.windowed.obligations.json") window systems admitted, $(grep -c '"holds": true' "$D/initG12.windowed.obligations.json") obligations hold, $(grep -c '"holds": false' "$D/initG12.windowed.obligations.json") fail"
  compile_vm "$D/initG12.serial"
fi

if [ "$STEP" = layer-listing ]; then
  echo "== layer-listing"
  [ -f "$OUT/layer/initG12.windowed.qec" ] || { echo "run the layer step first"; exit 2; }
  compile_vm "$OUT/layer/initG12.windowed"
fi
