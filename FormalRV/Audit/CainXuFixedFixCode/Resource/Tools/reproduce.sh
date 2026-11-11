#!/bin/bash
# Reproduce the CainXuFixedFixCode study from a clone.  Run from the repository root after building:
#   lake build nexpr_canon
#   dune build --root compiler bin/lp_canonical.exe bin/lp_surgery.exe bin/prepare_qec.exe bin/qec_sys_staged.exe \
#     bin/window_trace.exe analysis/system_sensitivity/prepare_mapped_qppm.exe
#   dune build --root ftq_vm/ocaml ./resource_vm.exe
# usage: FormalRV/Audit/CainXuFixedFixCode/Resource/Tools/reproduce.sh OUT_DIR [code|relation|stages|listing|vm|windows|layer|adder|full-windows|all]
#   code      LP24 with its canonical basis from the seed (lp_canonical), compared with Resource/Inputs/LP24c.qec
#   relation  the canonical basis against the baseline's declared LP24 labels, compared with Resource/Code/relation.json
#   stages    .prog -> .qppm (prepare_mapped_qppm --ccx-open) -> .qec (prepare_qec, LP24c), compared with the installed stages
#   listing   .qec -> .sysprog (the staged compiler), compared with the installed listing; about 7 min, 8 GB
#   vm        the resource VM on the installed listing at the paper point, by the program's 18 pieces (about 2 h)
#   windows   a whole column of canonical labels in one window, and a product with a port block: built, certified,
#             compiled, run through the VM.  The VM's walk of the column window takes about 40 cpu-minutes and more
#             than 17 GB; this study has no verdict for the second window (its walk was stopped at 9 GB)
#   layer     the Toffoli layer qclaInitG(12, 0, 12, 1, 23): lowered serially and, on the canonical labels
#             (--wires-per-block 1456), with windows; the windowed stage's statements and systems by the
#             certificate, and its logical operations against its serial stage's (window_trace); both stages
#             compiled and run through the VM (the windowed one: 3 min and 6 GB to compile, 5 min and 4.5 GB in
#             the VM)
#   adder     the carry-lookahead adder qclaInPlaceStd(8, 3), the same way.  The windowed stage is compiled with
#             the checks of the finished listing off (SYSC_LISTING_CHECKS=off: with them the compile passed 14 GB
#             in C6's trip check) and its VM run has the structure limit of the program's pieces (7 min and 6 GB
#             to compile, 12 min in the VM)
#             Both steps build unthickened windows (LP_LAYERS=1 LP_COPIES=1).  LP_LAYERS=12 LP_COPIES=2 thickens them
#             as the paper's theorem asks at distance 24: the certificate then also decides every window's
#             fault-distance obligations (about 15 min, 15 GB) and the windowed stage is not compiled (its compile
#             was stopped unfinished after 47 minutes)
#   full-windows  the whole program lowered with windows at the paper point (about 8 min; the .qec stage only), and
#             every gadget with a window compared with its serial stage.  Not part of `all`.  Its certificate
#             passed 17 GB on a 24 GB machine and was stopped: run lp_surgery certify .. --systems
#             --certificate-only on the stage where there is memory
# Every comparison is of the text without carriage returns.  A step stops at the first difference.
set -u
OUT=${1:?usage: reproduce.sh OUT_DIR [code|relation|stages|listing|vm|windows|layer|adder|full-windows|all]}; STEP=${2:-all}
LP_LAYERS=${LP_LAYERS:-1}; LP_COPIES=${LP_COPIES:-1}
# the fault-distance obligations are asked of thickened windows only
if [ "$LP_LAYERS" = 1 ]; then CERTIFY="--systems --certificate-only"; else CERTIFY="--systems"; fi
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
WIN="--wires-per-block 1456 --opt surgery-windows --opt lp-windows --opt uniform-fixups --opt split-residues --opt window-copies"
# the serial stage a windowed stage is compared with: the same layout and options less the window pass
REF="--wires-per-block 1456 --opt uniform-fixups --opt split-residues --opt window-copies"
SYS="pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,trip-clocks,round-major,peel-first,actual-services,layered-rounds,pack-loops,late-items,adaptive-pitch,independent-trips,fan-ladders,presence-split,dyadic-clocks,min-arms,reserve-maintenance,factory-holds"
verdict() { echo "  $1: $(grep -o '"status": *"[A-Z_]*"' "$2" | head -1) $(grep -o '"runtime_upper_bound_ns": *[0-9]*' "$2" | head -1) $(grep -o '"peak_qubits_upper_bound": *[0-9]*' "$2" | head -1)"; }
# a permissive contract line for every gadget of a .qec, as the baseline's system contracts state them
contracts() {
  local line='  resource { qubits: 1000000000000 total, runtime: 4000000000000000000 ns, gates: 1000000000000 total, factories: 1160 total, decoders: 1000000000000 total, classical_data_bandwidth: 1000000 bits/us, qubit_routing_bandwidth: 1000000 qubits/us, ancilla_bandwidth: 1000000 qubits/us }'
  for g in $(grep -o '^gadget [A-Za-z0-9_]*' "$1" | awk '{print $2}' | sort -u); do echo "spec $g:"; echo "$line"; done
  echo "spec program:"; echo "  resource { qubits: 1000000000000 total, runtime: 4000000000000000000 ns }"
}
# compile a .qec on the baseline's machine and run the VM on the listing: $1 the .qec without its suffix; $2
# `large` for a stage whose finished-listing checks do not fit this machine (they are left out; the listing's text
# is the same) and whose VM walk needs the structure limit of the program's pieces
compile_vm() {
  local stem=$1 checks=SYSC_CLEAN_MEMO=1 limit=FORMALRV_VM_ACTUAL_SERVICES=1
  if [ "${2:-}" = large ]; then checks=SYSC_LISTING_CHECKS=off; limit=FORMALRV_VM_STRUCTURE_LIMIT=4000000000; fi
  contracts "$stem.qec" > "$stem.sysspec"
  env $checks SYSC_CLEAN_MEMO=1 $B/qec_sys_staged.exe "$stem.qec" --machine $MACHINE --system-spec "$stem.sysspec" -o "$stem.sysprog" \
    --maintenance background --opt $SYS,layered-windows > "$stem.out" 2> "$stem.err" || { tail -3 "$stem.err"; exit 1; }
  env $limit FORMALRV_VM_ACTUAL_SERVICES=1 $VM "$stem.sysprog" --json --validate-resources --provenance > "$stem.vm.json" 2> "$stem.vm.err"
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

# a windowed stage against its serial stage (the same source, layout and options less the window pass): every
# gadget with a window does the same logical operations, the residual rows its windows also measure left out.
# $1 the stem (its .windowed.qec exists), $2 the .qppm, $3 the point, $4.. further prepare_qec arguments
traced() {
  local stem=$1 src=$2 point=$3; shift 3
  $B/prepare_qec.exe "$src" --code LP24c --distance 24 --codes-from $I/LP24c.qec "$@" $R1 $REF --point "$point" -o "$stem.reference.qec" > "$stem.reference.log" 2>&1 \
    || { tail -3 "$stem.reference.log"; exit 1; }
  $B/window_trace.exe "$stem.reference.qec" "$stem.windowed.qec" --json > "$stem.windowed.trace.json" \
    || { echo "  the windowed stage differs from its serial stage: $stem.windowed.trace.json"; exit 1; }
  echo "  $(grep -o '"gadgets_the_same": [0-9]*' "$stem.windowed.trace.json" | grep -o '[0-9]*') of $(grep -o '"gadgets_with_windows": [0-9]*' "$stem.windowed.trace.json" | grep -o '[0-9]*') gadgets with windows do their serial stage's operations ($(grep -o '"window_products": [0-9]*' "$stem.windowed.trace.json" | grep -o '[0-9]*') products)"
}
# a cut of the installed logical stage: its gadgets up to and including the named one, and a program that calls it
cut_program() { # $1 the cut, $2 the last gadget, $3 logical qubits, $4 the call
  joined $Q/$N.qppm "$1.full"
  awk -v last="$2" '/^gadget /{ if (done) exit; on = 1; if (index($0, "gadget " last "(") == 1) done = 1 } on' "$1.full" > "$1"
  printf 'program[q: %s, c: 1]:\n  %s @ id()\n' "$3" "$4" >> "$1"
  rm -f "$1.full"
}
# the cut lowered serially and, on the canonical labels, with windows; the windowed stage's statements and systems
# by the certificate; both compiled and run through the VM (a thickened stage is certified and not compiled)
both() { # $1 directory, $2 name, $3 the last gadget, $4 logical qubits, $5 the call, $6 `large` (see compile_vm)
  mkdir -p "$1"; cut_program "$1/$2.qppm" "$3" "$4" "$5"
  printf 'n=1\n' > "$1/literal.inputs"
  $B/prepare_qec.exe "$1/$2.qppm" --code LP24c --distance 24 --codes-from $I/LP24c.qec $R1 -o "$1/$2.serial.qec" > "$1/$2.serial.log" 2>&1 || { tail -3 "$1/$2.serial.log"; exit 1; }
  FORMALRV_WINDOW_LOG=1 FORMALRV_LP_LAYERS=$LP_LAYERS FORMALRV_LP_COPIES=$LP_COPIES $B/prepare_qec.exe "$1/$2.qppm" --code LP24c --distance 24 --codes-from $I/LP24c.qec $R1 $WIN \
    --point "$1/literal.inputs" -o "$1/$2.windowed.qec" > "$1/$2.windowed.log" 2>&1 || { tail -3 "$1/$2.windowed.log"; exit 1; }
  grep 'surgery-windows: [0-9]' "$1/$2.windowed.log" | sed 's/^/  /'
  $B/lp_surgery.exe certify $SEED "$1/$2.windowed.qec" $CERTIFY > "$1/$2.windowed.certificate.json" \
    || { echo "  a window system or a statement is refused: $1/$2.windowed.certificate.json"; exit 1; }
  echo "  statements $(grep -o '"statements_certificate": "[^"]*"' "$1/$2.windowed.certificate.json" | cut -d'"' -f4); $(grep -c '"admission_certificate": "admitted"' "$1/$2.windowed.certificate.json") window systems admitted"
  traced "$1/$2" "$1/$2.qppm" "$1/literal.inputs"
  compile_vm "$1/$2.serial"
  if [ "$LP_LAYERS" != 1 ]; then echo "  thickened to $LP_LAYERS layers: the windowed stage is not compiled"
  else compile_vm "$1/$2.windowed" "${6:-}"; fi
}

if run layer; then echo "== layer"; both "$OUT/layer" initG12 qclaInitG 36 "qclaInitG(12, 0, 12, 1, 23)"; fi
if run adder; then echo "== adder"; both "$OUT/adder" add8 qclaInPlaceStd 36 "qclaInPlaceStd(8, 3)" large; fi

if [ "$STEP" = full-windows ]; then
  echo "== full-windows"
  F=$OUT/full_windows; mkdir -p "$F"
  joined $Q/$N.qppm "$F/$N.qppm"
  FORMALRV_SPLIT_MAX_COPIES=20000 FORMALRV_SPLIT_MAX_UNROLLED=200000 FORMALRV_WINDOW_LOG=1 FORMALRV_LP_LAYERS=$LP_LAYERS FORMALRV_LP_COPIES=$LP_COPIES \
    $B/prepare_qec.exe "$F/$N.qppm" --code LP24c --distance 24 --codes-from $I/LP24c.qec --requires $R1 $WIN --point $POINT \
    -o "$F/$N.windowed.qec" > "$F/prepare.log" 2>&1 || { tail -3 "$F/prepare.log"; exit 1; }
  echo "  $(grep -a -c '= surgery ' "$F/$N.windowed.qec") windows; $(digest "$F/$N.windowed.qec") $(wc -c < "$F/$N.windowed.qec") bytes"
  FORMALRV_SPLIT_MAX_COPIES=20000 FORMALRV_SPLIT_MAX_UNROLLED=200000 traced "$F/$N" "$F/$N.qppm" $POINT --requires
fi
