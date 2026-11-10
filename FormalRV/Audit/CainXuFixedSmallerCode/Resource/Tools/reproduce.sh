#!/bin/bash
# Reproduce the CainXuFixedSmallerCode study from a clone.  Run from the repository root after building:
#   lake build nexpr_canon
#   dune build --root compiler bin/lp_canonical.exe bin/lp_surgery.exe bin/prepare_qec.exe bin/qec_sys_staged.exe \
#     analysis/system_sensitivity/prepare_mapped_qppm.exe
#   dune build --root ftq_vm/ocaml ./resource_vm.exe
# usage: FormalRV/Audit/CainXuFixedSmallerCode/Resource/Tools/reproduce.sh OUT_DIR [code|stages|listing|vm|windows|layer|adder|baseline|full-windows|full-compile|all]
#   code          the [[468,36,20]] declaration from its seed (lp_canonical), compared with Resource/Inputs/LP36.qec,
#                 and its canonical-basis report, compared with Resource/Code/LP36.report.json
#   stages        .prog -> .qppm (prepare_mapped_qppm --ccx-open) -> .qec (prepare_qec, LP36), compared with the installed stages
#   listing       .qec -> .sysprog (the staged compiler), compared with the installed listing; about 3 min, 2.5 GB
#   vm            the resource VM on the installed listing at the paper point, by the six statements it validates
#                 (1 2 3 4 7 8).  PIECES="5" or PIECES="6.1" starts the walk of the exponentiation or of the inverse
#                 transform, for which this study has no verdict (the first was stopped after 102 cpu-minutes)
#   windows       the windows of Resource/Surgery/Windows: built, certified, compiled, run through the VM
#   layer         the Toffoli layer qclaInitG(12, 0, 12, 1, 23): serial and windowed, every window certified,
#                 both compiled and run through the VM
#   adder         the carry-lookahead adder qclaInPlaceStd(8, 3), the same way; the windowed compile takes about 6 min
#                 Both steps thicken a window to LP_LAYERS layers and LP_COPIES copies (default 4 and 5, the paper's
#                 values).  LP_LAYERS=1 LP_COPIES=1 runs them with unthickened windows: the certificate, the
#                 compile and the VM are the same checks; the fault-distance obligations are then not asked.
#   baseline      the layer and the adder on the baseline's LP24 declaration, serial: the comparison's reference
#                 (about 15 min)
#   full-windows  the whole program lowered with windows at the paper point and every window system and statement
#                 certified (the .qec stage only; LP_LAYERS and LP_COPIES as above)
#   full-compile  the staged compile of that stage (run full-windows first).  It does not finish on a 24 GB
#                 machine: 5.6 GB after expansion, past 12 GB in C2 (unthickened windows); MEMORY_GB (default 12)
#                 stops it there
# Every comparison is of the text without carriage returns.  A step stops at the first difference.
set -u
OUT=${1:?usage: reproduce.sh OUT_DIR [code|stages|listing|vm|windows|layer|adder|baseline|full-windows|full-compile|all]}; STEP=${2:-all}
LP_LAYERS=${LP_LAYERS:-4}; LP_COPIES=${LP_COPIES:-5}
# the fault-distance obligations are asked at the paper's thickening only
if [ "$LP_LAYERS" = 4 ] && [ "$LP_COPIES" = 5 ]; then CERTIFY="--systems"; else CERTIFY="--systems --certificate-only"; fi
PY=${PYTHON:-python3}
Q=FormalRV/Audit/CainXuFixedSmallerCode
N=CainXuFixedSmallerCode
I=$Q/Resource/Inputs
POINT=FormalRV/Audit/CainXu2026/Resource/System/Full/CainXu2026.paper_point.inputs
SPEC=FormalRV/Audit/CainXu2026/Resource/System/Full/CainXu2026.sysspec
B=compiler/_build/default/bin
VM=ftq_vm/ocaml/_build/default/resource_vm.exe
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
WIN="--opt surgery-windows --opt lp-windows --opt uniform-fixups --opt split-residues --opt window-copies"
SYS="pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,trip-clocks,round-major,peel-first,actual-services,layered-rounds,pack-loops,late-items,adaptive-pitch,independent-trips,fan-ladders,presence-split,dyadic-clocks,min-arms,reserve-maintenance,factory-holds"
verdict() { echo "  $1: $(grep -o '"status": *"[A-Z_]*"' "$2" | head -1) $(grep -o '"runtime_upper_bound_ns": *[0-9]*' "$2" | head -1) $(grep -o '"peak_qubits_upper_bound": *[0-9]*' "$2" | head -1)"; }
# a permissive contract line for every gadget of a .qec, as the baseline's system contracts state them
contracts() {
  local line='  resource { qubits: 1000000000000 total, runtime: 4000000000000000000 ns, gates: 1000000000000 total, factories: 1160 total, decoders: 1000000000000 total, classical_data_bandwidth: 1000000 bits/us, qubit_routing_bandwidth: 1000000 qubits/us, ancilla_bandwidth: 1000000 qubits/us }'
  for g in $(grep -o '^gadget [A-Za-z0-9_]*' "$1" | awk '{print $2}' | sort -u); do echo "spec $g:"; echo "$line"; done
  echo "spec program:"; echo "  resource { qubits: 1000000000000 total, runtime: 4000000000000000000 ns }"
}
# compile a .qec on the study's machine and run the VM on the listing: $1 the .qec without its suffix, $2.. VM arguments
compile_vm() {
  local stem=$1; shift
  contracts "$stem.qec" > "$stem.sysspec"
  SYSC_CLEAN_MEMO=1 $B/qec_sys_staged.exe "$stem.qec" --machine $I/$N.machine --system-spec "$stem.sysspec" -o "$stem.sysprog" \
    --maintenance background --opt $SYS,layered-windows > "$stem.out" 2> "$stem.err" || { tail -3 "$stem.err"; exit 1; }
  FORMALRV_VM_ACTUAL_SERVICES=1 $VM "$stem.sysprog" --json --validate-resources --provenance "$@" > "$stem.vm.json" 2> "$stem.vm.err"
  verdict "$(basename "$stem")" "$stem.vm.json"
  grep -q '"RESOURCE_VALIDATED"' "$stem.vm.json" || { echo "  not validated: $stem.vm.json"; exit 1; }
}

if run code; then
  echo "== code"
  $B/lp_canonical.exe report C36 --pivots 0,1 > "$OUT/LP36.report.json" || exit 1
  $B/lp_canonical.exe emit C36 --name LP36 --d 20 --pivots 0,1 -o "$OUT/LP36.qec" || exit 1
  joined $I/LP36.qec "$OUT/installed.LP36.qec"; same "$OUT/LP36.qec" "$OUT/installed.LP36.qec"
  same "$OUT/LP36.report.json" $Q/Resource/Code/LP36.report.json
fi

if run stages; then
  echo "== stages"
  S=$OUT/stages; mkdir -p "$S"
  compiler/_build/default/analysis/system_sensitivity/prepare_mapped_qppm.exe $Q/$N.prog --ccx-open -o "$S/$N.qppm" > "$S/prepare_qppm.log" 2>&1 || { tail -5 "$S/prepare_qppm.log"; exit 1; }
  $B/prepare_qec.exe "$S/$N.qppm" --code LP36 --distance 20 --codes-from $I/LP36.qec --requires $R1 -o "$S/$N.qec" > "$S/prepare_qec.log" 2>&1 || { tail -5 "$S/prepare_qec.log"; exit 1; }
  joined $Q/$N.qppm "$S/installed.qppm"; joined $Q/$N.qec "$S/installed.qec"
  joined FormalRV/Audit/CainXu2026/CainXu2026.qppm "$S/baseline.qppm"
  same "$S/$N.qppm" "$S/installed.qppm"; same "$S/$N.qppm" "$S/baseline.qppm"; same "$S/$N.qec" "$S/installed.qec"
fi

if run listing; then
  echo "== listing"
  L=$OUT/listing; mkdir -p "$L"
  joined $Q/$N.qec "$L/$N.qec"
  SYSC_CLEAN_MEMO=1 SYSC_C5=off OCAMLRUNPARAM=${OCAMLRUNPARAM:-s=8M} $B/qec_sys_staged.exe "$L/$N.qec" --machine $I/$N.machine --system-spec $SPEC \
    -o "$L/$N.sysprog" --maintenance background --opt $SYS,distance-loops --point $POINT > "$L/out.txt" 2> "$L/err.txt" || { tail -3 "$L/err.txt"; exit 1; }
  joined $Q/$N.sysprog "$L/installed.sysprog"; same "$L/$N.sysprog" "$L/installed.sysprog"
fi

if run vm; then
  echo "== vm (the installed listing, the paper point, by pieces)"
  P=$OUT/pieces; mkdir -p "$P"
  joined $Q/$N.sysprog "$P/listing.sysprog"
  for p in ${PIECES:-1 2 3 4 7 8}; do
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
  win all-z    window C36 --name LP36 --d 20 --pivots 0,1 --layers 4 --copies 5 --preset all-z
  win pairs-z  window C36 --name LP36 --d 20 --pivots 0,1 --layers 4 --copies 5 --preset pairs-z
  win pairs-xz window C36 --name LP36 --d 20 --pivots 0,1 --layers 4 --copies 5 --preset pairs-xz
  win star1    star C36 --name LP36 --d 20 --pivots 0,1 --layers 4 --copies 5 --products "Z3*Z0"
  win star3    star C36 --name LP36 --d 20 --pivots 0,1 --layers 4 --copies 5 --products "Z0*Z0 & Z1*Z0 & X2*Z0"
  three() { local i s=""; for ((i = 0; i < $1; i++)); do [ -n "$s" ] && s="$s & "; if [ $((i % 3)) = 2 ]; then s="${s}X$i*Z0"; else s="${s}Z$i*Z0"; fi; done; echo "$s"; }
  win star12   star C36 --name LP36 --d 20 --pivots 0,1 --layers 4 --copies 5 --products "$(three 12)"
  win star36   star C36 --name LP36 --d 20 --pivots 0,1 --layers 4 --copies 5 --products "$(three 36)"
fi

# a cut of the installed logical stage: its gadgets up to and including the named one (a gadget's callees come
# before it), and a program that calls it at literal arguments
cut_program() { # $1 the cut, $2 the last gadget, $3 logical qubits, $4 the call
  joined $Q/$N.qppm "$1.full"
  awk -v last="$2" '/^gadget /{ if (done) exit; on = 1; if (index($0, "gadget " last "(") == 1) done = 1 } on' "$1.full" > "$1"
  printf 'program[q: %s, c: 1]:\n  %s @ id()\n' "$3" "$4" >> "$1"
  rm -f "$1.full"
}
# the cut lowered serially and with windows; every window system certified; both compiled and run through the VM
both() { # $1 directory, $2 name, $3 the last gadget, $4 logical qubits, $5 the call
  mkdir -p "$1"; cut_program "$1/$2.qppm" "$3" "$4" "$5"
  printf 'n=1\n' > "$1/literal.inputs"
  $B/prepare_qec.exe "$1/$2.qppm" --code LP36 --distance 20 --codes-from $I/LP36.qec $R1 -o "$1/$2.serial.qec" > "$1/$2.serial.log" 2>&1 || { tail -3 "$1/$2.serial.log"; exit 1; }
  FORMALRV_WINDOW_LOG=1 FORMALRV_LP_LAYERS=$LP_LAYERS FORMALRV_LP_COPIES=$LP_COPIES $B/prepare_qec.exe "$1/$2.qppm" --code LP36 --distance 20 --codes-from $I/LP36.qec $R1 $WIN \
    --point "$1/literal.inputs" -o "$1/$2.windowed.qec" > "$1/$2.windowed.log" 2>&1 || { tail -3 "$1/$2.windowed.log"; exit 1; }
  grep 'surgery-windows: [0-9]' "$1/$2.windowed.log" | sed 's/^/  /'
  $B/lp_surgery.exe certify C36 --name LP36 --d 20 --pivots 0,1 "$1/$2.windowed.qec" $CERTIFY > "$1/$2.windowed.obligations.json" \
    || { echo "  a window system is refused or an obligation fails: $1/$2.windowed.obligations.json"; exit 1; }
  echo "  statements $(grep -o '"statements_certificate": "[^"]*"' "$1/$2.windowed.obligations.json" | cut -d'"' -f4); $(grep -c '"admission_certificate": "admitted"' "$1/$2.windowed.obligations.json") window systems admitted"
  [ "$CERTIFY" = "--systems" ] && echo "  $(grep -c '"holds": true' "$1/$2.windowed.obligations.json") obligations hold, $(grep -c '"holds": false' "$1/$2.windowed.obligations.json") fail"
  compile_vm "$1/$2.serial"; compile_vm "$1/$2.windowed"
}

if run layer; then echo "== layer"; both "$OUT/layer" initG12 qclaInitG 36 "qclaInitG(12, 0, 12, 1, 23)"; fi
if run adder; then echo "== adder"; both "$OUT/adder" add8 qclaInPlaceStd 36 "qclaInPlaceStd(8, 3)"; fi

if run baseline; then
  echo "== baseline (LP24 with its declared basis, on the baseline's machine, serial)"
  D=$OUT/baseline; mkdir -p "$D"
  LP24=FormalRV/Audit/Resource/PaperInputs/components/CainXu2026Codes/LP24/extraction.qec
  for cut in "initG12 qclaInitG qclaInitG(12, 0, 12, 1, 23)" "add8 qclaInPlaceStd qclaInPlaceStd(8, 3)"; do
    set -- $cut; name=$1; last=$2; shift 2
    cut_program "$D/$name.qppm" "$last" 36 "$*"
    $B/prepare_qec.exe "$D/$name.qppm" --code LP24 --distance 24 --codes-from $LP24 $R1 -o "$D/$name.lp24.qec" > "$D/$name.lp24.log" 2>&1 || { tail -3 "$D/$name.lp24.log"; exit 1; }
    contracts "$D/$name.lp24.qec" > "$D/$name.lp24.sysspec"
    SYSC_CLEAN_MEMO=1 $B/qec_sys_staged.exe "$D/$name.lp24.qec" --machine FormalRV/Audit/CainXu2026/Resource/System/Full/CainXu2026.machine \
      --system-spec "$D/$name.lp24.sysspec" -o "$D/$name.lp24.sysprog" --maintenance background --opt $SYS > "$D/$name.lp24.out" 2> "$D/$name.lp24.err" || { tail -3 "$D/$name.lp24.err"; exit 1; }
    FORMALRV_VM_ACTUAL_SERVICES=1 $VM "$D/$name.lp24.sysprog" --json --validate-resources --provenance > "$D/$name.lp24.vm.json" 2> "$D/$name.lp24.vm.err"
    verdict "$name.lp24" "$D/$name.lp24.vm.json"
    grep -q '"RESOURCE_VALIDATED"' "$D/$name.lp24.vm.json" || { echo "  not validated: $D/$name.lp24.vm.json"; exit 1; }
  done
fi

if run full-windows; then
  echo "== full-windows"
  F=$OUT/full_windows; mkdir -p "$F"
  joined $Q/$N.qppm "$F/$N.qppm"
  FORMALRV_SPLIT_MAX_COPIES=20000 FORMALRV_SPLIT_MAX_UNROLLED=200000 FORMALRV_WINDOW_LOG=1 FORMALRV_LP_LAYERS=$LP_LAYERS FORMALRV_LP_COPIES=$LP_COPIES \
    $B/prepare_qec.exe "$F/$N.qppm" --code LP36 --distance 20 --codes-from $I/LP36.qec --requires $R1 $WIN --point $POINT \
    -o "$F/$N.windowed.qec" > "$F/prepare.log" 2>&1 || { tail -3 "$F/prepare.log"; exit 1; }
  grep 'surgery-windows: [0-9]' "$F/prepare.log" | sed 's/^/  /'
  echo "  $(digest "$F/$N.windowed.qec") $(wc -c < "$F/$N.windowed.qec") bytes"
  $B/lp_surgery.exe certify C36 --name LP36 --d 20 --pivots 0,1 "$F/$N.windowed.qec" --systems --certificate-only > "$F/$N.windowed.certificate.json" \
    || { echo "  a window system or a statement is refused: $F/$N.windowed.certificate.json"; exit 1; }
  echo "  statements $(grep -o '"statements_certificate": "[^"]*"' "$F/$N.windowed.certificate.json" | cut -d'"' -f4); $(grep -c '"admission_certificate": "admitted"' "$F/$N.windowed.certificate.json") window systems admitted"
fi

if [ "$STEP" = full-compile ]; then
  echo "== full-compile"
  F=$OUT/full_windows
  [ -f "$F/$N.windowed.qec" ] || { echo "run the full-windows step first"; exit 2; }
  # `seam-layer` keeps a power wider than a machine integer symbolic: a copy of a gadget with a family's size pinned
  # has the mask 2^(2086 - (j + 1)) at a literal member
  SYSC_PROFILE=1 SYSC_CLEAN_MEMO=1 SYSC_C5=off OCAMLRUNPARAM=${OCAMLRUNPARAM:-s=8M} $B/qec_sys_staged.exe "$F/$N.windowed.qec" --machine $I/$N.machine --system-spec $SPEC \
    -o "$F/$N.windowed.sysprog" --maintenance background --opt $SYS,layered-windows,distance-loops,seam-layer --point $POINT > "$F/compile.out" 2> "$F/compile.err" &
  PID=$!
  while kill -0 $PID 2>/dev/null; do
    M=$(top -l 1 -pid $PID -stats mem 2>/dev/null | tail -1 | tr -d ' +-')
    case $M in *G) G=${M%G}; if [ "${G%.*}" -ge "${MEMORY_GB:-12}" ]; then echo "  stopped at $M"; kill $PID; fi ;; esac
    sleep 10
  done
  grep -a -E '^\[sysc\] [A-Z].* s  heap|refused' "$F/compile.err" | sed 's/^/  /'
  [ -f "$F/$N.windowed.sysprog" ] && echo "  $(digest "$F/$N.windowed.sysprog") $(wc -c < "$F/$N.windowed.sysprog") bytes" || echo "  no listing"
fi
