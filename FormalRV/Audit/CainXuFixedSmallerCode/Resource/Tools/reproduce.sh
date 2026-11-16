#!/bin/bash
# Reproduce the CainXuFixedSmallerCode study from a clone.  Run from the repository root after building:
#   lake build nexpr_canon
#   dune build --root compiler bin/lp_canonical.exe bin/lp_surgery.exe bin/prepare_qec.exe bin/qec_sys_staged.exe \
#     bin/window_trace.exe analysis/system_sensitivity/prepare_mapped_qppm.exe
#   dune build --root ftq_vm/ocaml ./resource_vm.exe
# usage: FormalRV/Audit/CainXuFixedSmallerCode/Resource/Tools/reproduce.sh OUT_DIR [code|stages|listing|vm|windows|layer|adder|baseline|capacity|lookup|modexp|step|full-windows|full-compile|full-vm|all]
#   code          the [[468,36,20]] declaration from its seed (lp_canonical), compared with Resource/Inputs/LP36.qec,
#                 its canonical-basis report, compared with Resource/Code/LP36.report.json, and its canonical
#                 extractors (lp_surgery extractor), compared with Resource/Code/LP36.extractor.json
#   stages        .prog -> .qppm (prepare_mapped_qppm --ccx-open) -> .qec (prepare_qec, LP36), compared with the installed stages
#   listing       .qec -> .sysprog (the staged compiler), compared with the installed listing; about 3 min, 2.5 GB
#   vm            the resource VM on the installed listing at the paper point, by the six statements it validates
#                 (1 2 3 4 7 8).  PIECES="5" or PIECES="6.1" starts the walk of the exponentiation or of the inverse
#                 transform, for which this study has no verdict (the first was stopped after 102 cpu-minutes)
#   windows       the windows of Resource/Surgery/Windows: built, certified, compiled, run through the VM
#   layer         the Toffoli layer qclaInitG(12, 0, 12, 1, 23): serial and windowed, every window certified, the
#                 windowed stage compared with its serial stage (window_trace), both compiled and run through the VM
#   adder         the carry-lookahead adder qclaInPlaceStd(8, 3), the same way; the windowed compile takes about 6 min
#                 Both steps thicken a window to LP_LAYERS layers and LP_COPIES copies (default 4 and 5, the paper's
#                 values).  LP_LAYERS=1 LP_COPIES=1 runs them with unthickened windows: the certificate, the
#                 compile and the VM are the same checks; the fault-distance obligations are then not asked.
#   baseline      the layer and the adder on the baseline's LP24 declaration, serial: the comparison's reference
#                 (about 15 min)
#   capacity      a layer of 720 Toffolis (20 blocks a register) with windows, on the baseline's machine and on the
#                 machine with the three bandwidths lifted (Resource/Inputs/CainXuFixedSmallerCode.windows.machine):
#                 the first is refused by the compiler's capacity check, the second has a VM verdict (about 6 min)
#   lookup        five cuts, serial and with windows, by the whole program's options: a table lookup of 8 words of
#                 80 bits, the phase grid of an unlookup of 16 addresses, a layer of 36 Toffolis on three blocks,
#                 an addition of 8 bits and an unlookup of 256 addresses; certified, compared, compiled and run
#                 through the VM (about 25 min).  For the comparison, OLD=1: the recipe before 10 November; OLD=2:
#                 the recipe of 11 November (no `commuting-groups`, `port-lanes`, `trip-bodies`); OLD=3: the
#                 recipe of 12 November (no `data-first` nor `source-stores`, and no `call-windows` nor
#                 `frame-widths` in the staged compile); OLD=4: the recipe of 13 November (the table write's
#                 product through a cat state, no `extractors`); OLD=5: that recipe with `extractors` (no
#                 `interleave-carry`, `literal-base` nor `magic-chunks`, and no `late-prep`, `late-holders`,
#                 `prompt-releases` nor `bit-slots` in the staged compile); OLD=6: the recipe of 13 November's
#                 second batch (`uniform-fixups`: two ancilla blocks a fix-up; no `masked-fixups`,
#                 `shared-ports`, `trip-outcomes`, `pair-levels` nor `joint-windows`, and no `parity-hulls` in
#                 the staged compile)
#   modexp        an exponentiation of four multiplications by a multiplier of 18 windows, the multiplications a
#                 loop of numMults/2 trips as in the whole program: 144 lookups of 16 words of 16 bits with their
#                 additions and unlookups.  Certified, compared, compiled without the checks of the finished
#                 listing and run through the VM with any table of that size; the VM's count of its walks of the
#                 lookup with its addition is printed (about 10 min).  Not part of `all`
#   step          one lookup with its addition and unlookup at the paper point, the unit the exponentiation
#                 repeats, as a program of its own with windows: certified, compared, compiled and run through
#                 the VM (about 50 min; 10 GB, the comparison of its four million frames 8 of them).  Not part
#                 of `all`
#   full-windows  the whole program lowered with windows at the paper point, the windows of a run of blocks as one
#                 loop (window-runs): every window system and statement certified, and every gadget with a window
#                 compared with its serial stage (the .qec stage only; LP_LAYERS and LP_COPIES as above; 5 min,
#                 9 GB for the comparison)
#   full-compile  the staged compile of that stage on the lifted machine (run full-windows first; unthickened
#                 windows: 57 min, a heap of 9 GB).  MEMORY_GB (default 17) stops it there.  STAGE=reference
#                 compiles the serial stage the windowed one was compared with (5 min).  Not part of `all`
#   full-vm       the resource VM on that listing at the paper point, by pieces (run full-compile first): the
#                 seven statements it validates and the empty tail of the exponentiation (1 2 3 4 5.2 6 7 8; the
#                 transform, 6, takes about two hours of cpu), then one lookup with its addition as a root.  PIECES
#                 chooses them (K, K.J for --inner J, K.J@LO:HI for --trips); PIECES=5 starts the walk of the
#                 exponentiation, for which this study has no verdict (on the listing of 13 November it was
#                 stopped at 16 GB of memory after 56.9 cpu-hours; FORMALRV_VM_DIAG=FILE writes what the VM
#                 walks and cuts; the script sets no memory limit for the VM).  JOBS
#                 (default 4) runs that many at once.  Not part of `all`
# Every comparison is of the text without carriage returns.  A step stops at the first difference.
set -u
OUT=${1:?usage: reproduce.sh OUT_DIR [code|stages|listing|vm|windows|layer|adder|baseline|capacity|lookup|modexp|step|full-windows|full-compile|full-vm|all]}; STEP=${2:-all}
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
WIDE=$I/$N.windows.machine
R1="--opt synth-rotations --opt grid-layers --opt fuse-cx --opt fuse-cz --opt fuse-ccz --opt fuse-toffoli --opt dead-port-read --opt fuse-cx-pair --opt reset-read --opt fuse-hcxh --opt autoccz --opt fuse-fanout"
WIN="--opt surgery-windows --opt lp-windows --opt uniform-fixups --opt split-residues --opt window-copies"
# the serial stage a windowed stage is compared with: the same options less the window pass
REF="--opt uniform-fixups --opt split-residues --opt window-copies"
SYS="pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,trip-clocks,round-major,peel-first,actual-services,layered-rounds,pack-loops,late-items,adaptive-pitch,independent-trips,fan-ladders,presence-split,dyadic-clocks,min-arms,reserve-maintenance,factory-holds"
# the whole program and the lookup cuts: the windows of a run of blocks as one loop, the level loops of a copy tree
# and of a phase grid written out, a family merge's members without rv_database (the recipe of 11 November, WINP11);
# a loop whose trips share a word cut into the loops of its commuting groups, a fix-up's two ancillas in lanes, a
# trip's measurements on its own ancillas as one loop body (12 November, WINP12); a trip's groups in the order
# data, off the data, frame updates, and a loop that stores each trip's outcome in a source cell of its own cut as
# well.  Their System options: the table write through the cat and the copy tree's clock (SYSP12); a frame helper
# of its band's width, so that a gadget that updates frames is a packed call, and a packed call's accesses at the
# callee's own windows, so that a layer's wait for its states overlaps the layer before (13 November, SYSP13); the
# table write's product through its code's canonical extractor, not a cat state (SYSP14).  Then the carry tree's
# paired levels as one sweep, every statement without rv_database, so that calls on different blocks are told
# apart, and a Toffoli layer of more states than the machine has factories in loops of that many (WINP14); their
# System options request a patch at its first use, a magic state when its consumer runs, and release a patch at
# its last use; and a span charges a table bit as set, so that no step, span or time stamp reads the table: the
# VM, given the table by its bounds, refuses the loops of the `modexp` step without it (SYSP15)
WINP11="$WIN --opt window-runs --opt unroll-levels --opt literal-families"
WINP12="$WINP11 --opt commuting-groups --opt port-lanes --opt trip-bodies"
WINP13="$WINP12 --opt data-first --opt source-stores"
WINP14="$WINP13 --opt interleave-carry --opt literal-base --opt magic-chunks"
REFP13="$REF --opt literal-families"
REFP14="$REFP13 --opt interleave-carry --opt literal-base"
SYSP12="$SYS,layered-windows,distance-loops,seam-layer,level-clocks,closed-spans,exact-clocks,cat-labels"
SYSP13="$SYSP12,call-windows,frame-widths"
SYSP14="$SYSP13,extractors"
SYSP15="$SYSP14,late-prep,late-holders,prompt-releases,bit-slots"
# 14 November.  A fix-up of a Toffoli as the paper describes it, one ancilla measured with the data under the
# outcome that selects it (no `uniform-fixups`): its two products under that outcome as a selector, so that the
# products of the trips on a block are one window (`masked-fixups`); those ancillas as labels of blocks the trips
# share (`shared-ports`); a product group's outcome bits in trip order, so that no reader and no selector is cut
# at a window's end (`trip-outcomes`); the two levels of a trip of a carry tree as one gadget, written side by
# side with their windows on a shared block one window (`pair-levels`, `joint-windows`).  The serial stage has the
# same lowering: the guarded fix-up and the pair gadgets.  In the staged compile a record parity over a run of
# bits reads that run, not every record of its form (`parity-hulls`): the readouts of the shared blocks then run
# together.
WINP="${WINP14/--opt uniform-fixups/--opt masked-fixups --opt shared-ports --opt trip-outcomes} --opt pair-levels --opt joint-windows"
REFP="${REFP14/--opt uniform-fixups /} --opt pair-levels"
SYSP="$SYSP15,parity-hulls"
# `magic-chunks` cuts a layer at the lifted machine's factories
FORMALRV_MAGIC_CHUNK_SIZE=$(grep -o 'factories: [0-9]*' $WIDE | head -1 | grep -o '[0-9]*'); export FORMALRV_MAGIC_CHUNK_SIZE
verdict() { echo "  $1: $(grep -o '"status": *"[A-Z_]*"' "$2" | head -1) $(grep -o '"runtime_upper_bound_ns": *[0-9]*' "$2" | head -1) $(grep -o '"peak_qubits_upper_bound": *[0-9]*' "$2" | head -1)"; }
# a permissive contract line for every gadget of a .qec, as the baseline's system contracts state them; with a
# second argument the three bandwidths are that number (the lifted machine's) and the runtime 10^20 ns
contracts() {
  local bw=${2:-1000000} rt=4000000000000000000 program='  resource { qubits: 1000000000000 total, runtime: 4000000000000000000 ns }'
  if [ -n "${2:-}" ]; then
    rt=100000000000000000000; program='  resource { qubits: 1000000000000 total, runtime: 101000000000000000000 ns, qubits_min: 0 total, runtime_min: 0 ns }'
  fi
  local line="  resource { qubits: 1000000000000 total, runtime: $rt ns, gates: 1000000000000 total, factories: 1160 total, decoders: 1000000000000 total, classical_data_bandwidth: $bw bits/us, qubit_routing_bandwidth: $bw qubits/us, ancilla_bandwidth: $bw qubits/us }"
  for g in $(grep -o '^gadget [A-Za-z0-9_]*' "$1" | awk '{print $2}' | sort -u); do echo "spec $g:"; echo "$line"; done
  echo "spec program:"; echo "$program"
}
# compile a .qec on the study's machine and run the VM on the listing: $1 the .qec without its suffix, $2.. VM
# arguments.  MACHINE=lifted compiles on the machine with the three bandwidths lifted, and its contracts
compile_vm() {
  local stem=$1; shift
  local machine=$I/$N.machine
  if [ "${MACHINE:-}" = lifted ]; then machine=$WIDE; contracts "$stem.qec" 1000000000000 > "$stem.sysspec"; else contracts "$stem.qec" > "$stem.sysspec"; fi
  SYSC_CLEAN_MEMO=1 $B/qec_sys_staged.exe "$stem.qec" --machine $machine --system-spec "$stem.sysspec" -o "$stem.sysprog" \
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
  $B/lp_surgery.exe extractor C36 --name LP36 --d 20 --pivots 0,1 > "$OUT/LP36.extractor.json" || { echo "  an extractor is refused by its certificate"; exit 1; }
  same "$OUT/LP36.extractor.json" $Q/Resource/Code/LP36.extractor.json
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
  # CUT_PARAMS: the parameters the call leaves free, declared as the program's
  { [ -n "${CUT_PARAMS:-}" ] && printf 'params  %s\n\n' "$CUT_PARAMS"
    awk -v last="$2" '/^gadget /{ if (done) exit; on = 1; if (index($0, "gadget " last "(") == 1) done = 1 } on' "$1.full"; } > "$1"
  printf 'program[q: %s, c: 1]:\n  %s @ id()\n' "$3" "$4" >> "$1"
  rm -f "$1.full"
}
# a windowed stage against its serial stage (the same source and options less the window pass): every gadget with a
# window does the same logical operations.  $1 the stem (its .windowed.qec exists), $2 the .qppm, $3 the point,
# $4.. further prepare_qec arguments
traced() {
  local stem=$1 src=$2 point=$3; shift 3
  $B/prepare_qec.exe "$src" --code LP36 --distance 20 --codes-from $I/LP36.qec "$@" $R1 ${REFOPTS:-$REF} --point "$point" -o "$stem.reference.qec" > "$stem.reference.log" 2>&1 \
    || { tail -3 "$stem.reference.log"; exit 1; }
  $B/window_trace.exe "$stem.reference.qec" "$stem.windowed.qec" --json > "$stem.windowed.trace.json" \
    || { echo "  the windowed stage differs from its serial stage: $stem.windowed.trace.json"; exit 1; }
  echo "  $(grep -o '"gadgets_the_same": [0-9]*' "$stem.windowed.trace.json" | grep -o '[0-9]*') of $(grep -o '"gadgets_with_windows": [0-9]*' "$stem.windowed.trace.json" | grep -o '[0-9]*') gadgets with windows do their serial stage's operations ($(grep -o '"window_products": [0-9]*' "$stem.windowed.trace.json" | grep -o '[0-9]*') products)"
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
  traced "$1/$2" "$1/$2.qppm" "$1/literal.inputs"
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

if run capacity; then
  echo "== capacity (720 Toffolis in one layer: 20 blocks a register)"
  C=$OUT/capacity; mkdir -p "$C"
  cut_program "$C/initG720.qppm" qclaInitG 2196 "qclaInitG(720, 0, 720, 1, 1440)"
  printf 'n=1\n' > "$C/literal.inputs"
  FORMALRV_LP_LAYERS=1 FORMALRV_LP_COPIES=1 $B/prepare_qec.exe "$C/initG720.qppm" --code LP36 --distance 20 --codes-from $I/LP36.qec $R1 $WIN --opt window-runs \
    --point "$C/literal.inputs" -o "$C/initG720.windowed.qec" > "$C/initG720.windowed.log" 2>&1 || { tail -3 "$C/initG720.windowed.log"; exit 1; }
  grep 'surgery-windows: [0-9]' "$C/initG720.windowed.log" | sed 's/^/  /'
  $B/lp_surgery.exe certify C36 --name LP36 --d 20 --pivots 0,1 "$C/initG720.windowed.qec" --systems --certificate-only > "$C/initG720.windowed.certificate.json" \
    || { echo "  a window system or a statement is refused"; exit 1; }
  traced "$C/initG720" "$C/initG720.qppm" "$C/literal.inputs"
  contracts "$C/initG720.windowed.qec" > "$C/baseline.sysspec"
  if SYSC_CLEAN_MEMO=1 $B/qec_sys_staged.exe "$C/initG720.windowed.qec" --machine $I/$N.machine --system-spec "$C/baseline.sysspec" -o "$C/baseline.sysprog" \
      --maintenance background --opt $SYS,layered-windows > "$C/baseline.out" 2> "$C/baseline.err"; then
    echo "  the baseline's machine admits it: not the refusal this step records"; exit 1
  fi
  grep -a 'staged compilation refused' "$C/baseline.err" | cut -c1-260 | sed 's/^/  the baseline machine: /'
  MACHINE=lifted compile_vm "$C/initG720.windowed"
fi

# two pieces of a lookup, each cut from the program and closed on one call: a table lookup of 8 words of 80 bits
# (`decodedQROMSegCoh` at d = 3) and the phase grid of an unlookup of 16 addresses (`maskedPhaseParity`, 4 x 4).
# Each is lowered serially and with windows by the whole program's options, certified, compared, compiled on the
# lifted machine and run through the VM with any table of that size.  OLD=1 runs the recipe before 10 November
# (no `unroll-levels`, `literal-families`, `cat-labels` nor the copy tree's clock), OLD=2 the recipe of 11 November,
# OLD=3 the recipe of 12 November, OLD=4 the recipe of 13 November, OLD=5 that recipe with `extractors`, OLD=6
# the recipe of 13 November's second batch.
# CUT_STAGES (default "reference windowed") names the stages compiled and run; CUT_ENV is the staged compiler's
# environment, CUT_POINT its --point (the values of CUT_PARAMS), CUT_VM_ENV the VM's environment
closed_cut() { # $1 name, $2 the last gadget, $3 logical qubits, $4 source cells, $5 the call, $6 the VM's table
  local name=$1 wins refs sys
  cut_program "$K/$name.qppm" "$2" "$3" "$5"
  sed -i.bak "s/^program\\[q: $3, c: 1\\]:/program[q: $3, c: $4]:/" "$K/$name.qppm" && rm -f "$K/$name.qppm.bak"
  printf 'n=1\n' > "$K/literal.inputs"; printf '%s\n' "$6" > "$K/$name.table.inputs"
  if [ "${OLD:-}" = 1 ]; then wins="$WIN --opt window-runs"; refs=$REF; sys="$SYS,layered-windows,distance-loops,seam-layer"
  elif [ "${OLD:-}" = 2 ]; then wins=$WINP11; refs=$REFP14; sys=$SYSP12
  elif [ "${OLD:-}" = 3 ]; then wins=$WINP12; refs=$REFP14; sys=$SYSP12
  elif [ "${OLD:-}" = 4 ]; then wins=$WINP13; refs=$REFP13; sys=$SYSP13
  elif [ "${OLD:-}" = 5 ]; then wins=$WINP13; refs=$REFP13; sys=$SYSP14
  elif [ "${OLD:-}" = 6 ]; then wins=$WINP14; refs=$REFP14; sys=$SYSP15
  else wins=$WINP; refs=$REFP; sys=$SYSP; fi
  FORMALRV_SPLIT_MAX_COPIES=20000 FORMALRV_SPLIT_MAX_UNROLLED=200000 FORMALRV_WINDOW_LOG=1 FORMALRV_LP_LAYERS=1 FORMALRV_LP_COPIES=1 \
    $B/prepare_qec.exe "$K/$name.qppm" --code LP36 --distance 20 --codes-from $I/LP36.qec --requires --closed-program $R1 $wins --point "$K/literal.inputs" \
    -o "$K/$name.windowed.qec" > "$K/$name.windowed.log" 2>&1 || { tail -3 "$K/$name.windowed.log"; exit 1; }
  grep -E '^surgery-windows: [0-9]|^literal-families|^literal-base|^interleave-carry' "$K/$name.windowed.log" | cut -c1-300 | sed 's/^/  /'
  if grep -q '^surgery-windows: 0 windows' "$K/$name.windowed.log"; then
    # no window: the reference stage is the same lowering, and there is nothing to certify or compare
    $B/prepare_qec.exe "$K/$name.qppm" --code LP36 --distance 20 --codes-from $I/LP36.qec --requires --closed-program $R1 $refs --point "$K/literal.inputs" \
      -o "$K/$name.reference.qec" > "$K/$name.reference.log" 2>&1 || { tail -3 "$K/$name.reference.log"; exit 1; }
  else
    $B/lp_surgery.exe certify C36 --name LP36 --d 20 --pivots 0,1 "$K/$name.windowed.qec" --systems --certificate-only > "$K/$name.windowed.certificate.json" \
      || { echo "  a window system or a statement is refused: $K/$name.windowed.certificate.json"; exit 1; }
    echo "  statements $(grep -o '"statements_certificate": "[^"]*"' "$K/$name.windowed.certificate.json" | cut -d'"' -f4); $(grep -c '"admission_certificate": "admitted"' "$K/$name.windowed.certificate.json") window systems admitted"
    REFOPTS=$refs FORMALRV_SPLIT_MAX_COPIES=20000 FORMALRV_SPLIT_MAX_UNROLLED=200000 traced "$K/$name" "$K/$name.qppm" "$K/literal.inputs" --requires --closed-program
  fi
  for t in ${CUT_STAGES:-reference windowed}; do
    contracts "$K/$name.$t.qec" 1000000000000 > "$K/$name.$t.sysspec"
    env SYSC_CLEAN_MEMO=1 ${CUT_ENV:-} $B/qec_sys_staged.exe "$K/$name.$t.qec" --machine $WIDE --system-spec "$K/$name.$t.sysspec" -o "$K/$name.$t.sysprog" \
      --maintenance background --opt $sys ${CUT_POINT:+--point $CUT_POINT} > "$K/$name.$t.out" 2> "$K/$name.$t.err" || { tail -3 "$K/$name.$t.err"; exit 1; }
    grep -a -E '^(C2 families|C2 extractors|side condition)' "$K/$name.$t.out" | cut -c1-600 | sed 's/^/  /'
    echo "  $(digest "$K/$name.$t.sysprog") $(wc -c < "$K/$name.$t.sysprog") bytes"
    env OCAMLRUNPARAM=s=8M,o=30 FORMALRV_VM_ACTUAL_SERVICES=1 FORMALRV_VM_STRUCTURE_LIMIT=4000000000 ${CUT_VM_ENV:-} \
      $VM "$K/$name.$t.sysprog" --json --validate-resources --provenance --inputs "$K/$name.table.inputs" > "$K/$name.$t.vm.json" 2> "$K/$name.$t.vm.err"
    verdict "$name.$t" "$K/$name.$t.vm.json"
    grep -q '"RESOURCE_VALIDATED"' "$K/$name.$t.vm.json" || { echo "  not validated: $K/$name.$t.vm.json"; exit 1; }
  done
}
if run lookup; then
  echo "== lookup"
  K=$OUT/lookup; mkdir -p "$K"
  closed_cut look3 decodedQROMSegCoh 180 1 "decodedQROMSegCoh(3, 80, 1, 4, 26, 1, 80, 81, 0, 0, 0, 19)" 'T=bound[8,0,1208925819614629174706175]'
  closed_cut phase4 maskedPhaseParity 72 8 "maskedPhaseParity(8, 2, 2, 30, 34, 0, 0)" 'Tbar=bound[32,0,3]'
  # a layer of 36 Toffolis whose three registers are three blocks (`qclaInitG`): no table
  closed_cut tof36 qclaInitG 144 1 "qclaInitG(36, 0, 36, 1, 72)" ''
  # an addition of 8 bits in place (`qclaInPlaceStd`): 14 Toffoli layers, one call each
  closed_cut add8 qclaInPlaceStd 64 1 "qclaInPlaceStd(8, 3)" ''
  # an unlookup of 256 addresses of 8 bits (`cxUnlookup`): the phase fix-up, whose measurements of the word are
  # read through a source register, and the two releases of the address halves' products, which store into it
  closed_cut unlook8 cxUnlookup 72 48 "cxUnlookup(8, 0, 1, 8, 9, 8, 9, 18, 36, 0, 0)" 'Tbar=bound[128,0,65535]'
fi

# a small exponentiation (`cxModExp`: 4 multiplications, two passes each, 18 windows a pass, address 3 + 1 bits,
# words of 16 bits, registers of 18): the loops the whole program has around its lookups, at a size the VM walks
# in a minute.  The number of multiplications stays a parameter, so the loop over them is `for m < numMults/2`
# as in the whole program.  The VM's diagnostics (FORMALRV_VM_DIAG) count its walks of each gadget
if [ "$STEP" = modexp ]; then
  echo "== modexp"
  K=$OUT/modexp; mkdir -p "$K"
  printf 'numMults=4\n' > "$K/point.inputs"
  CUT_PARAMS=numMults CUT_POINT="$K/point.inputs" CUT_STAGES=windowed CUT_ENV="SYSC_LISTING_CHECKS=off SYSC_C5=off" \
    CUT_VM_ENV="FORMALRV_VM_DIAG=$K/modexp18.windowed.vm.diag" \
    closed_cut modexp18 cxModExp 144 1 "cxModExp(3, 1, 16, 18, 18, 18, 4, 0, 37, 74, 111, 127, numMults, 18, 16, 139, 140)" \
    "$(printf 'T=bound[2304,0,65535]\nTbar=bound[147456,0,15]\nnumMults=4')"
  echo "  the VM's walks of the lookup with its addition (of 144 calls):"
  grep -E '^walks [0-9]+ (param )?cxLaRunwayAt' "$K/modexp18.windowed.vm.diag" | cut -c1-60 | sed 's/^/    /'
fi

# one lookup with its addition and unlookup at the paper point (`cxLaRunwayAt`, the unit the exponentiation
# repeats 506,616 times), cut from the program and closed on that call, with windows: certified, compared with
# its serial stage, compiled without the checks of the finished listing (as the whole program) and run through
# the VM as a program of its own.  About 50 min, 10 GB.  Not part of `all`
if [ "$STEP" = step ]; then
  echo "== step"
  K=$OUT/step; mkdir -p "$K"
  CUT_STAGES=windowed CUT_ENV="SYSC_LISTING_CHECKS=off SYSC_C5=off OCAMLRUNPARAM=s=8M,o=40" \
    closed_cut step cxLaRunwayAt 57888 1 "cxLaRunwayAt(10, 2048, 2086, 2086, 2086, 11, 12519, 12529, 12539, 12571, 4173, 8346, 57864, 0, 57865)" \
    "$($PY -I -c "print('T=bound[1024,0,%d]' % (2**2048 - 1))")"
fi

if run full-windows; then
  echo "== full-windows"
  F=$OUT/full_windows; mkdir -p "$F"
  joined $Q/$N.qppm "$F/$N.qppm"
  # The copies of a gadget are made at the paper point less the number of multiplications: a copy of the
  # exponentiation with its 606 trips written out has a span no machine integer holds (303 pairs of
  # multiplications of 5.1e16 ns in the serial stage), and the staged compiler refuses the product.  With the
  # count left a parameter the loop is `for m < numMults/2`, and the compile and the VM read 606 at the point.
  grep -v '^numMults=' $POINT > "$F/lowering.inputs"
  # --closed-program: the gadgets the program reaches, and after the copies the ones it still reaches (a gadget
  # every call of which goes to a copy is left out: 252 of 362 stay)
  FORMALRV_SPLIT_MAX_COPIES=20000 FORMALRV_SPLIT_MAX_UNROLLED=200000 FORMALRV_WINDOW_LOG=1 FORMALRV_LP_LAYERS=$LP_LAYERS FORMALRV_LP_COPIES=$LP_COPIES \
    $B/prepare_qec.exe "$F/$N.qppm" --code LP36 --distance 20 --codes-from $I/LP36.qec --requires --closed-program $R1 $WINP --point "$F/lowering.inputs" \
    -o "$F/$N.windowed.qec" > "$F/prepare.log" 2>&1 || { tail -3 "$F/prepare.log"; exit 1; }
  grep 'surgery-windows: [0-9]' "$F/prepare.log" | sed 's/^/  /'
  echo "  $(digest "$F/$N.windowed.qec") $(wc -c < "$F/$N.windowed.qec") bytes"
  $B/lp_surgery.exe certify C36 --name LP36 --d 20 --pivots 0,1 "$F/$N.windowed.qec" --systems --certificate-only > "$F/$N.windowed.certificate.json" \
    || { echo "  a window system or a statement is refused: $F/$N.windowed.certificate.json"; exit 1; }
  echo "  statements $(grep -o '"statements_certificate": "[^"]*"' "$F/$N.windowed.certificate.json" | cut -d'"' -f4); $(grep -c '"admission_certificate": "admitted"' "$F/$N.windowed.certificate.json") window systems admitted"
  REFOPTS=$REFP FORMALRV_SPLIT_MAX_COPIES=20000 FORMALRV_SPLIT_MAX_UNROLLED=200000 traced "$F/$N" "$F/$N.qppm" "$F/lowering.inputs" --requires --closed-program
fi

if [ "$STEP" = full-compile ]; then
  # STAGE=reference compiles the serial stage the windowed one was compared with (full-windows wrote it), on the
  # same machine with the same options
  T=${STAGE:-windowed}
  echo "== full-compile ($T)"
  F=$OUT/full_windows
  [ -f "$F/$N.$T.qec" ] || { echo "run the full-windows step first"; exit 2; }
  contracts "$F/$N.$T.qec" 1000000000000 > "$F/$N.$T.sysspec"
  # `seam-layer` keeps a power wider than a machine integer symbolic: a copy of a gadget with a family's size pinned
  # has the mask 2^(2086 - (j + 1)) at a literal member.  The checks of the finished listing are off (C6's trip
  # check passes 17 GB on this program) and so is C5, as for the baseline's listing.  The collector's space
  # overhead is 40: at 80 the compile with packed layers passed 17 GB while it wrote the listing
  SYSC_LISTING_CHECKS=${SYSC_LISTING_CHECKS:-off} SYSC_PROFILE=1 SYSC_CLEAN_MEMO=1 SYSC_C5=off OCAMLRUNPARAM=${OCAMLRUNPARAM:-s=8M,o=40} $B/qec_sys_staged.exe "$F/$N.$T.qec" --machine $WIDE --system-spec "$F/$N.$T.sysspec" \
    -o "$F/$N.$T.sysprog" --maintenance background --opt $SYSP --point $POINT > "$F/compile.$T.out" 2> "$F/compile.$T.err" &
  PID=$!
  while kill -0 $PID 2>/dev/null; do
    M=$(top -l 1 -pid $PID -stats mem 2>/dev/null | tail -1 | tr -d ' +-')
    case $M in *G) G=${M%G}; if [ "${G%.*}" -ge "${MEMORY_GB:-17}" ]; then echo "  stopped at $M"; kill $PID; fi ;; esac
    sleep 10
  done
  grep -a -E '^\[sysc\] [A-Z].* s  heap|refused' "$F/compile.$T.err" | sed 's/^/  /'
  grep -a -E '^(C2 families|C2 extractors|side condition)' "$F/compile.$T.out" | cut -c1-600 | sed 's/^/  /'
  [ -f "$F/$N.$T.sysprog" ] && echo "  $(digest "$F/$N.$T.sysprog") $(wc -c < "$F/$N.$T.sysprog") bytes" || echo "  no listing"
fi

if [ "$STEP" = full-vm ]; then
  T=${STAGE:-windowed}
  echo "== full-vm (the $T listing, the paper point, by pieces)"
  F=$OUT/full_windows; P=$F/pieces.$T; mkdir -p "$P"
  [ -f "$F/$N.$T.sysprog" ] || { echo "run the full-compile step first"; exit 2; }
  piece() {
    local p=$1 id args
    id=$(echo "$p" | tr '.@:' 'i_-')
    case $p in
      *@*) args="--statement ${p%%.*} --inner $(echo "$p" | sed -E 's/^[0-9]+\.([0-9]+)@.*/\1/') --trips ${p##*@}" ;;
      *.*) args="--statement ${p%%.*} --inner ${p##*.}" ;;
      *)   args="--statement $p" ;;
    esac
    OCAMLRUNPARAM=s=8M,o=30 FORMALRV_VM_ACTUAL_SERVICES=1 FORMALRV_VM_STRUCTURE_LIMIT=4000000000 \
      $VM "$F/$N.$T.sysprog" --json --validate-resources --provenance --inputs $POINT $args > "$P/$id.json" 2> "$P/$id.err"
    verdict "piece $p" "$P/$id.json"
  }
  export -f piece verdict; export F P N T VM POINT
  printf '%s\n' ${PIECES:-1 2 3 4 5.2 6 7 8} | xargs -P ${JOBS:-4} -I{} bash -c 'piece {}'
  for f in "$P"/*.json; do grep -q '"RESOURCE_VALIDATED"' "$f" || { echo "  not validated: $f"; exit 1; }; done
  # the unit the exponentiation repeats, as a program of its own: the first lookup with its addition and unlookup,
  # its frames above its own extents
  if [ -f $Q/Resource/Surgery/Program/Pieces/5.lookup-addition.root.$T.txt ]; then
    ROOT=$(cat $Q/Resource/Surgery/Program/Pieces/5.lookup-addition.root.$T.txt)
    OCAMLRUNPARAM=s=8M,o=30 FORMALRV_VM_ACTUAL_SERVICES=1 FORMALRV_VM_STRUCTURE_LIMIT=4000000000 \
      $VM "$F/$N.$T.sysprog" --json --validate-resources --provenance --inputs $POINT --root "$ROOT" > "$P/5.lookup-addition.root.json" 2> "$P/5.lookup-addition.root.err"
    verdict "one lookup with its addition" "$P/5.lookup-addition.root.json"
    grep -q '"RESOURCE_VALIDATED"' "$P/5.lookup-addition.root.json" || { echo "  not validated"; exit 1; }
  fi
fi
