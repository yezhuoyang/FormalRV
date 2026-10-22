#!/bin/bash
# One machine setting of the sensitivity study, with the study's one compiler: the flexible staged
# compiler (os-sched f4926a7f, bin/sysc_flex.exe), admission control always on: a request, a decode or a call waits
# until what the VM charges it fits, and the compile refuses only below a hard floor (storage, the
# background maintenance). Then the VM on the listing.
# usage: run_setting16.sh PAPER SETTING [compile|vm|bounds|full|fullpieces]
#   PAPER    GE21 | G25 | CX
#   SETTING  folder D:/formalrv_work/sens-20261014/PAPER/SETTING with point.machine (and point.sysspec)
#   mode     bounds (default): compile, then VM --bounds-only (RESOURCE_BOUND, conditional; Cain-Xu
#            by its 8 top-level statements, vm_pieces2.sh); full: VM --validate-resources;
#            compile / vm: the two steps alone (Cain-Xu's two queues); fullpieces (Cain-Xu): compile if
#            needed, then --validate-resources by the record's pieces (vm_full_pieces.sh, vm_fullpieces.json)
# Admission feedback: when the VM counts a service above the machine (CAPACITY_NOT_ADMITTED), the
# excess is held back from what the compiler plans with (`<service>-headroom=K` in SETTING/opts.txt,
# the listing keeps the machine) and the setting is compiled and judged again: at most 4 attempts,
# each in SETTING/attempts.txt.
# Environment: MINFREE_MB (default 4500), RUNFLOOR_MB (default MINFREE_MB): memory guards.
# Writes compile.{out,err,run.json}, listing.sysprog, listing.md5, report.json, vm_<mode>.{json,err,run.json};
# exit 0 done, 1 failed (native refusal recorded), 3 yielded.
PAPER=$1; SET=$2; MODE=${3:-bounds}; ASKED=$MODE
B=/d/formalrv_work/sens-20261014
D=$B/$PAPER/$SET
SYSC_BIN=$B/bin/sysc_flex.exe
COMMIT=7d81cf63
MINFREE=${MINFREE_MB:-4500}
RUNFLOOR=${RUNFLOOR_MB:-$MINFREE}
REPO='C:\Users\yezhu\GitRepos\FormalRV'
[ -f $D/point.machine ] || { echo "no $D/point.machine"; exit 2; }
w() { cygpath -w "$1"; }
avail() { powershell -NoProfile -Command "[int]((Get-CimInstance Win32_OperatingSystem).FreePhysicalMemory/1KB)" | tr -d '\r'; }
# the options added to the paper's recipe: the headroom the VM's feedback set (none at first)
touch $D/opts.txt
OPTS_EXTRA=$(tr -d '\r\n' < $D/opts.txt)
echo "compiler: sysc_flex.exe $(md5sum $SYSC_BIN | cut -c1-32) (os-sched $COMMIT), options added: ${OPTS_EXTRA:-none}" > $D/compiler.txt
case $PAPER in
  GE21) QEC='FormalRV/Audit/GidneyEkera2021/GE2021.qec'; IN=$B/inputs/GE21.inputs; CNEED=3500; JOBS=4
        OPTS=pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,trip-clocks,round-major,peel-first,actual-services,layered-rounds,pack-loops,late-items,adaptive-pitch,independent-trips,presence-split,dyadic-clocks,min-arms,reserve-maintenance,derive-decoders,local-rounds,derive-contracts
        CARGS="$QEC --machine $(w $D/point.machine) --point $(w $IN) --maintenance background --opt $OPTS${OPTS_EXTRA:+,$OPTS_EXTRA} --report $(w $D/report.json) -o $(w $D/listing.sysprog)"
        CENV="set OCAMLRUNPARAM=s=8M,o=60\r\nset FORMALRV_HEAP_BUDGET_MB=2400\r\nset SYSC_PROFILE=1\r\nset SYSC_CLEAN_MEMO=1\r\nset FORMALRV_JOBS=$JOBS"
        VENV="set OCAMLRUNPARAM=s=8M,o=60\r\nset FORMALRV_VM_STRUCTURE_LIMIT=40000000000"
        VB="--bounds-only --provenance"; VF="--validate-resources --require-specs"; VNEED=1200; VFNEED=9000 ;;
  G25)  QEC='FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1054k_guard_windows/Gidney2025.qec'; IN=$B/inputs/G25.inputs; CNEED=2500; JOBS=4
        OPTS=pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,trip-clocks,round-major,actual-services,layered-rounds,pack-loops,late-items,min-arms,presence-split,dyadic-clocks,fan-ladders,derive-decoders,reserve-maintenance,local-rounds,peel-first,program-room,stream-decodes,prompt-releases,frame-order,heavy-route,cell-decode,memory-tails,late-prep,wide-loops,guard-windows
        CARGS="$QEC --machine $(w $D/point.machine) --system-spec $(w $D/point.sysspec) --maintenance background --point $(w $IN) -o $(w $D/listing.sysprog) --opt $OPTS${OPTS_EXTRA:+,$OPTS_EXTRA} --report $(w $D/report.json)"
        CENV="set OCAMLRUNPARAM=s=8M,o=60\r\nset FORMALRV_HEAP_BUDGET_MB=1600\r\nset SYSC_PROFILE=1\r\nset SYSC_CLEAN_MEMO=1\r\nset FORMALRV_JOBS=$JOBS"
        VENV="set OCAMLRUNPARAM=s=8M,o=60\r\nset FORMALRV_VM_ACTUAL_SERVICES=1\r\nset FORMALRV_VM_STRUCTURE_LIMIT=4000000000\r\nset FORMALRV_VM_ABSTRACT_TABLE_ARGS=1"
        VB="--bounds-only --memory-tails --provenance"; VF="--validate-resources --memory-tails --provenance"; VNEED=800; VFNEED=8000 ;;
  CX)   QEC='D:/formalrv_cx/zone1/out_var/CainXu2026.qec'; IN=$B/inputs/CX.inputs; CNEED=10500; JOBS=12
        OPTS=pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,trip-clocks,round-major,peel-first,actual-services,layered-rounds,pack-loops,late-items,adaptive-pitch,independent-trips,fan-ladders,presence-split,dyadic-clocks,min-arms,reserve-maintenance,factory-holds,distance-loops,call-ranges
        CARGS="$QEC --machine $(w $D/point.machine) --system-spec $(w $D/point.sysspec) -o $(w $D/listing.sysprog) --maintenance background --opt $OPTS${OPTS_EXTRA:+,$OPTS_EXTRA} --point $(w $IN) --report $(w $D/report.json)"
        CENV="set OCAMLRUNPARAM=s=8M\r\nset FORMALRV_HEAP_BUDGET_MB=7500\r\nset SYSC_PROFILE=1\r\nset SYSC_CLEAN_MEMO=1\r\nset SYSC_SPLIT_TRACE=1\r\nset SYSC_C5=off\r\nset FORMALRV_JOBS=$JOBS"
        VENV="set OCAMLRUNPARAM=s=8M,o=30\r\nset FORMALRV_VM_ACTUAL_SERVICES=1\r\nset FORMALRV_VM_STRUCTURE_LIMIT=4000000000"
        VB="--bounds-only --provenance"; VF="--validate-resources"; VNEED=5000; VFNEED=0 ;;
  *) echo "unknown paper $PAPER"; exit 2 ;;
esac
# run_native PHASE NEED_MB EXE "ARGS" "ENV" OUT ERR: pinned to the performance cores, guarded
run_native() {
  local phase=$1 need=$2 exe=$3 args=$4 env=$5 out=$6 err=$7
  local img=sens_${PAPER}_${phase}_$$ a
  a=$(avail)
  if [ "$a" -lt $(( need + MINFREE )) ]; then echo "{\"phase\":\"$phase\",\"yielded\":\"start\",\"available_mb\":$a}" > $D/$phase.run.json; return 3; fi
  cp "$exe" $B/bin/$img.exe
  [ "$PAPER" = CX ] && [ "$phase" = compile ] && touch $B/HEAVY_RUNNING
  printf '@echo off\r\ncd /d %s\r\n%b\r\nstart "" /affinity FFFF /belownormal /b /wait %s %s > %s 2> %s\r\n' "$REPO" "$env" "$(w $B/bin/$img.exe)" "$args" "$(w $out)" "$(w $err)" > $D/run_$phase.cmd
  local t0=$(date +%s) peak=0 yielded=""
  ( cmd //c "$(w $D/run_$phase.cmd)"; echo $? > $D/.$phase.rc ) &
  local pid=$!
  sleep 3
  while kill -0 $pid 2>/dev/null; do
    local s; s=$(powershell -NoProfile -Command "\$p=Get-Process -Name '$img' -ErrorAction SilentlyContinue; \$a=[int]((Get-CimInstance Win32_OperatingSystem).FreePhysicalMemory/1KB); if (\$p) { '{0} {1}' -f [int](\$p.WorkingSet64/1MB),\$a } else { '0 {0}' -f \$a }" | tr -d '\r')
    local ws=${s% *} av=${s#* }
    [ "${ws:-0}" -gt "$peak" ] && peak=$ws
    if [ "${av:-99999}" -lt "$RUNFLOOR" ] && [ "${ws:-0}" -gt 0 ]; then
      powershell -NoProfile -Command "Get-Process -Name '$img' -ErrorAction SilentlyContinue | Stop-Process -Force"
      yielded="running at ${av} MB available"
    fi
    sleep 5
  done
  wait $pid
  [ "$PAPER" = CX ] && [ "$phase" = compile ] && rm -f $B/HEAVY_RUNNING
  local rc; rc=$(cat $D/.$phase.rc 2>/dev/null); rm -f $D/.$phase.rc $B/bin/$img.exe
  printf '{"phase":"%s","exit_code":%s,"elapsed_seconds":%s,"peak_working_set_mb":%s,"yielded":%s,"args":"%s"}\n' \
    "$phase" "${rc:-null}" "$(( $(date +%s) - t0 ))" "$peak" "$( [ -n "$yielded" ] && echo "\"$yielded\"" || echo null )" "$(echo $args | sed 's/\\/\\\\/g; s/"/\\"/g')" > $D/$phase.run.json
  [ -n "$yielded" ] && return 3
  return 0
}
# mode vm: the VM step only, after a compile another queue made
if [ "$MODE" = vm ]; then
  if [ -f $D/compile.run.json ] && grep -q '"exit_code"' $D/compile.run.json && grep -q '"yielded":null' $D/compile.run.json; then
    [ -s $D/listing.sysprog ] || { echo "$PAPER $SET compile refused (see compile.err)"; exit 1; }
    MODE=bounds; VMONLY=1
  else
    echo "$PAPER $SET vm yielded (waiting for its compile)"; exit 3
  fi
fi
# 1. compile (once)
if ! grep -q '"exit_code":0' $D/compile.run.json 2>/dev/null || ! grep -q '"yielded":null' $D/compile.run.json 2>/dev/null; then
  rm -f $D/listing.sysprog
  # a Cain-Xu compile has priority: the other papers' jobs wait while it waits or runs
  [ $PAPER = CX ] && touch $B/WANT_HEAVY
  run_native compile $CNEED $SYSC_BIN "$CARGS" "$CENV" $D/compile.out $D/compile.err; rc=$?
  [ $PAPER = CX ] && [ $rc != 3 ] && rm -f $B/WANT_HEAVY
  [ $rc = 3 ] && { echo "$PAPER $SET compile yielded"; exit 3; }
  if ! grep -q '"exit_code":0' $D/compile.run.json || [ ! -s $D/listing.sysprog ]; then echo "$PAPER $SET compile refused (see compile.err)"; exit 1; fi
fi
[ -s $D/listing.sysprog ] || { echo "$PAPER $SET compile refused (see compile.err)"; exit 1; }
md5sum $D/listing.sysprog | cut -c1-32 > $D/listing.md5
[ "$MODE" = compile ] && { echo "$PAPER $SET compiled $(cat $D/listing.md5)"; exit 0; }
# 2. VM
if [ "$MODE" = full ]; then VARGS="$VF"; VN=$VFNEED; else VARGS="$VB"; VN=$VNEED; fi
if [ -s $D/vm_$MODE.json ] && grep -q '"status"' $D/vm_$MODE.json && grep -q '"yielded":null' $D/vm_$MODE.run.json 2>/dev/null && [ $D/vm_$MODE.json -nt $D/listing.sysprog ]; then
  rc=0     # the VM's verdict on this listing is on disk: not run again
elif [ "$PAPER" = CX ] && [ "$MODE" = fullpieces ]; then
  t0=$(date +%s)
  MINFREE_MB=$MINFREE /usr/bin/bash $B/vm_full_pieces.sh $D > $D/vm_fullpieces.log 2>&1
  printf '{"phase":"vm_fullpieces","exit_code":0,"elapsed_seconds":%s,"peak_working_set_mb":null,"yielded":null,"args":"vm_full_pieces.sh by the record pieces"}\n' "$(( $(date +%s) - t0 ))" > $D/vm_fullpieces.run.json
  rc=0
elif [ "$PAPER" = CX ] && [ "$MODE" = bounds ]; then
  t0=$(date +%s)
  MINFREE_MB=$MINFREE /usr/bin/bash $B/vm_pieces2.sh $D > $D/vm_pieces.log 2>&1
  cp $D/vm_pieces.json $D/vm_bounds.json
  printf '{"phase":"vm_bounds","exit_code":0,"elapsed_seconds":%s,"peak_working_set_mb":null,"yielded":null,"args":"vm_pieces2.sh by statement"}\n' "$(( $(date +%s) - t0 ))" > $D/vm_bounds.run.json
  rc=0
else
  run_native vm_$MODE $VN $B/bin/vm.exe "$(w $D/listing.sysprog) --json $VARGS --machine $(w $D/point.machine) --inputs $(w $IN)" "$VENV" $D/vm_$MODE.json $D/vm_$MODE.err; rc=$?
fi
[ $rc = 3 ] && { echo "$PAPER $SET vm_$MODE yielded"; exit 3; }
verdict="$(python -c "
import json,sys
try: d=json.load(open(r'$(w $D/vm_$MODE.json)',encoding='utf-8'))
except Exception as e: print('$PAPER $SET vm_$MODE NO VERDICT'); sys.exit(1)
print('$PAPER $SET', '$(cat $D/listing.md5)', d.get('status'), d.get('code',''), d.get('runtime_upper_bound_ns'), d.get('peak_qubits_upper_bound'), (d.get('message') or '')[:240])")"
# 3. admission feedback: a service the VM counts above the machine is held back by its excess, and
#    the setting is compiled and judged again (at most 4 attempts)
x=$(echo "$verdict" | sed -n 's/.*CAPACITY_NOT_ADMITTED.* \([a-z_]*\): reservation \([0-9]*\) exceeds limit \([0-9]*\).*/\1 \2 \3/p')
if [ -n "$x" ]; then
  echo "$(date +%T) options ${OPTS_EXTRA:-none}: $verdict" >> $D/attempts.txt
  set -- $x
  case $1 in
    decoders) o=decoder-headroom ;; classical_data_bandwidth) o=classical-headroom ;;
    max_parallel_gates) o=gate-headroom ;; qubit_routing_bandwidth) o=routing-headroom ;;
    ancilla_bandwidth) o=ancilla-headroom ;; *) o= ;;
  esac
  if [ -n "$o" ] && [ $(grep -c . $D/attempts.txt) -lt 4 ]; then
    old=$(tr ',' '\n' < $D/opts.txt | sed -n "s/^$o=\([0-9]*\)$/\1/p")
    { tr ',' '\n' < $D/opts.txt | grep -v "^$o=" | grep .; echo "$o=$(( ${old:-0} + $2 - $3 ))"; } | paste -sd, - > $D/opts.txt.new
    mv $D/opts.txt.new $D/opts.txt
    rm -rf $D/compile.run.json $D/compile.out $D/compile.err $D/listing.sysprog $D/listing.md5 $D/report.json \
           $D/vm_bounds.* $D/vm_full.* $D/vm_pieces.json $D/vm_pieces.log $D/pieces $D/vm_fullpieces.* $D/fullpieces
    # Cain-Xu's VM queue compiles again itself; every other mode reruns as it was asked
    [ "${VMONLY:-0}" = 1 ] && exec /usr/bin/bash $B/run_setting16.sh $PAPER $SET bounds
    exec /usr/bin/bash $B/run_setting16.sh $PAPER $SET $ASKED
  fi
fi
echo "$verdict"
