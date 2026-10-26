#!/bin/bash
# The full resource validation (--validate-resources) of a Cain-Xu setting's listing by pieces, as the record's
# audit was: every top-level statement of `program`, the statement that calls cxIQFT split into its gadget's
# top-level statements (records-20261015/cx_plan.py), each piece in its own VM process, up to PAR at once, pinned
# to the performance cores; a piece starts only when its expected working set + MINFREE MB are available and no
# Cain-Xu compile runs.
# usage: vm_full_pieces.sh SETTING_DIR [PAR]   (PAR default VM_PAR, else 3)
# Writes SETTING_DIR/fullpieces/<id>.{json,err} and SETTING_DIR/vm_fullpieces.json: every piece's native status,
# the program's time bound (the last top-level statement's, which the VM times in the whole program), the largest
# peak and per-service reservation over the pieces, their cpu seconds; status RESOURCE_VALIDATED when every piece
# is, else the first refusing piece's status, code and message. The first refusal stops the run.
D=$1; PAR=${2:-${VM_PAR:-3}}
B=/d/formalrv_work/sens-20261014
IN=$B/inputs/CX.inputs
MINFREE=${MINFREE_MB:-1500}
REPO='C:\Users\yezhu\GitRepos\FormalRV'
w() { cygpath -w "$1"; }
avail() { powershell -NoProfile -Command "[int]((Get-CimInstance Win32_OperatingSystem).FreePhysicalMemory/1KB)" | tr -d '\r'; }
mkdir -p $D/fullpieces
PLAN=$(python /d/formalrv_work/records-20261015/cx_plan.py $D/listing.sysprog)
echo "$PLAN" > $D/fullpieces/plan.txt
declare -A RUN
refused() { for f in $D/fullpieces/*.done; do [ -f "$f" ] || continue; j=$(basename $f .done)
            [ -s $D/fullpieces/$j.json ] && ! grep -q '"RESOURCE_VALIDATED"' $D/fullpieces/$j.json && return 0
            [ -s $D/fullpieces/$j.json ] || return 0; done; return 1; }
for pm in $PLAN; do
  p=${pm%:*}; mb=${pm##*:}; id=${p/./i}
  refused && break
  [ -s $D/fullpieces/$id.json ] && grep -q '"RESOURCE_VALIDATED"' $D/fullpieces/$id.json && continue
  rm -f $D/fullpieces/$id.json $D/fullpieces/$id.done
  # a Cain-Xu compile grows to 11 GB after its start: no piece starts beside one
  while [ ${#RUN[@]} -ge $PAR ] || [ -f $B/HEAVY_RUNNING ] || [ "$(avail)" -lt $(( mb + MINFREE )) ]; do
    for j in "${!RUN[@]}"; do [ -f $D/fullpieces/$j.done ] && unset "RUN[$j]"; done
    refused && break
    sleep 10
  done
  refused && break
  case $p in *.*) vmargs="--statement ${p%%.*} --inner ${p##*.}" ;; *) vmargs="--statement $p" ;; esac
  img=sens_CX_full_$$_$id
  cp $B/bin/vm.exe $B/bin/$img.exe
  printf '@echo off\r\ncd /d %s\r\nset OCAMLRUNPARAM=s=8M,o=30\r\nset FORMALRV_VM_ACTUAL_SERVICES=1\r\nset FORMALRV_VM_STRUCTURE_LIMIT=4000000000\r\nstart "" /affinity FFFF /belownormal /b /wait %s %s --json --validate-resources --provenance --machine %s --inputs %s %s > %s 2> %s\r\n' \
    "$REPO" "$(w $B/bin/$img.exe)" "$(w $D/listing.sysprog)" "$(w $D/point.machine)" "$(w $IN)" "$vmargs" "$(w $D/fullpieces/$id.json)" "$(w $D/fullpieces/$id.err)" > $D/fullpieces/run_$id.cmd
  ( s=$(date +%s); cmd //c "$(w $D/fullpieces/run_$id.cmd)"; echo "$p seconds=$(( $(date +%s) - s ))" > $D/fullpieces/$id.time; rm -f $B/bin/$img.exe; touch $D/fullpieces/$id.done ) &
  RUN[$id]=1
  echo "$(date +%T) start $p ($vmargs)"
  sleep 15
done
while :; do
  for j in "${!RUN[@]}"; do [ -f $D/fullpieces/$j.done ] && unset "RUN[$j]"; done
  [ ${#RUN[@]} -eq 0 ] && break
  refused && powershell -NoProfile -Command "Get-Process -Name 'sens_CX_full_$$_*' -ErrorAction SilentlyContinue | Stop-Process -Force"
  sleep 10
done
wait
python - "$D" <<'PY'
import io, json, os, sys
d = sys.argv[1]
plan = io.open(os.path.join(d, 'fullpieces', 'plan.txt'), encoding='utf-8').read().split()
pieces = {}
for pm in plan:
    p = pm.rsplit(':', 1)[0]
    try:
        v = json.load(io.open(os.path.join(d, 'fullpieces', p.replace('.', 'i') + '.json'), encoding='utf-8'))
    except Exception:
        v = {'status': 'NO VERDICT'}
    pieces[p] = v
fields = ('status', 'code', 'message', 'runtime_upper_bound_ns', 'peak_qubits_upper_bound', 'service_reservations',
          'cpu_seconds', 'program_statement', 'program_inner')
out = {'mode': 'validate-resources by pieces (cx_plan.py)', 'pieces': {p: {f: v.get(f) for f in fields} for p, v in pieces.items()}}
bad = [(p, v) for p, v in pieces.items() if v.get('status') != 'RESOURCE_VALIDATED']
last = [p for p in pieces if '.' not in p][-1]
if bad:
    p, v = next(((p, v) for p, v in bad if v.get('status') != 'NO VERDICT'), bad[0])
    out.update({'status': v.get('status'), 'code': v.get('code'), 'message': 'piece %s: %s' % (p, v.get('message') or '')})
else:
    res = {}
    for v in pieces.values():
        for k, x in (v.get('service_reservations') or {}).items():
            res[k] = max(res.get(k, 0), x or 0)
    out.update({'status': 'RESOURCE_VALIDATED', 'runtime_upper_bound_ns': pieces[last].get('runtime_upper_bound_ns'),
                'peak_qubits_upper_bound': max(v.get('peak_qubits_upper_bound') or 0 for v in pieces.values()),
                'service_reservations': res, 'cpu_seconds': sum(v.get('cpu_seconds') or 0 for v in pieces.values())})
json.dump(out, io.open(os.path.join(d, 'vm_fullpieces.json'), 'w', encoding='utf-8'), indent=1)
print(out['status'], out.get('runtime_upper_bound_ns'), out.get('peak_qubits_upper_bound'))
PY
