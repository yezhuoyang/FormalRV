#!/usr/bin/env bash
# Control for the staged compiler's multi-code idle cadence (docs/design/QEC_TO_SYS_PASSES.md §7).
# P2 is made to emit ONE idle round too few (a fault injected into a throwaway COPY of compiler/,
# never into the tree). The clean build must compile both two-family fixtures; the faulty build must
# be refused by the listing checker L2 (multi-code idle demand from the scheduled helper spans).
# usage (from the repository root): bash scripts/sysc_idle_fault_control.sh OUTDIR
set -u
export PATH="${LOCALAPPDATA:-$HOME/AppData/Local}/opam/4.14.1/bin:$PATH"
ROOT=$(pwd); OUT=$1; F=compiler/test/fixtures/idle_cadence
rm -rf "$OUT/copy"; mkdir -p "$OUT/copy"
cp compiler/dune-project "$OUT/copy/" && cp -r compiler/lib compiler/bin "$OUT/copy/"
cd "$OUT/copy"
L=$(grep -n "^let covering_rounds" lib/qec_to_sys/sysc_expand.ml | cut -d: -f1)
sed -i "$((L+1)),$((L+2))c\  let r = if fold wall = Lit span then rounds\n  else fold (Div (Add (Mul (rounds, wall), Lit (span - 1)), Lit (max 1 span))) in\n  if Sys.getenv_opt \"FAULT_IDLE\" = Some \"1\" then fold (Sub (r, Lit 1)) else r" lib/qec_to_sys/sysc_expand.ml
dune build --root . ./bin/qec_sys_staged.exe 2>&1 | grep -A8 Error; [ -x _build/default/bin/qec_sys_staged.exe ] || { echo "build of the faulty copy failed"; exit 2; }
cd "$ROOT"
status=0
for q in two_family_literal two_family_symbolic; do for fault in 0 1; do
  FAULT_IDLE=$fault "$OUT/copy/_build/default/bin/qec_sys_staged.exe" $F/$q.qec --machine $F/two_family.machine \
    --system-spec $F/two_family.sysspec -o "$OUT/$q.$fault.sysprog" --maintenance explicit > "$OUT/$q.$fault.log" 2>&1
  rc=$?
  echo "$q FAULT_IDLE=$fault rc=$rc"
  if [ $fault = 0 ] && [ $rc != 0 ]; then echo "  clean build refused: FAIL"; status=1; fi
  if [ $fault = 1 ] && [ $rc = 0 ]; then echo "  dropped idle round accepted: FAIL"; status=1; fi
done; done
exit $status
