#!/usr/bin/env python3
"""Pack the sweep's native evidence (inputs, logs, verdicts, scripts; no generated listings) into a
ZIP with a SHA-256 manifest. Usage: build_evidence.py OUT.zip"""
import hashlib, json, sys, time, zipfile
from pathlib import Path

import sweep

README = """Gidney 2025 machine-parameter sweep, flexible staged compiler (2026-10-15)

FormalRV commit {commit} (branch refactor/vanilla-shor-program-layer), host Apple M5 / macOS, OCaml 5.3.0.
Each point directory holds the tested machine (point.machine), the matched system spec
(point.sysspec), the compiler's stdout/stderr and record (compile.json), and the VM verdicts
(vm_bounds.json, vm_validate.json where run) with their records (*.result.json). headroom/<k>/
holds the attempts of the VM-feedback headroom loop (sweep.py headroom_retry). baseline/ is the
listing of record (md5 fe52f317ef5e38e8f81b59ffe7b97edd).

Generated listings (about 26 MB each) are not included: the compile is deterministic (the
baseline reproduced the listing of record byte for byte), and every record names the listing md5.

Reproduce one point from a FormalRV checkout at that commit, after `lake build nexpr_canon`
(or the two-module build described in the paper README) and `dune build --release` of
compiler/bin/qec_sys_staged.exe and ftq_vm/ocaml/resource_vm.exe, from the repository root:

  python scripts/program_sources.py join \\
    FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1054k_guard_windows/Gidney2025.qec cold.qec
  FORMALRV_HEAP_BUDGET_MB=1600 OCAMLRUNPARAM=s=8M,o=60 compiler/_build/default/bin/qec_sys_staged.exe cold.qec \\
    --machine point.machine --system-spec point.sysspec --maintenance background \\
    --point FormalRV/Audit/Gidney2025/Resource/Inputs/Instance/rsa2048.inputs -o point.sysprog --opt OPTIONS
  OCAMLRUNPARAM=s=8M,o=60 FORMALRV_VM_ACTUAL_SERVICES=1 FORMALRV_VM_STRUCTURE_LIMIT=4000000000 \\
    FORMALRV_VM_ABSTRACT_TABLE_ARGS=1 ftq_vm/ocaml/_build/default/resource_vm.exe point.sysprog --json \\
    --bounds-only --memory-tails --provenance --machine point.machine \\
    --inputs FormalRV/Audit/Gidney2025/Resource/Inputs/Instance/rsa2048.inputs

OPTIONS = {opts}
(headroom attempts append the `<service>-headroom=K` named in their compile.json).
lean/ (when present) holds a standalone instantiation of g25_budget / g25_value of
StochasticSuccess.lean with the baseline verdict's location counts; check it with
`lake exe cache get && lake build` in lean/ (Mathlib pinned to FormalRV's revision).
Run every point with `python sweep.py run --workers 3 --mode bounds`, then `python sweep.py headroom`
and `python sweep.py validate --only AXES`; `python collect.py OUT.json` transcribes the records.
"""


def main(out):
    R = sweep.R
    files = [p for p in sorted((R / 'baseline').rglob('*')) + sorted((R / 'points').rglob('*'))
             if p.is_file() and p.suffix != '.sysprog']
    here = Path(__file__).resolve().parent
    files += [here / n for n in ('sweep.py', 'collect.py', 'build_evidence.py', 'plot_sensitivity.py')]
    files += sorted((R / 'lean').glob('*')) if (R / 'lean').exists() else []
    import subprocess
    commit = subprocess.run(['git', '-C', str(sweep.W), 'rev-parse', 'HEAD'], capture_output=True,
                            text=True).stdout.strip()
    manifest = []
    with zipfile.ZipFile(out, 'w', zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for p in files:
            b = p.read_bytes()
            arc = str(p.relative_to(R)) if p.is_relative_to(R) else 'scripts/' + p.name
            z.writestr(arc, b)
            manifest.append({'path': arc, 'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest()})
        z.writestr('README.txt', README.format(commit=commit, opts=sweep.OPTS))
        z.writestr('manifest.json', json.dumps({'created_utc': time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()),
                                                'files': manifest}, indent=1))
    print(len(manifest), 'files')


if __name__ == '__main__':
    main(sys.argv[1])
