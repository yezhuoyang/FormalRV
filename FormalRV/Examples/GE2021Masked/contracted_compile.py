"""Emit the actual masked caller with preparation syntax matching its saved contract.

The production printer preserves local operand expressions before appending bases.
This file records compilation provenance only; Lean and VM evidence are separate.
"""
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from scripts.system_resource_audit import digest
from scripts.program_sources import read_program, read_program_bytes


def main():
    output = HERE / 'contracted.sysprog'
    compiler = ROOT / 'compiler/_build_guard_schedule/default/bin/qec_sys.exe'
    sources = [Path(__file__), compiler, HERE / 'cPrepMasked.qec',
               HERE / 'cPrepMasked.machine', HERE / 'outlined.sysspec',
               ROOT / 'compiler/bin/qec_sys.ml', *(ROOT / 'compiler/lib').rglob('*.ml')]
    before = {str(path.relative_to(ROOT)): digest(path) for path in sources}
    env = dict(os.environ)
    env['PATH'] = 'C:/Users/yezhu/AppData/Local/opam/4.14.1/bin;' + env['PATH']
    started = time.monotonic()
    result = subprocess.run([str(compiler), str(HERE / 'cPrepMasked.qec'), '--machine',
        str(HERE / 'cPrepMasked.machine'), '--system-spec', str(HERE / 'outlined.sysspec'),
        '-o', str(output), '--outline-preparations'], cwd=ROOT, env=env,
        capture_output=True, encoding='utf-8', timeout=240)
    assert result.returncode == 0, result.stdout + result.stderr
    assert before == {str(path.relative_to(ROOT)): digest(path) for path in sources}
    contents = read_program(output).replace('\r\n', '\n')
    assert contents.count('gadget prepareYReturn[') == 1
    assert contents.count('  call prepareYReturn(') == 3
    report = dict(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
        scope='Production compilation with local operand syntax retained at the helper boundary',
        output_sha256=digest(output), output_bytes=len(read_program_bytes(output)),
        inputs_sha256=before, seconds=time.monotonic() - started,
        full_GE2021_resource_theorem=False, complete_cPrepMasked_lean_certificate=False)
    (HERE / 'CONTRACTED_COMPILATION.json').write_text(json.dumps(report, indent=2) + '\n',
                                                  encoding='utf-8')
    print(json.dumps({key: report[key] for key in ['status', 'output_bytes', 'seconds']}))


if __name__ == '__main__':
    main()
